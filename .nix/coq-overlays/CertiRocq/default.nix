{
  lib,
  pkgs,
  mkCoqDerivation,
  coq,
  wasmcert,
  compcert,
  metarocq-erasure,
  metarocq-safechecker,
  ExtLib,
  # The theories of the .vo reader (MetaRocq/vo-checker), which bootstrap/voreader
  # compiles
  metarocq-vo-checker ? null,
  version ? null,
  # Whether to build and test the bootstrapped compiler and checker instead of the
  # packages (only in the CertiRocq-bootstrap overlay)
  bootstrap ? false,
  # Whether to build only theories/, into dune's shared cache, which is the output (only
  # in the CertiRocq-theories overlay)
  theoriesOnly ? false,
  # That cache, which the other builds start from (see preBuild)
  CertiRocq-theories ? null,
}:

with lib;
let
  # The theories, the optimized plugin and its runtime, and the vanilla plugin
  packages = concatStringsSep "," [ "rocq-certirocq" "rocq-certirocq-vanilla" ];
  # With the bootstrapped compiler and checker, which are only built by the tests, and
  # the .vo reader compiled by CertiRocq (bootstrap/voreader)
  allPackages = concatStringsSep "," [
    "rocq-certirocq" "rocq-certirocq-vanilla" "rocq-certirocqc" "rocq-certirocqchk"
    "rocq-certirocq-cli" "rocq-voreader-plugin"
  ];
  # A dune command, printed in the log, with the progress of the builds, but each
  # command of the tests and of the bootstrap (to see what a long one is running)
  dune = display: args: ''
    ( set -x; dune ${args} --display=${display} ''${enableParallelBuilding:+-j $NIX_BUILD_CORES} )
  '';
  # A dune command printing each Rocq file and C compilation as it finishes, with the
  # output and errors of the commands, but not the OCaml commands
  dune-rocq = args: ''
    ( set -x -o pipefail
      dune ${args} --display=short ''${enableParallelBuilding:+-j $NIX_BUILD_CORES} 2>&1 \
        | { grep --line-buffered -vE \
              '^ +(ocamldep|ocamlc|ocamlopt|ocamlmklib|ocamlfind|ocaml-index|ocamllex|menhir|ppx|odoc) ' \
            || true; } )
  '';
  # Without the bootstrap, the bootstrapped plugins and the CI files take no part in
  # the build: leave them out of the local sources, so that changing them reuses the
  # cached package.
  # The CompCert submodule is left out too: the check of COMPCERT_BACKEND=1 takes the
  # sources of the compcert package instead (see installCheckPhase).
  isSourceDir = v: isString v && hasPrefix "/" v;
  ignored = [ "bootstrap" ".github" ".nix" "submodules/CompCert" ];
  filtered = builtins.path {
    name = "source";
    path = version;
    filter = path: _: !elem (removePrefix "${version}/" path) ignored;
  };
  # theories/ alone: the plugins, the bootstrap and the tests take no part in the
  # build of the theories, so that changing them reuses the cached theories
  theoriesSource = builtins.path {
    name = "source";
    path = version;
    filter = path: _: let p = removePrefix "${version}/" path; in
      p == "dune-project" || p == "theories" || hasPrefix "theories/" p
      || (hasSuffix ".opam" p && !hasInfix "/" p);
  };
  # The theories are built in a derivation of their own (CertiRocq-theories), with dune's
  # shared cache, which is its output. The other builds start from a copy of that cache,
  # from which dune takes the .vo files of the theories instead of running Rocq: the
  # rules of a theory and their inputs are the same in the full source tree. dune adds
  # the rules that it runs to the copy, so the copy is writable.
  useTheoriesCache = !theoriesOnly && CertiRocq-theories != null;
in
(mkCoqDerivation ({
  # A name of its own for the bootstrap, which the Nix CI needs to tell the two
  # jobs apart (and to compute the jobs the bootstrap needs)
  pname = if bootstrap then "CertiRocq-bootstrap"
          else if theoriesOnly then "CertiRocq-theories" else "CertiRocq";
  owner = "CertiRocq";
  repo = "certirocq";
  opam-name = "rocq-certirocq";
  useDune = true;
  mlPlugin = true;

  inherit version;
  releaseRev = v: "v${v}";

  propagatedBuildInputs = [
    # Used by the runtime, and by the programs compiled with RemapBig
    pkgs.gmp
    wasmcert
    compcert
    ExtLib
    metarocq-erasure
    metarocq-safechecker
    # The command line of the certirocq command (bootstrap/certirocq)
    coq.ocamlPackages.cmdliner
  ] ++ optional (!theoriesOnly && metarocq-vo-checker != null) metarocq-vo-checker;

  # The plugin invokes a C compiler to build the code it generates,
  # so dependents need one too.
  propagatedNativeBuildInputs = [
    pkgs.clang
  ];

  meta = {
    description = "CertiRocq";
    maintainers = with maintainers; [ womeier ];
    license = licenses.mit;
  };
} // optionalAttrs (isSourceDir version && !bootstrap) {
  src = if theoriesOnly then theoriesSource else filtered;
})).overrideAttrs (o: {
  nativeBuildInputs = (o.nativeBuildInputs or [ ])
    ++ optional useTheoriesCache CertiRocq-theories
    # For the wrapper of the certirocq command (see installPhase)
    ++ optional bootstrap pkgs.makeWrapper;
  # Rocq warns about COQPATH, deprecated, which the setup hooks of the Rocq packages set
  # along with ROCQPATH: its directories go to ROCQPATH
  preBuild = (o.preBuild or "") + ''
    export ROCQPATH="''${ROCQPATH:+$ROCQPATH:}''${COQPATH-}"
    unset COQPATH
  '' + optionalString theoriesOnly ''
    mkdir -p $out
    export DUNE_CACHE=enabled DUNE_CACHE_ROOT=$out/dune-cache DUNE_CACHE_STORAGE_MODE=copy
  '' + optionalString useTheoriesCache ''
    cp -r --no-preserve=mode,ownership ${CertiRocq-theories}/dune-cache "$TMPDIR/dune-cache"
    export DUNE_CACHE=enabled DUNE_CACHE_ROOT="$TMPDIR/dune-cache" DUNE_CACHE_STORAGE_MODE=copy
  '';
  # With the bootstrap, only the theories of the compiler (from the cache of
  # CertiRocq-theories, which also has their proofs), the plugins and the runtime (the
  # theories of the .vo reader are those of vo-checker)
  buildPhase = ''
    runHook preBuild
  '' + (if bootstrap then dune-rocq "build -p ${allPackages} @@compiler"
        else if theoriesOnly then dune-rocq "build -p rocq-certirocq @theories/all"
        else dune-rocq "build -p ${packages}") + ''
    runHook postBuild
  '';
  doCheck = !theoriesOnly;
  # For the Wasm tests
  nativeCheckInputs = [ pkgs.nodejs_22 pkgs.python3 ];
  # The tests under tests/, or with the bootstrap those of the bootstrapped compiler
  # and checker (the CertiRocq job runs the others), which dune runs with the plugins
  # of the build directory.
  # With the bootstrap, also the benchmark of certirocqchk on MetaRocq's
  # hott_example.v. Its results are printed as a GitHub Actions notice, which shows
  # up as an annotation of the CI run and of the pull request; a failure of the
  # benchmark only gives a warning.
  checkPhase = ''
    runHook preCheck
  '' + (if bootstrap then dune "short" "build -p ${allPackages} @bootstrap/runtest" + ''
    ( set -x; BENCH_ANNOTATIONS=github RUNS=3 dune build -p ${allPackages} \
        @bootstrap/certirocqchk/bench-hott --display=short ) \
      || echo "::warning title=certirocqchk benchmark::the benchmark failed"
  '' else dune "short" "build -p ${packages} @runtest") + ''
    runHook postCheck
  '';
  # With the bootstrap, the installed certirocq command, in an environment emptied of
  # the variables of the build, so that it runs with what its wrapper gives it: it
  # evaluates a definition of a source file with each compiler, with the verified
  # pipeline (CompCert), and compiles it to an executable, which runs.
  # Otherwise, the plugin with CompCert's verified backend for CompileIO
  # (COMPCERT_BACKEND=1), and the tests of CompileIO through the Asm route (tests/fo_io),
  # with CompCert's sources from the compcert package, of the same version as the
  # submodule. This plugin replaces the default one in the build directory, so the check
  # runs after the installation of the default one. Its start and its result are marked in
  # the log, the result also as an annotation of the CI run.
  doInstallCheck = !theoriesOnly;
  installCheckPhase = if bootstrap then ''
    runHook preInstallCheck
    echo "===== the installed certirocq command, in an empty environment ====="
    certirocq() {
      ( set -x; env -i PATH=${makeBinPath [ pkgs.coreutils ]} HOME="$TMPDIR" TMPDIR="$TMPDIR" \
          $out/bin/certirocq "$@" )
    }
    # A copy of tests/cli/Programs.v without a .vo, as tests/cli/source makes it
    expected=$PWD/tests/cli/expected
    mkdir "$TMPDIR/smoke"
    cp tests/cli/Programs.v "$TMPDIR/smoke/"
    pushd "$TMPDIR/smoke"
    certirocq eval Programs.v demo1 > eval_demo1.txt
    diff -u "$expected/eval_source_demo1.txt" eval_demo1.txt
    for c in unverified-remap ocaml vanilla-ocaml; do
      certirocq eval --compiler $c Programs.v demo1 | diff -u eval_demo1.txt -
    done
    certirocq eval Programs.v demo2 > eval_demo2.txt
    certirocq eval --verified Programs.v demo2 | diff -u eval_demo2.txt -
    certirocq compile -o list_sum Programs.v list_sum
    ./list_sum
    certirocq compile --target wasm -o list_sum.wasm Programs.v list_sum
    [ "$(head -c 4 list_sum.wasm | od -An -c | tr -d " ")" = "\\0asm" ]
    popd
    echo "===== the installed certirocq command: passed ====="
    runHook postInstallCheck
  '' else ''
    runHook preInstallCheck
    echo "===== COMPCERT_BACKEND=1: the plugin with CompCert's backend, and tests/fo_io through the Asm route ====="
    rm -rf submodules/CompCert
    mkdir -p submodules
    cp -r ${compcert.src} submodules/CompCert
    chmod -R u+w submodules/CompCert
    if ( set -x; COMPCERT_BACKEND=1 dune build -p ${packages} @install @tests/fo_io/runtest \
           --display=short ''${enableParallelBuilding:+-j $NIX_BUILD_CORES} ); then
      echo "===== COMPCERT_BACKEND=1: passed ====="
      echo "::notice title=COMPCERT_BACKEND=1::the plugin with CompCert's backend builds, and tests/fo_io passes through the Asm route"
    else
      echo "===== COMPCERT_BACKEND=1: FAILED ====="
      echo "::error title=COMPCERT_BACKEND=1::the plugin with CompCert's backend or tests/fo_io through the Asm route failed"
      exit 1
    fi
    runHook postInstallCheck
  '';
  # The bootstrap installs all the packages, with the certirocq command, so that
  # `nix-build` (whose default job is the bootstrap: see default.nix) gives
  # ./result/bin/certirocq. The command is a Rocq toplevel which loads the theories
  # and the plugins of the compilers when it runs: its wrapper gives it the load paths
  # of the build (those of $out and of the dependencies), in place of those of the
  # environment (whose libraries, of another Rocq, would clash with them: other
  # libraries are given with -Q and -R), the C compilers (clang, and
  # CompCert's ccomp for --verified), OCaml and ocamlfind (eval links the compiled
  # program into a plugin, which ocamlopt links with the C compiler of stdenv) and GMP,
  # for the programs that use it, through the variables of Nix's compiler wrappers.
  installPhase = ''
    runHook preInstall
  '' + (if bootstrap then dune "short" "build -p ${allPackages} @install" + ''
    dune install --prefix=$out --libdir $OCAMLFIND_DESTDIR ${replaceStrings [","] [" "] allPackages}
    mkdir $out/lib/coq/
    mv $OCAMLFIND_DESTDIR/coq $out/lib/coq/${coq.coq-version}
    wrapProgram $out/bin/certirocq \
      --set OCAMLPATH "$OCAMLFIND_DESTDIR''${OCAMLPATH:+:$OCAMLPATH}" \
      --set ROCQPATH "$out/lib/coq/${coq.coq-version}/user-contrib''${ROCQPATH:+:$ROCQPATH}" \
      --unset COQPATH --unset ROCQLIB --unset COQLIB --unset OCAMLFIND_CONF \
      --prefix PATH : ${makeBinPath [
        pkgs.clang compcert coq.ocamlPackages.findlib coq.ocamlPackages.ocaml pkgs.stdenv.cc
      ]} \
      --prefix NIX_CFLAGS_COMPILE_${pkgs.clang.suffixSalt} " " "-isystem ${getDev pkgs.gmp}/include" \
      --prefix NIX_LDFLAGS_${pkgs.clang.suffixSalt} " " "-L${getLib pkgs.gmp}/lib"
  '' else if theoriesOnly then ''
    rm -rf $out/dune-cache/temp
  '' else ''
    dune install --prefix=$out --libdir $OCAMLFIND_DESTDIR ${replaceStrings [","] [" "] packages}
    mkdir $out/lib/coq/
    mv $OCAMLFIND_DESTDIR/coq $out/lib/coq/${coq.coq-version}
  '') + ''
    runHook postInstall
  '';
})
