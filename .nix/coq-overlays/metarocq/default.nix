{
  lib,
  mkCoqDerivation,
  coq,
  single ? false,
  equations,
  ExtLib,
  stdlib,
  version ? null,
}@args:

let
  repo = "metarocq";
  owner = "MetaRocq";
  defaultVersion = null;
  releaseRev = v: "v${v}";

  # list of core MetaRocq packages and their dependencies
  packages = {
    "utils" = [ ];
    "common" = [ "utils" ];
    "template-rocq" = [ "common" ];
    "pcuic" = [ "common" ];
    "template-pcuic" = [
      "template-rocq"
      "pcuic"
    ];
    # includes the safechecker plugin
    "safechecker" = [
      "pcuic"
      "template-pcuic"
    ];
    # includes the erasure plugin
    "erasure" = [
      "safechecker"
      "template-pcuic"
    ];
    "quotation" = [
      "template-rocq"
      "pcuic"
      "template-pcuic"
    ];
    "translations" = [ "template-rocq" ];
    "all" = [
      "safechecker"
      "erasure"
      "translations"
      "quotation"
    ];
  };

  opamName =
    package:
    if package == "all" then
      "rocq-metarocq"
    else if package == "template-rocq" then
      "rocq-metarocq-template"
    else
      "rocq-metarocq-${package}";

  corePackages = map opamName (lib.remove "all" (lib.attrNames packages));

  # The directories of each package, as given by the package fields of their
  # dune files.  "all" stands for the rocq-metarocq meta-package, whose job
  # also runs the test-suite and the examples.
  packageDirs = {
    "utils" = [ "theories/Utils" ];
    "common" = [ "theories/Common" ];
    "template-rocq" = [
      "theories/Template"
      "src/template-src"
      "src/template-extractable"
    ];
    "pcuic" = [ "theories/PCUIC" ];
    "template-pcuic" = [ "theories/TemplatePCUIC" ];
    "safechecker" = [
      "theories/SafeChecker"
      "theories/SafeCheckerPlugin"
      "src/safechecker-plugin"
    ];
    "erasure" = [
      "theories/Erasure"
      "theories/ErasurePlugin"
      "src/erasure-plugin"
    ];
    "quotation" = [ "theories/Quotation" ];
    "translations" = [ "theories/Translations" ];
    # The loop-checking test-suite bundles the modules of the extractable
    # template plugin, extracted again from the installed theories.
    "all" = [
      "test-suite"
      "examples"
      "src/template-src"
      "src/template-extractable"
    ];
  };

  # When building from local sources (as the CI does), each package only gets
  # its own directories, its opam files and the root dune files, so that a
  # change elsewhere (another package, the CI files, the documentation) keeps
  # its derivation, and the build cached for it.  theories/ and src/ are
  # always kept, possibly empty, for the aliases of the root dune file.
  isSourceDir = v: lib.isString v && lib.hasPrefix "/" v;
  packageSrc =
    package:
    let
      dirs = packageDirs.${package};
      files =
        [
          "dune-project"
          "dune"
          "${opamName package}.opam"
        ]
        # The template plugin's directories (see packageDirs) declare
        # libraries of rocq-metarocq-template, which dune only accepts with
        # its opam file (`-p` then leaves the package out of the build).
        ++ lib.optionals (package == "all") [
          "rocq-metarocq-test-suite.opam"
          "rocq-metarocq-template.opam"
        ];
      inDirs = rel: lib.any (d: rel == d || lib.hasPrefix "${d}/" rel) dirs;
    in
    builtins.path {
      name = "source";
      path = version;
      filter =
        path: type:
        let
          rel = lib.removePrefix "${version}/" path;
        in
        if type == "directory" then
          lib.elem rel [ "theories" "src" ] || inDirs rel
        else
          lib.elem rel files || inDirs rel;
    };

  # A dune command, printed in the log, with one line per command it runs
  # (`progress` prints nothing without a terminal), except the dependency
  # computations (ocamldep, and rocq dep, shown as `rocq <dir>/.<lib>.d`).
  # On a terminal, dune keeps its colors through the pipe (CLICOLOR_FORCE),
  # so the pattern allows for color codes ($c) around the command names.
  dune = args: ''
    ( if [ -t 1 ]; then export CLICOLOR_FORCE=1; fi
      esc=$'\e'; c="($esc\[[0-9;]*m)?"
      set -x -o pipefail
      dune ${args} --display=short ''${enableParallelBuilding:+-j $NIX_BUILD_CORES} 2>&1 \
        | { grep --line-buffered -vE \
              "^$c +(ocamldep|rocqdep|coqdep)$c |^$c +rocq$c [^ ]+\.d$" \
            || true; } )
  '';

  # The plugins are now part of the safechecker and erasure packages; the
  # attributes are kept for the users of the former plugin packages.
  # nixpkgs' rocqPackages names the template package [template].
  aliases = {
    "safechecker-plugin" = "safechecker";
    "erasure-plugin" = "erasure";
    "template" = "template-rocq";
  };

  metarocq_ =
    package:
    let
      metarocq-deps = lib.optionals (package != "single") (map metarocq_ packages.${package});
      pname = if package == "all" then "metarocq" else "metarocq-${package}";
      derivation = mkCoqDerivation (
        {
          inherit
            version
            pname
            defaultVersion
            releaseRev
            repo
            owner
            ;

          # Each package is built from its part of the source tree (see
          # packageSrc) with `dune build -p rocq-metarocq-<package>`.
          useDune = true;
          opam-name = opamName package;
          mlPlugin = true;
          buildPhase = ''
            runHook preBuild
            ${dune "build -p ${opamName package}"}
            runHook postBuild
          '';
          propagatedBuildInputs = [
            equations
            ExtLib
            stdlib
          ] ++ metarocq-deps;

          meta = {
            homepage = "https://metarocq.github.io/";
            license = lib.licenses.mit;
            maintainers = with lib.maintainers; [ cohencyril ];
          };
        }
        // lib.optionalAttrs (package == "single") {
          # Build and install all the packages at once
          buildPhase = ''
            runHook preBuild
            ${dune "build -p ${lib.concatStringsSep "," corePackages}"}
            runHook postBuild
          '';
          installPhase = ''
            runHook preInstall
            dune install --prefix=$out --libdir $OCAMLFIND_DESTDIR ${lib.concatStringsSep " " corePackages}
            mkdir $out/lib/coq/
            mv $OCAMLFIND_DESTDIR/coq $out/lib/coq/${coq.coq-version}
            runHook postInstall
          '';
        }
        // lib.optionalAttrs (package == "all") {
          # The meta-package installs no theory, so there is no coq directory
          # to move, unlike in the default install phase.
          installPhase = ''
            runHook preInstall
            dune install --prefix=$out --libdir $OCAMLFIND_DESTDIR ${opamName package}
            runHook postInstall
          '';
          # Like `opam install --with-test rocq-metarocq-test-suite`: build and
          # run the test-suite and the examples (`dune test`) against the
          # MetaRocq packages, which are dependencies of this one.
          # rocq-metarocq stays in the packages of the build: otherwise dune
          # deletes its META, dune-package and opam files, built by the build
          # phase, as stale, and the install phase fails.
          doCheck = true;
          checkPhase = ''
            runHook preCheck
            ${dune "build -p rocq-metarocq,rocq-metarocq-test-suite @runtest"}
            runHook postCheck
          '';
        }
        // lib.optionalAttrs (package != "single" && isSourceDir version) {
          src = packageSrc package;
        }
        // lib.optionalAttrs (package != "single") {
          passthru =
            lib.mapAttrs (package: deps: metarocq_ package) packages
            // lib.mapAttrs (alias: package: metarocq_ package) aliases;
        }
      );
    in
    derivation;
in
metarocq_ (if single then "single" else "all")
