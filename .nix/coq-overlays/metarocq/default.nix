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
    "safechecker" = [ "pcuic" ];
    "template-pcuic" = [
      "template-rocq"
      "pcuic"
    ];
    "erasure" = [
      "safechecker"
      "template-pcuic"
    ];
    "quotation" = [
      "template-rocq"
      "pcuic"
      "template-pcuic"
    ];
    "safechecker-plugin" = [
      "template-pcuic"
      "safechecker"
    ];
    "erasure-plugin" = [
      "template-pcuic"
      "erasure"
    ];
    "translations" = [ "template-rocq" ];
    "all" = [
      "safechecker-plugin"
      "erasure-plugin"
      "translations"
      "quotation"
    ];
  };

  template-rocq = metarocq_ "template-rocq";

  # nixpkgs' rocqPackages names the template package [template].
  aliases = {
    "template" = "template-rocq";
  };

  metarocq_ =
    package:
    let
      metarocq-deps = lib.optionals (package != "single") (map metarocq_ packages.${package});
      pkgpath = if package == "single" then "./" else "./${package}";
      pname = if package == "all" then "metarocq" else "metarocq-${package}";
      pkgallMake = ''
        mkdir all
        echo "all:" > all/Makefile
        echo "install:" >> all/Makefile
      '';
      templateInclude = "-I ${template-rocq}/lib/coq/${coq.coq-version}/user-contrib/MetaRocq/Template/";
      # The examples and the test-suite, built against the installed packages
      testDirs = [
        "examples"
        "test-suite"
        "test-suite/plugin-demo"
        "test-suite/loop-checking"
      ];
      derivation =
        (mkCoqDerivation (
          {
            inherit
              version
              pname
              defaultVersion
              releaseRev
              repo
              owner
              ;

            mlPlugin = true;
            propagatedBuildInputs = [
              equations
              ExtLib
              stdlib
              # rocq-core.ocamlPackages.zarith
              # rocq-core.ocamlPackages.stdlib-shims
            ] ++ metarocq-deps;

            patchPhase =
                ''
                  patchShebangs ./configure.sh
                  patchShebangs ./template-rocq/update_plugin.sh
                  patchShebangs ./template-rocq/gen-src/to-lower.sh
                  patchShebangs ./safechecker-plugin/clean_extraction.sh
                  patchShebangs ./erasure-plugin/clean_extraction.sh
                  patchShebangs ./test-suite/loop-checking/clean_extraction.sh
                  echo "CAMLFLAGS+=-w -60 # Unused module" >> ./safechecker/Makefile.plugin.local
                  sed -i -e 's/mv $i $newi;/mv $i tmp; mv tmp $newi;/' ./template-rocq/gen-src/to-lower.sh ./safechecker-plugin/clean_extraction.sh ./erasure-plugin/clean_extraction.sh
                '';

            configurePhase =
              lib.optionalString (package == "all") pkgallMake
              + ''
                touch ${pkgpath}/metarocq-config
              ''
              +
                lib.optionalString
                  (lib.elem package [
                    "erasure"
                    "template-pcuic"
                    "quotation"
                    "safechecker-plugin"
                    "erasure-plugin"
                    "translations"
                  ])
                  ''
                    echo  "${templateInclude}" > ${pkgpath}/metarocq-config
                  ''
              + lib.optionalString (package == "all") (
                lib.concatMapStrings (dir: ''
                  echo "${templateInclude}" > ${dir}/metarocq-config
                '') testDirs
              )
              + lib.optionalString (package == "single") ''
                ./configure.sh local
              '';

            preBuild = ''
              cd ${pkgpath}
            '';

            meta = {
              homepage = "https://metarocq.github.io/";
              license = lib.licenses.mit;
              maintainers = with lib.maintainers; [ cohencyril ];
            };
          }
          // lib.optionalAttrs (package == "all") {
            # Like `opam install --with-test rocq-metarocq`, which the opam CI
            # used to run: build the examples and the test-suite against the
            # MetaRocq packages, which are dependencies of this one.
            doCheck = true;
            checkPhase = ''
              runHook preCheck
              make -C ../examples ''${enableParallelBuilding:+-j $NIX_BUILD_CORES}
              make -C ../test-suite ''${enableParallelBuilding:+-j $NIX_BUILD_CORES}
              runHook postCheck
            '';
          }
          // lib.optionalAttrs (package != "single") {
            passthru =
              lib.mapAttrs (package: deps: metarocq_ package) packages
              // lib.mapAttrs (alias: package: metarocq_ package) aliases;
          }
        ));
    in
    derivation;
in
metarocq_ (if single then "single" else "all")
