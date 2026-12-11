# The theory MetaRocq.VoChecker and the programs voreader and vochk, extracted to OCaml,
# built with dune, and their tests (tests/test.sh, on the .vo files of Rocq's Corelib).
{
  lib,
  mkCoqDerivation,
  coq,
  metarocq-safechecker,
  version ? null,
}:

with lib;
(mkCoqDerivation {
  pname = "metarocq-vo-checker";
  owner = "MetaRocq";
  repo = "vo-checker";
  opam-name = "rocq-metarocq-vo-checker";
  useDune = true;
  # The extracted programs link Rocq's kernel (its primitive integers, strings and
  # floats)
  mlPlugin = true;

  inherit version;
  defaultVersion = null;
  releaseRev = v: "v${v}";

  propagatedBuildInputs = [ metarocq-safechecker ];

  meta = {
    description = "A verified reader, writer and checker of Rocq's .vo files";
    license = licenses.mit;
  };
}).overrideAttrs (o: {
  # Rocq warns about COQPATH, deprecated, which the setup hooks of the Rocq packages set
  # along with ROCQPATH: its directories go to ROCQPATH
  preBuild = (o.preBuild or "") + ''
    export ROCQPATH="''${ROCQPATH:+$ROCQPATH:}''${COQPATH-}"
    unset COQPATH
  '';
  doCheck = true;
  checkPhase = ''
    runHook preCheck
    dune build -p rocq-metarocq-vo-checker @runtest ''${enableParallelBuilding:+-j $NIX_BUILD_CORES}
    runHook postCheck
  '';
})
