{
  lib,
  mkCoqDerivation,
  metarocq-template,
  metarocq-pcuic,
  metarocq-template-pcuic,
  version ? null,
}:

# The Gallina quotation library, developed in its own repository against
# MetaRocq's main branch.  This overlay is shared by MetaRocq, whose CI
# builds the main branch of MetaRocq/quotation, and by MetaRocq/quotation,
# whose CI builds its own sources against MetaRocq's main branch.
mkCoqDerivation {
  pname = "metarocq-quotation";
  owner = "MetaRocq";
  repo = "quotation";
  opam-name = "rocq-metarocq-quotation";
  useDune = true;

  inherit version;
  defaultVersion = null;
  releaseRev = v: "v${v}";

  propagatedBuildInputs = [
    metarocq-template
    metarocq-pcuic
    metarocq-template-pcuic
  ];

  meta = {
    description = "Gallina quotation functions for MetaRocq";
    homepage = "https://github.com/MetaRocq/quotation";
    license = lib.licenses.mit;
  };
}
