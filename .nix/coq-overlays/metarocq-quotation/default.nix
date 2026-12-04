# The quotation library is no longer part of MetaRocq 9.1: it is developed in
# https://github.com/MetaRocq/quotation, against MetaRocq's main branch.
# Replace nixpkgs' metarocq-quotation, an alias to the quotation package of
# the metarocq overlay, which no longer exists, by a package that
# rocqPackages.filterPackages removes.
{ }:
{
  meta.rocqFilter = true;
}
