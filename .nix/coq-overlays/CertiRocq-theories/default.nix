# Builds theories/ alone, into dune's shared cache, which is the output: the CertiRocq
# and CertiRocq-bootstrap jobs start from a copy of it, so that a change outside
# theories/ (the plugins, the bootstrap, the tests) does not build the theories again.
# See the CertiRocq overlay.
{ CertiRocq }:

CertiRocq.override { theoriesOnly = true; }
