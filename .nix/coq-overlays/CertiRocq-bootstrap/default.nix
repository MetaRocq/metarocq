# Builds and tests the bootstrapped compiler and checker (bootstrap/): the CertiRocq
# overlay with bootstrap = true builds the theories of the compiler without their
# proofs, the plugins and the runtime, then runs the tests of bootstrap/ with dune.
{ CertiRocq }:

CertiRocq.override { bootstrap = true; }
