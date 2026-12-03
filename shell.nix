# Development shell for MetaRocq.
#
# `nix-shell` picks this file over default.nix.  It is the shell of the
# coq-nix-toolbox for MetaRocq (see default.nix and .nix/config.nix, whose
# shell-attribute gives Rocq 9.1, Stdlib, Equations and ExtLib from the
# rocq-9.1 bundle), extended with what is needed to work on MetaRocq from
# VS Code:
#
#  - the VsRocq language server (`vsrocqtop`) of nixpkgs, for Rocq 9.1;
#  - coq-lsp (`coq-lsp` and its `pet` Petanque server, used e.g. by
#    rocq-mcp) of nixpkgs, for Rocq 9.1, which the toolbox shell already
#    has.
#
# VS Code can run `vsrocqtop` in this environment through .nix/vsrocqtop,
# by setting "vsrocq.path": ".nix/vsrocqtop" in .vscode/settings.json.
# More generally, `.nix/env-exec cmd args` runs any command in it.
#
# `nix-shell --argstr job <job>` gives instead the environment of that CI job,
# e.g. `--argstr job metarocq` the one of all the MetaRocq packages, built by
# Nix from the local sources (see INSTALL.md).
#
# Only nix-shell uses this file: CI (nix-build) still goes through default.nix.
args@{ ... }:
let
  # With a job, the toolbox gives the list of its derivations, a single one.
  shells = import ./default.nix ({ inNixShell = true; } // args);
  shell = if builtins.isList shells then builtins.head shells else shells;
  pkgs = shell.passthru.pkgs;
  rocqPackages = pkgs.rocqPackages;
in
shell.overrideAttrs (o: {
  nativeBuildInputs = (o.nativeBuildInputs or [ ]) ++ [
    rocqPackages.vsrocq-language-server
  ];
  passthru = (o.passthru or { }) // {
    inherit (rocqPackages) vsrocq-language-server coq-lsp;
  };
})
