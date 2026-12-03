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
#    rocq-mcp) of nixpkgs, for Rocq 9.1.
#
# VS Code can run `vsrocqtop` in this environment through .nix/vsrocqtop,
# by setting "vsrocq.path": ".nix/vsrocqtop" in .vscode/settings.json.
# More generally, `.nix/env-exec cmd args` runs any command in it.
#
# Only nix-shell uses this file: CI (nix-build) still goes through default.nix.
args@{ ... }:
let
  shell = import ./default.nix ({ inNixShell = true; } // args);
  pkgs = shell.passthru.pkgs;
  rocqPackages = pkgs.rocqPackages;
in
shell.overrideAttrs (o: {
  nativeBuildInputs = (o.nativeBuildInputs or [ ]) ++ [
    rocqPackages.vsrocq-language-server
    rocqPackages.coq-lsp
  ];
  passthru = (o.passthru or { }) // {
    inherit (rocqPackages) vsrocq-language-server coq-lsp;
  };
})
