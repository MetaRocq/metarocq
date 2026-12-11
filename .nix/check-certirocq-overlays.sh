#!/bin/sh
# Checks that the CertiRocq overlays (.nix/coq-overlays/CertiRocq*) are those of the
# CertiRocq version that CI builds: its main branch, or the CertiRocq PR that the first
# line of the PR's description links to (certirocqVersion in .nix/config.nix, which
# reads the description from PR_BODY). They are copies of CertiRocq's: when CertiRocq
# changes its overlays, or a MetaRocq PR builds a CertiRocq PR that does, copy them
# again (the command is printed on failure). Run by the certirocq-overlays job of the
# Nix CI, and locally with PR_BODY set to try a description.
set -eu
cd "$(dirname "$0")/.."

version=$(nix-instantiate --eval --json --expr \
  '(import ./.nix/config.nix).bundles."rocq-9.1".coqPackages.CertiRocq.override.version' \
  | tr -d '"')
case $version in
  "#"*) ref=refs/pull/${version#\#}/head ;;
  *) ref=refs/heads/$version ;;
esac
echo "CertiRocq version: $version ($ref)"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git -C "$tmp" init -q
git -C "$tmp" fetch -q --depth 1 https://github.com/CertiRocq/certirocq.git "$ref"
git -C "$tmp" checkout -q FETCH_HEAD -- .nix/coq-overlays

status=0
for name in $(for d in "$tmp"/.nix/coq-overlays/CertiRocq* .nix/coq-overlays/CertiRocq*; do
                basename "$d"; done | sort -u); do
  if ! diff -ru "$tmp/.nix/coq-overlays/$name" ".nix/coq-overlays/$name"; then
    status=1
  fi
done
if [ "$status" -ne 0 ]; then
  echo "The CertiRocq overlays differ from those of CertiRocq $version: copy them with" >&2
  echo "  git fetch https://github.com/CertiRocq/certirocq.git $ref &&" >&2
  echo "  rm -rf .nix/coq-overlays/CertiRocq* && git checkout FETCH_HEAD -- \$(git ls-tree --name-only FETCH_HEAD .nix/coq-overlays/ | grep '/CertiRocq')" >&2
else
  echo "The CertiRocq overlays are those of CertiRocq $version"
fi
exit "$status"
