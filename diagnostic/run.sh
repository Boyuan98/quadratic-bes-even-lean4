#!/usr/bin/env bash
# Tiny, separate demonstration. It does not import or enter the EvenBES proofs.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
unset LEAN_PATH LEAN_SRC_PATH
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
lean --version | grep -q 'version 4\.36\.0,'
tmp="$(mktemp -d "${TMPDIR:-/tmp}/EvenBES-axioms.XXXXXXXX")"
cp Toy.lean After.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp"
echo 'Inside Toy.lean'
lean -DwarningAsError=true -o Toy.olean Toy.lean
echo 'After importing Toy'
lean -DwarningAsError=true After.lean
