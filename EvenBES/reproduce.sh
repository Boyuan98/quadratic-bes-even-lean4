#!/usr/bin/env bash
# Build an independent project copy with empty project and Mathlib caches.
set -euo pipefail
cd "$(dirname "$0")"
pkg="$PWD"
if [[ -f SHA256SUMS ]]; then sha256sum --quiet -c SHA256SUMS; fi
if [[ $# -gt 0 ]]; then
    dir="$1"
    mkdir "$dir"
else
    dir="$(mktemp -d "${TMPDIR:-/tmp}/EvenBES.XXXXXXXX")"
fi
dir="$(cd "$dir" && pwd)"
mkdir "$dir/EvenBES" "$dir/cache"
cp -- *.lean lean-toolchain lakefile.toml lake-manifest.json audit.py graph.py nanoda.json verify.sh replay.sh "$dir/EvenBES/"
cd "$dir/EvenBES"
printf 'Fresh project %s\n' "$PWD"
test ! -e .lake
unset LEAN_PATH LEAN_SRC_PATH BES_OUT BES_QUICK
export MATHLIB_CACHE_DIR="$dir/cache/mathlib"
export XDG_CACHE_HOME="$dir/cache"
export BES_GET_CACHE=1
bash verify.sh
if [[ -f "$pkg/certificate/proof.jsonl" ]]; then
    cmp "$pkg/certificate/proof.jsonl" "$PWD/run/proof.jsonl"
    echo 'The new proof export is byte-identical to the certificate.'
fi
printf 'Audit logs in %s/run\n' "$PWD"
