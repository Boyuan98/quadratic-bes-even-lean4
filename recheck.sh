#!/usr/bin/env bash
# Unified entry point. Original package files are read-only inputs.
set -euo pipefail
pkg="$(cd "$(dirname "$0")" && pwd)"
usage() {
  echo 'Usage: bash recheck.sh offline | {cache|source} NEW_DIRECTORY | compare CACHE_DIRECTORY SOURCE_DIRECTORY' >&2
  exit 2
}
python3 "$pkg/baseline.py"
case "${1:-offline}" in
  offline)
    [[ $# -le 1 ]] || usage
    exec bash "$pkg/offline.sh" ;;
  cache|source)
    [[ $# -eq 2 ]] || usage
    dest="$(realpath -m "$2")"
    [[ ! -e "$dest" ]] || { echo 'Please choose a new output path.' >&2; exit 2; }
    if [[ "$1" == cache ]]; then
        bash "$pkg/reproduce.sh" "$dest"
    else
        bash "$pkg/from-source.sh" "$dest"
    fi
    project="$dest/EvenBES"
    python3 "$pkg/baseline.py" "$project/run"
    python3 "$pkg/review.py" "$project"
    BES_EXTEND=1 bash "$pkg/independent.sh" "$project"
    if [[ "${BES_FRESH:-0}" == 1 ]]; then
       bash "$pkg/fresh-kernel.sh" "$project"
    fi
    if [[ -e "$pkg/logs/display/all-types.log" ]]; then
       cmp "$project/run/display/all-types.log" "$pkg/logs/display/all-types.log"
       echo 'All displayed types and axiom lists agree with the package.'
    fi
    echo "RECHECK PASS ($1)"
    ;;
  compare)
    [[ $# -eq 3 ]] || usage
    a="$(realpath "$2")/EvenBES/run"
    b="$(realpath "$3")/EvenBES/run"
    bash "$pkg/compare.sh" "$a" "$b"
    for f in display/all-types.log display/review.log display/closure.tsv independent/full.jsonl independent/export.json locations.tsv index.tsv; do
      cmp "$a/$f" "$b/$f"
      printf 'byte-identical  '
      (cd "$a"; sha256sum "$f")
    done
    echo 'EXTENDED COMPARISON PASS'
    ;;
  *) usage ;;
esac
