#!/usr/bin/env bash
# Standalone replay after lake build. The export can be retained for other tools.
set -euo pipefail
cd "$(dirname "$0")"
out="${1:-run}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
export PATH="$(lean --print-prefix)/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
recheck_export() {
    python3 audit.py prepare "$out"
    mapfile -t thms < "$out/theorems.txt"
    printf "Exporting the dependency closure of %s named theorems from TemplateAll\n" "${#thms[@]}"
    time leanexport TemplateAll -- "${thms[@]}" > "$out/proof.jsonl"
    python3 audit.py export "$out" "$out/proof.jsonl"
    echo 'Checking the export in an empty Lean kernel environment'
    time leanchecker --from-export "$out/proof.jsonl"
    if command -v nanoda_bin >/dev/null; then
        echo 'Checking the same export with the independent Rust verifier Nanoda'
        nanoda_bin --help | sed -n '1p'
        time nanoda_bin nanoda.json < "$out/proof.jsonl" 2>&1 | tee "$out/nanoda.log"
        grep -Eq '^Checked [1-9][0-9]* declarations with no errors' "$out/nanoda.log"
        if grep -Ei '[1-9][0-9]* pretty printer errors?|unable to print' "$out/nanoda.log"; then return 1; fi
        grep -q 'alternateStandalone' "$out/nanoda.log"
        grep -q 'theorem11Standalone'  "$out/nanoda.log"
        grep -q 'theorem BES.Templates.allFacts' "$out/nanoda.log"
        echo 'Nanoda PASS'
    elif [[ "${BES_REQUIRE_NANODA:-0}" == 1 ]]; then
        echo "Nanoda requested but unavailable" >&2
        return 1
    else
        echo 'Nanoda unavailable. Only Lean kernel replay was completed.'
    fi
    echo 'REPLAY PASS'
}
recheck_export 2>&1 | tee "$out/replay.log"
