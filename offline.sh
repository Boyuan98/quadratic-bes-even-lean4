#!/usr/bin/env bash
# Recheck the exact exported proof objects. Does not invoke Lake or contact the network.
# A local Lean 4.36.0 installation is required.
set -euo pipefail
cd "$(dirname "$0")"
[[ -e certificate/proof.jsonl && -e logs/export.json && -e SHA256SUMS ]]
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [[ ${BES_OFFLINE_OUT:-} ]]; then
    out="$BES_OFFLINE_OUT"
    mkdir -p "$out"
else
    out="$(mktemp -d "${TMPDIR:-/tmp}/EvenBES-offline.XXXXXXXX")"
fi
out="$(cd "$out" && pwd)"
echo "Writing replay log to $out/offline.log"
verify_export() {
    date -u
    sha256sum --quiet -c SHA256SUMS
    echo 'Package SHA-256 manifest PASS'
    export PATH="$(lean --print-prefix)/bin:$PATH"
    lean --version
    lean --version | grep -q 'version 4\.36\.0,'
    python3 audit.py prepare "$out"
    python3 audit.py export "$out" certificate/proof.jsonl
    cmp logs/export.json "$out/export.json"
    echo 'Checking the extension for the independently specified result'
    extra="$out/independent"
    mkdir -p "$extra"
    cp "$out/theorems.txt" "$extra/theorems.txt"
    printf '%s\n' Independent.verified Independent.revisedVerified Independent.templatesVerified >> "$extra/theorems.txt"
    cat independent/inversion.txt >> "$extra/theorems.txt"
    file="$(mktemp "$extra/all.XXXXXXXX.jsonl")"
    cat certificate/proof.jsonl certificate/independent.append.jsonl > "$file"
    python3 audit.py export "$extra" "$file"
    cmp logs/independent/export.json "$extra/export.json"
    echo 'Replaying the extended proof in an empty Lean kernel environment'
    time leanchecker --from-export "$file"
    if command -v nanoda_bin >/dev/null; then
        echo 'Rechecking the identical file with Nanoda'
        nanoda_bin --help | sed -n '1p'
        time nanoda_bin independent/nanoda.json < "$file" 2>&1 | tee "$out/nanoda.log"
        grep -Eq '^Checked [1-9][0-9]* declarations with no errors' "$out/nanoda.log"
        grep -q 'theorem11Standalone' "$out/nanoda.log"
        grep -q 'theorem BES.Revision.alternateStandalone' "$out/nanoda.log"
        grep -q 'theorem Independent.verified' "$out/nanoda.log"
        grep -q 'theorem Independent.revisedVerified' "$out/nanoda.log"
        if grep -Ei '[1-9][0-9]* pretty printer errors?|unable to print' "$out/nanoda.log"; then return 1; fi
        grep -q 'theorem Independent.templatesVerified' "$out/nanoda.log"
        grep -q 'theorem BES.Templates.allFacts' "$out/nanoda.log"
        grep -q 'theorem Inversion.sameColumns' "$out/nanoda.log"
        grep -q 'theorem Inversion.originalTable' "$out/nanoda.log"
        echo 'Nanoda PASS'
    elif [[ "${BES_REQUIRE_NANODA:-0}" == 1 ]]; then
        echo 'Nanoda requested but unavailable' >&2
        return 1
    else
        echo 'Nanoda unavailable. Only the default Lean kernel was run.'
    fi
    date -u
    echo 'OFFLINE PASS'
}
verify_export 2>&1 | tee "$out/offline.log"
