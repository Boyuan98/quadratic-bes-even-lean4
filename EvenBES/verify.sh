#!/usr/bin/env bash
# Run from a fresh checkout. The delivered logs/ directory is never modified.
set -euo pipefail
cd "$(dirname "$0")"
out="${BES_OUT:-run}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
export PATH="$(lean --print-prefix)/bin:$PATH"
run_test() {
    local name="$1" file="$1"
    if [[ "$name" == "CheckTarget" ]]; then file=target; fi
    echo "Checking $name"
    if ! lean -DwarningAsError=true "$name.lean" >"$out/$file.log" 2>&1; then
        tail -70 "$out/$file.log"
        return 1
    fi
}
verify_all() {
    date -u
    lean --version
    lake --version
    python3 --version
    lean --version | grep -q 'version 4\.36\.0,'
    python3 audit.py prepare "$out"
    if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Finset/Union.olean ]] || [[ "${BES_GET_CACHE:-0}" == 1 ]]; then
        mapfile -t imports < "$out/mathlib-roots.txt"
        if ! lake exe cache get "${imports[@]}" >"$out/cache.log" 2>&1; then
            tail -30 "$out/cache.log"
            return 1
        fi
        echo "Mathlib dependency cache ready"
    else
        echo "Reusing pinned dependency cache" | tee "$out/cache.log"
    fi
    python3 audit.py versions "$out"
    echo "Building the entire Lake project"
    if ! lake build > "$out/build.log" 2>&1; then
        tail -80 "$out/build.log"
        return 1
    fi
    tail -1 "$out/build.log"
    if grep -E 'warning:|error:|sorryAx' "$out/build.log"; then return 1; fi
    LEAN_PATH="$(lake env printenv LEAN_PATH)"
    export LEAN_PATH
    while IFS= read -r f; do run_test "$f"; done < "$out/checks.txt"
    echo "Auditing the complete imported environment"
    if ! lean -DwarningAsError=true Inspect.lean > "$out/inspect.log" 2>&1; then
        tail -20 "$out/inspect.log"
        return 1
    fi
    python3 audit.py collect "$out"
    python3 graph.py "$out"
    if [[ "${BES_QUICK:-0}" != 1 ]]; then
        bash replay.sh "$out"
    else
        echo 'Quick mode only. Kernel replay and external verification were not run.'
    fi
    date -u
    echo "PASS"
}
verify_all 2>&1 | tee "$out/verify.log"

