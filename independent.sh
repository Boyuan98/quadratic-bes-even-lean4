#!/usr/bin/env bash
# A second specification, typechecked with the project's own modules absent.
set -euo pipefail
pkg="$(cd "$(dirname "$0")" && pwd)"
cd "${1:-$pkg}"
proj="$PWD"
test -f .lake/build/lib/lean/Paper.olean
unset LEAN_PATH LEAN_SRC_PATH
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
full="$(lake --no-cache env printenv LEAN_PATH)"
lib="$(python3 - "$full" "$proj" <<'PY'
import sys,os
from pathlib import Path
p=Path(sys.argv[2]).resolve()
paths=[Path(x).resolve() for x in sys.argv[1].split(os.pathsep) if x]
own=p/'.lake/build/lib/lean'
assert own in paths
others=[str(x) for x in paths if x!=own]
assert not any((Path(x)/'Paper.olean').exists() for x in others)
print(os.pathsep.join(others))
PY
)"
out="$proj/run/independent"
mkdir -p "$out"
work="$(mktemp -d "$proj/run/spec.XXXXXXXX")"
cp "$pkg/independent/"*.lean "$work/"
cd "$work"
run_spec() {
    date -u
    lean --version
    echo "Testing the mathematical specification without any EvenBES modules on the search path."
    LEAN_PATH="$lib" lean -DwarningAsError=true -o IndependentSpec.olean IndependentSpec.lean
    echo "Independent specification PASS"
    export LEAN_PATH="$work:$full"
    lean -DwarningAsError=true -o IndependentCheck.olean IndependentCheck.lean
    echo "Independent mathematical statement PASS"
    leanchecker -v IndependentCheck
    mapfile -t inv < "$pkg/independent/inversion.txt"
    echo 'Separately checking the inversion and fixed ideal identities'
    lean -DwarningAsError=true -o Inversion.olean Inversion.lean 2>&1 | tee "$out/inversion.log"
    for invth in Inversion.markedOver Inversion.choicesOver Inversion.totalOver "${inv[@]}"; do
        grep -Fq "'$invth' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/inversion.log"
    done
    leanchecker -v Inversion
    lean -DwarningAsError=true -o Extended.olean Extended.lean
    echo 'INVERSION PASS'
    if [[ "${BES_EXTEND:-0}" == 1 ]]; then
        echo "Exporting all project roots plus three independent statements and ten additional identities"
        mapfile -t roots < "$proj/run/theorems.txt"
        time leanexport Extended -- "${roots[@]}" Independent.verified Independent.revisedVerified Independent.templatesVerified "${inv[@]}" > "$out/full.jsonl"
        cp "$proj/run/theorems.txt" "$out/theorems.txt"
        printf '%s\n' Independent.verified Independent.revisedVerified Independent.templatesVerified >> "$out/theorems.txt"
        cat "$pkg/independent/inversion.txt" >> "$out/theorems.txt"
        python3 "$pkg/audit.py" export "$out" "$out/full.jsonl"
        if [[ -f "$pkg/certificate/independent.append.jsonl" ]]; then
          cat "$pkg/certificate/proof.jsonl" "$pkg/certificate/independent.append.jsonl" | cmp - "$out/full.jsonl"
          echo 'Extended export is byte-identical to the concatenated certificate.'
        fi
        sha256sum "$out/full.jsonl"
    fi
    date -u
}
run_spec 2>&1 | tee "$out/check.log"
for th in equivalent arbitraryVertices verified revisedVerified templatesVerified; do
    grep -Fq "'Independent.$th' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/check.log"
done
if grep -E 'error:|warning:|sorryAx' "$out/check.log"; then exit 1; fi
echo 'INDEPENDENT PASS' | tee -a "$out/check.log"
