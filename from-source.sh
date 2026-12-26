#!/usr/bin/env bash
# Optional complete rebuild of the dependency modules and the project.
# Starts in a new directory. Requires CPU time, disk space and network for Git.
set -euo pipefail
cd "$(dirname "$0")"
pkg="$PWD"
if [[ -f SHA256SUMS ]]; then sha256sum --quiet -c SHA256SUMS; fi
if [[ $# -gt 0 ]]; then
    dir="$1"
    mkdir "$dir"
else
    dir="$(mktemp -d "${TMPDIR:-/tmp}/EvenBES-source.XXXXXXXX")"
fi
dir="$(cd "$dir" && pwd)"
mkdir "$dir/EvenBES" "$dir/cache"
cp -- *.lean lean-toolchain lakefile.toml lake-manifest.json audit.py graph.py nanoda.json replay.sh verify.sh "$dir/EvenBES/"
cd "$dir/EvenBES"
unset LEAN_PATH LEAN_SRC_PATH BES_OUT BES_QUICK
export PATH="$(lean --print-prefix)/bin:$PATH"
export MATHLIB_CACHE_DIR="$dir/cache/mathlib"
export XDG_CACHE_HOME="$dir/cache"
export MATHLIB_NO_CACHE_ON_UPDATE=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
out="$PWD/run"
mkdir "$out"
source_run() {
    date -u
    echo "Fresh source project $PWD"
    test ! -e .lake
    lean --version
    lake --version
    python3 --version
    lean --version | grep -q 'version 4\.36\.0,'
    python3 audit.py prepare "$out"
    echo "MATHLIB_NO_CACHE_ON_UPDATE=$MATHLIB_NO_CACHE_ON_UPDATE, LEAN_NUM_THREADS=$LEAN_NUM_THREADS"
    echo 'Materializing the pinned Git checkouts with lake --no-cache env'
    lake --no-cache env true > "$out/fetch.log" 2>&1 || { tail -50 "$out/fetch.log"; return 1; }
    python3 audit.py versions "$out"
    python3 - <<'PY'
from pathlib import Path
paths=list(Path('.lake').rglob('*.olean'))
outputs=[p for p in paths if 'build/lib/lean' in p.as_posix()]
if outputs:raise SystemExit(f'Unexpected pre-existing build outputs: {outputs[:3]}')
print('Before build: 0 .olean modules under any build/lib/lean.')
for f in paths:print('  Other .olean file:', f)
PY
    echo 'Running lake --no-cache --rehash build'
    date -u
    if ! time lake --no-cache --rehash build > "$out/build.log" 2>&1; then
        tail -60 "$out/build.log"
        return 1
    fi
    tail -1 "$out/build.log"
    if grep -E '^error:|sorryAx' "$out/build.log"; then return 1; fi
    grep -E '^warning:' "$out/build.log" > "$out/warnings.log" || true
    echo "Warnings in dependency and project build: $(wc -l < "$out/warnings.log")"
    python3 audit.py versions "$out"
    python3 - <<'PY'
from pathlib import Path
import re
lines=Path('run/build.log').read_text()
stats={}
for p in Path('.lake/packages').iterdir():
    files=list((p/'.lake/build/lib/lean').rglob('*.olean'))
    stats[p.name]=len(files)
print('Compiled dependencies:',sorted(stats.items()))
print('Compiled project modules:',len(list(Path('.lake/build/lib/lean').rglob('*.olean'))))
if stats.get('mathlib',0)==0 or 'Built Mathlib.' not in lines:raise SystemExit('No source build of Mathlib found')
if 'Built Paper' not in lines:raise SystemExit('No source build of Paper found')
PY
    LEAN_PATH="$(lake --no-cache env printenv LEAN_PATH)"
    export LEAN_PATH
    while IFS= read -r name; do
        file="$name"
        if [[ "$file" == CheckTarget ]]; then file=target; fi
        echo "Testing $name"
        lean -DwarningAsError=true "$name.lean" >"$out/$file.log" 2>&1 || { tail -40 "$out/$file.log"; return 1; }
    done < "$out/checks.txt"
    lean -DwarningAsError=true Inspect.lean > "$out/inspect.log" 2>&1
    python3 audit.py collect "$out"
    python3 graph.py "$out"
    mapfile -t roots < "$out/theorems.txt"
    echo "Exporting ${#roots[@]} theorem roots from the source build"
    time leanexport TemplateAll -- "${roots[@]}" > "$out/proof.jsonl"
    python3 audit.py export "$out" "$out/proof.jsonl"
    if [[ -e "$pkg/certificate/proof.jsonl" ]]; then
        cmp "$pkg/certificate/proof.jsonl" "$out/proof.jsonl"
        echo 'The new proof export is byte-identical to the certificate.'
    fi
    date -u
    echo "SOURCE PASS"
    echo "Source build artifacts in $out"
}
source_run 2>&1 | tee "$out/source.log"
