#!/usr/bin/env bash
# Run after Lake has completed a build of this project.
set -euo pipefail
cd "${1:-$(dirname "$0")}"
test -f .lake/build/lib/lean/TemplateAll.olean
unset LEAN_PATH LEAN_SRC_PATH
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_NUM_THREADS=1
out="${BES_OUT:-run}"
mkdir -p "$out"
{
    date -u
    lean --version
    echo 'Replaying TemplateAll with all modules in its import environment'
    echo 'lake --no-cache env leanchecker -v --fresh TemplateAll'
    time lake --no-cache env leanchecker -v --fresh TemplateAll
    echo 'FRESH PASS (exit 0)'
    date -u
} 2>&1 | tee "$out/kernel-fresh.log"
