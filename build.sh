#!/usr/bin/env bash
# The paper needs only pdfLaTeX and standard packages. The Chinese note is optional.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
    ""|--notes) ;;
    *) printf '%s\n' 'Usage: bash build.sh [--notes]' >&2; exit 2 ;;
esac
mkdir -p build
python3 check_counts.py | tee build/counts.log
python3 manuscript.py
compile_pdf() {
    local exe="$1" name="$2" i
    (
        cd build
        for i in 1 2 3; do
            if ! "$exe" -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode "../$name.tex" > "$name-$i.log" 2>&1; then
                tail -40 "$name-$i.log"
                exit 1
            fi
            cp "$name.aux" "$name-$i.aux"
            cp "$name.out" "$name-$i.out"
        done
        cmp "$name-2.aux" "$name-3.aux"
        cmp "$name-2.out" "$name-3.out"
        if grep -Ei 'LaTeX Warning|Warning:|undefined references|undefined citation|Overfull \\[hv]box|Missing character|^!|error:' "$name-3.log"; then
            echo "Review the diagnostics in build/$name-3.log" >&2
            exit 1
        fi
        test -s "$name.pdf"
        grep -F 'Output written on' "$name-3.log"
        echo "$name references stable, clean final pass"
    )
}
compile_pdf pdflatex EvenBES-Revised
compile_pdf pdflatex EvenBES-Templates
if [[ "${1:-}" == --notes ]]; then
    compile_pdf xelatex EvenBES-Revision-Notes-zh
fi
echo 'The generated PDFs and logs are in build/.'
