#!/usr/bin/env bash
set -euo pipefail
a="$1"
b="$2"
echo 'Comparison across separately built copies'
date -u
for f in proof.jsonl export.json target.log inspect.log declarations.tsv summary.json references.tsv paths.tsv alternative.tsv templates.tsv main.tsv closure.tsv statement-constants.txt alternative-constants.txt; do
    cmp "$a/$f" "$b/$f"
    printf 'byte-identical  '
    (cd "$b" && sha256sum "$f")
done
echo 'CMP PASS'
