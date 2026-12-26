#!/usr/bin/env python3
"""Check manuscript labels, citations, theorem numbers and crosswalk integrity.
Use this script in the unmodified submission package. Python standard library.
"""
import csv
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run the checks without Python optimization.")
txt = (root/'EvenBES-Revised.tex').read_text(encoding='utf8')
labels = re.findall(r'\\label\{([^}]+)\}', txt)
refs = re.findall(r'\\(?:eq|auto|page)?ref\{([^}]+)\}', txt)
bibs = re.findall(r'\\bibitem\{([^}]+)\}', txt)
cites = {x.strip() for s in re.findall(r'\\cite(?:\[[^\]]+\])?\{([^}]+)\}',txt) for x in s.split(',')}
assert len(set(labels)) == len(labels)
assert set(labels) == set(refs)
assert len(set(bibs)) == len(bibs) and set(bibs) == cites
assert not re.search(r'\\begin\{(?:theorem|claim|lemma|corollary)\}\s*\[',txt)
assert not re.search(r'\\(?:input|include|bibliography|includegraphics)\{',txt)
print(f"English source: {len(labels)} labels and {len(refs)} references, {len(bibs)} bibliography entries, all used.")
sections = re.split(r'\\section\{',txt)[1:]
numbered = {}
for n,sec in enumerate(sections,1):
    for i,m in enumerate(re.finditer(r'\\begin\{(theorem|claim|lemma|corollary)\}',sec),1):
        numbered[f"{n}.{i}"] = m[1]
assert len(sections)==12 and len(numbered)==30
assert txt.count(r'\begin{equation}')==7
supp = (root/'EvenBES-Templates.tex').read_text(encoding='utf8')
assert not re.search(r'\\begin\{(?:theorem|claim|lemma|corollary)\}\s*\[',supp)
assert not re.search(r'\\(?:input|include|bibliography|includegraphics)\{',supp)
labs=re.findall(r'\\label\{([^}]+)\}',supp)
refs2=re.findall(r'\\ref\{([^}]+)\}',supp)
assert len(labs)==len(set(labs))==4 and set(refs2)==set(labs)
for i,m in enumerate(re.finditer(r'\\begin\{(theorem|lemma)\}',supp),1):numbered[chr(64+i)]=m[1]
assert len(numbered)==34
def rows(name):
    with (root/name).open(encoding='utf8') as f:
        return list(csv.DictReader(f, delimiter='\t'))
table=rows("claims.tsv")
decls={row['declaration']:row for row in rows("logs/declarations.tsv")}
in_main={row['declaration'] for row in rows("logs/main.tsv")}
in_second={row['declaration'] for row in rows("logs/alternative.tsv")}
in_supp={row['declaration'] for row in rows('logs/templates.tsv')}
names=set()
for row in table:
    n = row["number"]
    assert numbered[n]=={"定理":"theorem","引理":"lemma","断言":"claim","推论":"corollary"}[row["kind"]]
    c = row["declaration"]
    assert decls[c]["kind"]=="thm"
    assert decls[c]["axioms"]==row["axioms"]
    assert set(filter(None,row["axioms"].split(','))) <= {"Classical.choice","Quot.sound","propext"}
    assert (c in in_main)==(row['used_original']=='yes')
    assert (c in in_second)==(row['used_revision']=='yes')
    assert (c in in_supp)==(row['used_supplement']=='yes')
    assert row['document']==('EvenBES-Templates.pdf' if n in 'ABCD' else 'EvenBES-Revised.pdf')
    names.add(c)
assert set(numbered)=={r["number"] for r in table}
assert len(names)==234 and len(table)==245
print(f"{len(sections)} sections, {len(numbered)-4} numbered results, 7 numbered equations. Supplement: 4 numbered results.")
print(f"Verified {len(table)} references to {len(names)} theorems against the three dependency closures and the axiom log.")
reply=rows("replies.tsv")
assert set(range(1,12))=={int(r['item']) for r in reply}
source={r['declaration']:r for r in rows("logs/index.tsv")}
points=rows("logs/coordinates.tsv")
assert len(points)==33
for r in reply:
    t=source[r['declaration']]
    assert t['line']==r['lean_line'] and r['module']==t['module']+'.lean'
    assert r['theorem'] in numbered and decls[r['declaration']]['kind']=='thm'
    for side in ('original','revision'):
        items=[p for p in points if p['item']==r['item'] and p['version']==side]
        assert items and r[side+'_page_line']==','.join(p['page']+'/'+p['line'] for p in items)
import hashlib
tex=(root/'EvenBES-Revised.tex').read_bytes()
assert {r['tex_sha256'] for r in points if r['version']=='revision'}=={hashlib.sha256(tex).hexdigest()}
print(f"11 review items, {len(points)} page and line references, {len(reply)} checked Lean links.")
print("Manuscript inventory PASS")
