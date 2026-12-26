#!/usr/bin/env python3
"""Check the original proof files, supplementary isolation and extra specifications."""
import hashlib, json, csv, re, sys, tomllib
from pathlib import Path
if not __debug__: raise RuntimeError('Run without Python optimization.')
root=Path(__file__).resolve().parent
sumfile=root/'baseline.sha256'
orig={}
for line in sumfile.read_text().splitlines():
    digest,name=line.split('  ',1)
    assert re.fullmatch(r'[A-Za-z0-9_]+\.lean',name)
    p=root/name
    assert hashlib.sha256(p.read_bytes()).hexdigest()==digest,name
    orig[p.stem]=digest
targets=set(tomllib.loads((root/'lakefile.toml').read_text())['defaultTargets'])
new={m for m in targets if m.startswith("Revision")}
supp={m for m in targets if m.startswith("Template")}
assert targets==set(orig)|new|supp and len(targets)==len(orig)+len(new)+len(supp)
assert len(orig)==201 and len(new)==34 and len(supp)==13
reads={m:(root/(m+'.lean')).read_text() for m in targets}
imports={m:set(re.findall(r'^(?:public )?import (\w+)$',s,re.M))&targets for m,s in reads.items()}
def closure(st):
    v=set(st)
    while True:
        step=v|{k for m in v for k in imports[m]}
        if v==step:return v
        v=step
for name,req in [('Paper',set(orig)),('Revision',set(orig)|new),('TemplateAll',targets)]:
    got=closure({name})
    assert got==req,(name,got^req)
    print(f'{name} imports {len(got)} local modules including itself.')
for fname in ('IndependentSpec','IndependentCheck','Inversion','Extended'):
    code=(root/'independent'/(fname+'.lean')).read_text()
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe|postulate|implemented_by|trustCompiler|ofReduceBool|ofReduceNat|run_cmd|elab|macro|initialize|opaque)\b',code)
    if fname=='Inversion':
        added=['Inversion.'+n for n in re.findall(r'^(?:theorem|lemma) (\w+) ',code,re.M)]
        assert len(added)==len(set(added))==10
        assert added==(root/'independent'/'inversion.txt').read_text().splitlines()
        assert re.findall(r'^(?:public )?import (\w+)$',code,re.M)==['RevisionMarked']
    if fname=='Extended':
        assert code.strip()=='import IndependentCheck\nimport Inversion'
    if fname=='IndependentSpec':
        assert not re.search(r'^import (?!Mathlib\.)',code,re.M)
        assert not re.search(r'\bBES\b',code)
print('Original modules, independent imports and separate proof trees PASS')
if len(sys.argv)>1:
    run=Path(sys.argv[1]).resolve()
    info=json.loads((run/'summary.json').read_text())
    inv=(run/'theorems.txt').read_text().splitlines()
    assert len(inv)==info['source_theorems'] and len(set(inv))==len(inv)
    assert info['modules']==len(targets)
    for (tag,stmt) in [('main','BES.theorem11Standalone'),('alternative','BES.Revision.alternateStandalone'),('templates','BES.Templates.allFacts')]:
        with (run/(tag+'.tsv')).open() as fp:
            rows=list(csv.DictReader(fp,delimiter='\t'))
        assert {r['declaration'] for r in rows if not r['predecessor_in_shortest_path']}=={stmt}
        if tag!='templates':assert not any(r['module'] in supp for r in rows)
    print('Published dependencies agree with module separation.')
