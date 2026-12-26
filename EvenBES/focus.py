#!/usr/bin/env python3
"""Select just Theorem 1.1 (two proofs), the data table and Corollary 1.2.

Filter *declaration* records by dependencies. Keep every expression,
universe and name record with its original number, and keep the original
bytes of every selected declaration. No mathematical input is supplied.
Actual type checking is a separate operation, available via --check and
--suite. Requires Python 3.11+, Lean 4.36.0 for --check, Linux Lean 4.36.0
and nanoda_bin 0.4.17 for --suite. Run with a fresh output directory.
"""
from pathlib import Path
import argparse, sys, importlib.util, hashlib, json, subprocess, shutil
from collections import Counter

assert __debug__
sys.dont_write_bytecode=True
pkg=Path(__file__).resolve().parent
arg=argparse.ArgumentParser(description=__doc__)
arg.add_argument('directory',type=Path)
g=arg.add_mutually_exclusive_group()
g.add_argument('--check',action='store_true',help='Replay with Lean.')
g.add_argument('--suite',action='store_true',help='Replay with six checkers.')
cli=arg.parse_args()
dest=cli.directory.resolve()
dest.mkdir()
assert not dest.is_symlink()
subprocess.run(['sha256sum','--quiet','-c','SHA256SUMS'],cwd=pkg,check=True)
def digest(f):
    with f.open('rb') as inp:return hashlib.file_digest(inp,'sha256').hexdigest()
spec=importlib.util.spec_from_file_location("read_terms",pkg/"trace.py")
tr=importlib.util.module_from_spec(spec)
spec.loader.exec_module(tr)
roots=['BES.'+x for x in (
    'theorem11Standalone','Revision.alternateStandalone',
    'tableD','tablePi','error12','corollary12Rate','strictTwelve',
    'multiplesLimit','corollary12')]
source=pkg/'certificate/proof.jsonl'
old=json.loads((pkg/'logs/export.json').read_text())
assert old['sha256']=='9411a2de6535f618520a2cac43bbf21d64bcc8beb35f4bc4adfc60e33616bc03'
assert digest(source)==old['sha256']
names,types,refs,kind=tr.read_export([('proof.jsonl','export.json')])
index={names[k]:k for k in kind}
assert len(index)==len(kind)
chosen=set()
for r in roots:
    v=index[r]
    assert kind[v]=='thm'
    needed=tr.reachable([v],refs)
    assert {names[k] for k in needed if kind[k]=='axiom'}<=tr.allowed
    print(r,len(needed),'declarations including the theorem itself')
    chosen.update(needed)
assert {names[k] for k in chosen if kind[k]=='axiom'}==tr.allowed
assert all(index[x] in chosen for x in (
    'BES.lower11','BES.upper11','BES.Revision.revisedLower',
    'BES.Revision.revisedUpper','BES.Greedy.matching'))
print('Union of the nine closures',len(chosen))
# An inductive block has to be taken as a whole. If a name from it is
# requested, also include the other constants and their prerequisites.
prefix=tuple(('{"'+key+'":').encode() for key in
             ('inductive','thm','def','opaque','axiom','quot'))
def ids(row):
    (key,data),=row.items()
    if key=='inductive':
        return {n['name'] for part in ('types','ctors','recs') for n in data[part]}
    return {data['name']}
blocks=[]
total=set()
with source.open('rb') as src:
    for row in src:
        if not row.startswith(prefix):continue
        x=ids(json.loads(row))
        assert x and x.isdisjoint(total)
        total.update(x)
        if len(x)>1:blocks.append(x)
assert total==set(kind)
before=chosen.copy()
while True:
    more=set()
    for b in blocks:
        if not chosen.isdisjoint(b):more.update(b-chosen)
    if not more:break
    chosen.update(tr.reachable(more,refs))
print('After including whole inductive blocks',len(chosen))
assert all(set(refs[u])<=chosen for u in chosen)
assert {names[k] for k in chosen if kind[k]=='axiom'}==tr.allowed
for key in ('BES.Tile.cert6','_private.TileCert.0.BES.Tile.cert6._proof_1_1',
            'BES.Templates.allFacts'):
    assert index[key] not in chosen
    print('No dependency on',key)
# Copy the JSON Lines, preserving all bytes and all original indices.
file=dest/'main.jsonl'
top=Counter()
copied=set()
with source.open('rb') as src,file.open('xb') as fp:
    for line in src:
        if line.startswith(prefix):
            value=json.loads(line)
            nn=ids(value)
            if chosen.isdisjoint(nn):continue
            assert nn<=chosen
            copied.update(nn)
            top[next(iter(value))]+=1
        fp.write(line)
assert copied==chosen
assert digest(source)==old['sha256']
info=dict(exporter=old['exporter'],bytes=file.stat().st_size,sha256=digest(file),
          project_roots=len(roots),exported_theorems=top['thm'],exported_defs=top['def'],
          inductive_groups=top['inductive'],axioms=sorted(tr.allowed))
print('Declaration records:',dict(sorted(top.items())))
print('Selected stream:',info['bytes'],'bytes, SHA-256',info['sha256'])
meta=dest/'logs/independent'
meta.mkdir(parents=True)
(meta/'export.json').write_text(json.dumps(info,indent=2)+'\n')
(meta/'theorems.txt').write_text('\n'.join(roots)+'\n')
(dest/'names.tsv').write_text('name\tkind\tselection\n'+''.join(
    names[k]+'\t'+kind[k]+'\t'+('reachable' if k in before else 'inductive block')+'\n'
    for k in sorted(chosen,key=names.__getitem__)))
shutil.copy2(pkg/'kernels.py',dest/'kernels.py')
for f in ('export.json','theorems.txt','names.tsv'):
    p=(dest if f=='names.tsv' else meta)/f
    if (pkg/'focus'/f).is_file():assert p.read_bytes()==(pkg/'focus'/f).read_bytes()
print('SELECTION PASS. Selection does not perform type checking.',flush=True)
if cli.check or cli.suite:
    tools=[] if cli.suite else ['leanchecker']
    subprocess.run([sys.executable,'-u',dest/'kernels.py','check',*tools,
                    '--existing',file],cwd=pkg,check=True)
