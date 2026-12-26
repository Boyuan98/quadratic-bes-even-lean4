#!/usr/bin/env python3
"""Verify the route to the extremal limit in the supplementary proof.
Only the declarations in the original certificate plus its new suffix are
used to identify dependencies. The input need not fit in memory.
"""
import sys, json, importlib.util
from pathlib import Path
from collections import deque

assert __debug__
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
pkg=here.parent
spec=importlib.util.spec_from_file_location("proof_trace",pkg/"trace.py")
tr=importlib.util.module_from_spec(spec)
spec.loader.exec_module(tr)
r="BES.Order10."
roots=(here/"extra.txt").read_text().splitlines()
assert len(roots)==36 and len(set(roots))==36
tr.targets.update({"additional"+str(i):name for i,name in enumerate(roots)})
parts=[("proof.jsonl","export.json"),("independent.append.jsonl","independent/export.json"),
       ("steps.append.jsonl",here/"export.json")]
names,types,deps,kinds=tr.read_export(parts)
dd={names[i]:sorted(names[j] for j in ds) for i,ds in deps.items()}
kind={names[k]:v for k,v in kinds.items()}
assert all(kind[n]=="thm" for n in roots)
axs={n for n in dd if kind[n]=="axiom"}
assert axs==tr.allowed
order=r+'sequentialLimit'
seen=tr.reachable([order],dd)
assert seen & axs==tr.allowed
print('Extra public declarations',len(roots))
print('Sequential limit reaches',len(seen),'declarations including library dependencies.')
print('Axioms',sorted(seen&axs))
print('Type references',sorted(names[k] for k in types[names.index(order)]))
assert not any(n.startswith("BES.Sharp82.") for n in seen)
for m in ("main","alternative","templates"):
    assert not set(roots)&tr.reachable([tr.targets[m]],dd)
    print(m,'has no dependency on the new results.')
def path(start,goal):
    queue=deque([start])
    prev={start:None}
    while queue:
        a=queue.popleft()
        if a==goal:
            row=[]
            while a:
                row.append(a)
                a=prev[a]
            return list(reversed(row))
        for b in dd[a]:
            if b not in prev:
                prev[b]=a
                queue.append(b)
    raise ValueError(goal)
forbid=['BES.Tile.cert6','BES.Revision.revisedLimit','BES.Revision.revisedUpper',
        'BES.theorem11Standalone','BES.Revision.alternateStandalone','BES.Revision.Sparse.light',
        'BES.Revision.admBound','BES.Construct.throughAssembly','BES.theorem11Raw']
for n in forbid:
    assert n in dd and n not in seen,n
print('Not used:',', '.join(forbid))
via=[
    'BES.Revision.revisedLower',
    'BES.Revision.Subsums.finite94',
    'BES.Revision.Sparse.byBlocks',
    'BES.Revision.Sparse.exactTotal',
    'BES.Revision.Sparse.gainVia83',
    r+'selectModels',r+'completion',r+'paidEq',r+'askedForIff',r+'optionsEq',
    r+'actualPairs',r+'everyPrefix',r+'Prefix.eligible',r+'Prefix.image',r+'visit',
    r+'run',r+'write']
for goal in via:
    p=path(order,goal)
    print(' -> '.join(p))
for goal in ['BES.Block.forestCount','BES.Block.shadowCount']:
    print(' -> '.join(path('BES.Sharp82.sharp',goal)))
print('Additional public declarations used in the sequential limit:')
print(', '.join(sorted(seen & set(roots))))
print('Additional public declarations checked separately:')
print(', '.join(sorted(set(roots)-seen)))
print('ADDITIONAL TRACE PASS')
