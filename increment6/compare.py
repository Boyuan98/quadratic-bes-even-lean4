#!/usr/bin/env python3
"""Compare two leanexport 3.1.0 streams, accounting for renumbered nodes.

The common prefix is compared byte for byte. For the rest we intern names,
levels and expression nodes across both files, using a shared exact tuple
dictionary. A term in the unchanged prefix is identified by its exact id.
No hash alone is used as a test for equality. Other than the proof of
BES.Tile.cert6, we check all common declarations including types, bodies, binder
flags, universe levels and reduction hints. We separately inspect the
spelling of one bound variable in the type of Independent.required. The new proof uses
a set of private lemmas. Run a kernel checker separately.
"""
import json, sys, hashlib
from pathlib import Path
from itertools import chain

if not __debug__ or len(sys.argv)!=3:
    raise SystemExit("python3 increment6/compare.py ORIGINAL/full.jsonl NEW/full.jsonl")
a,b=map(Path,sys.argv[1:])
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
print("Original  ",sha(a))
print("Increment ",sha(b))
names=['']
common=set()
count=[1,1,0]
def namekey(node):
    if 'str' in node:
        x=node['str']
        return x['pre'],'str',x['str']
    x=node['num']
    return x['pre'],'num',x['i']
def extend(key):
    parent,tag,v=key
    if parent: return names[parent]+'.'+str(v)
    return str(v)

def declarations(row):
    assert len(row)==1
    k,v=next(iter(row.items()))
    if k=='inductive':
        assert set(v)=={'types','ctors','recs'}
        for group in ('types','ctors','recs'):
            for sub in v[group]:
                yield group,sub
    else:
        assert k in ('axiom','def','thm','opaque','quot'),k
        yield k,v

def prefix(left,right):
    total=0
    while True:
        p=left.readline()
        q=right.readline()
        if p!=q: break
        if not p: raise ValueError("Expected two different proof files")
        total+=len(p)
        if p.startswith(b'{"in":'):
            row=json.loads(p)
            assert row["in"]==count[0]
            names.append(extend(namekey(row)))
            count[0]+=1
        elif p.startswith(b'{"il":'):
            count[1]+=1
        elif b'"ie":' in p:
            count[2]+=1
        elif p.startswith(b'{"meta":'):
            assert json.loads(p)['meta']['format']['version']=='3.1.0'
        else:
            for k,v in declarations(json.loads(p)):
                n=names[v["name"]]
                assert n not in common
                common.add(n)
    print("Byte-identical prefix",total,"bytes,",len(common),"declarations.")
    # The two exports normally share more than 6 million expression records.
    if count[2]<5000000 and a.stat().st_size>300000000:
        raise ValueError("Unexpected early change in the proof file")
    return p,q

pools=[{}, {}, {}]
def body(iterator):
    data={}
    idx=[[],[],[]]
    def intern(typ,old,key):
        assert old==count[typ]+len(idx[typ]),(typ,old,count[typ]+len(idx[typ]))
        pool=pools[typ]
        new=pool.setdefault(key,count[typ]+len(pool))
        idx[typ].append(new)
        if typ==0 and new==len(names):names.append(extend(key))
    def N(x):return x if x<count[0] else idx[0][x-count[0]]
    def U(x):return x if x<count[1] else idx[1][x-count[1]]
    def E(x):return x if x<count[2] else idx[2][x-count[2]]
    def expr(row):
        assert len(row)==1
        k,v=next(iter(row.items()))
        if k=='const':
            assert set(v)=={'name','us'}
            return k,N(v['name']),tuple(map(U,v['us']))
        if k=='app':
            assert set(v)=={'fn','arg'}
            return k,E(v['fn']),E(v['arg'])
        if k in ('lam','forallE'):
            assert set(v)=={'binderInfo','name','type','body'}
            return k,v['binderInfo'],N(v['name']),E(v['type']),E(v['body'])
        if k=='letE':
            assert set(v)=={'name','type','value','body','nondep'}
            return k,N(v['name']),E(v['type']),E(v['value']),E(v['body']),v['nondep']
        if k=='sort':return k,U(v)
        if k=='proj':
            assert set(v)=={'typeName','idx','struct'}
            return k,N(v['typeName']),v['idx'],E(v['struct'])
        assert k in ('bvar','strVal','natVal'),k
        return k,v
    def decl(v):
        for key,z in v.items():
            if key in ('name','induct','ctor'): v[key]=N(z)
            elif key in ('all','levelParams','ctors'):v[key]=list(map(N,z))
            elif key in ('type','value','rhs'):v[key]=E(z)
            elif key=='rules':
                for sub in z:decl(sub)
            else:
                assert key in {'kind','hints','isUnsafe','safety','numParams','numIndices','numNested',
                       'isRec','isReflexive','numFields','cidx','k','numMinors','numMotives','nfields'},key
        return v
    for raw in iterator:
        row=json.loads(raw)
        if "in" in row:
            pre,tag,part=namekey(row)
            intern(0,row["in"],(N(pre),tag,part))
        elif "il" in row:
            i=row.pop('il')
            k,x=row.popitem()
            assert not row and k in ('max','imax','succ','param')
            intern(1,i,(k, N(x) if k=='param' else U(x) if k=='succ' else tuple(map(U,x))))
        elif "ie" in row:
            i=row.pop('ie')
            intern(2,i,expr(row))
        else:
            for kind,v in declarations(row):
                v=decl(v)
                n=names[v["name"]]
                assert n not in common and n not in data
                data[n]=(kind,v)
    return data
with a.open("rb") as left,b.open("rb") as right:
    p,q=prefix(left,right)
    old=body(chain([p],left))
    new=body(chain([q],right))
gone=set(old)-set(new)
added=set(new)-set(old)
changed={n for n in set(new)&set(old) if old[n]!=new[n]}
print('Original and incremental declaration counts',len(common)+len(old),len(common)+len(new))
print('Only before',len(gone),sorted(gone)[:5])
print('Only after',len(added),'outside the private helpers',
      sorted(n for n in added if '.BES.Tile.Increment.' not in n)[:20])
print('Changed',len(changed),sorted(changed)[:8])
# The alternate stream shares one more arrow type with an earlier term.
# De Bruijn indices supply binding in Lean. A binder's name is a drawing aid.
if 'Independent.required' in changed:
    d='Independent.required'
    (leftkind,l),(rightkind,r)=old[d],new[d]
    assert leftkind==rightkind=='def'
    assert {i:x for i,x in l.items() if i!='type'}=={i:x for i,x in r.items() if i!='type'}
    inverse={v:k for k,v in pools[2].items()}
    X,Y=inverse[l['type']],inverse[r['type']]
    assert X[:-1]==Y[:-1] and X[0]=='forallE' and len(X)==len(Y)==5
    F,G=inverse[X[-1]],inverse[Y[-1]]
    assert F[:2]==G[:2] and F[0]=='forallE' and len(F)==len(G)==5
    assert F[3:]==G[3:] and F[2]!=G[2] and F[3]==F[4]
    print('Independent.required: only inner forall binder name:',names[F[2]],'vs',names[G[2]])
    print('Domains, bodies, binder information and definition value coincide.')
    changed.remove(d)
assert changed=={'BES.Tile.cert6'}
assert gone=={'_private.TileCert.0.BES.Tile.cert6._proof_1_1'}
assert all(new[n][0]!='axiom' for n in added)
assert {n for n in added if new[n][0]=='opaque'} <= {'Lean.opaqueId'}
generated={'BES.Tile.Table.check.eq_1','BES.Tile.Table.check.eq_2'}
assert all('.BES.Tile.Increment.' in n or n in generated for n in added if n.startswith(('BES.','_private.TileCert.')))
k,v=old['BES.Tile.cert6']
j,w=new['BES.Tile.cert6']
assert k==j=='thm' and v['value']!=w['value']
assert {i:x for i,x in v.items() if i!='value'}=={i:x for i,x in w.items() if i!='value'}
print('Other common declarations agree up to the reported binder spelling:',len(common)+len(old)-len(gone)-len(changed))
t=a.with_name('theorems.txt')
if t.exists():
    roots=t.read_text().splitlines()
    assert len(roots)==len(set(roots)) and len(roots) in (1687,1723) and 'BES.Tile.cert6' in roots
    assert set(roots)<=common|(set(old)&set(new))
    assert (b.parent/'logs/independent/theorems.txt').read_bytes()==t.read_bytes()
    if len(roots)==1723:
        assert roots[1687:]==(Path(__file__).resolve().parents[1]/'extras/extra.txt').read_text().splitlines()
    print(f'Same {len(roots)} proof root types. {len(roots)-1} root proof terms also agree.')
print('TERM COMPARISON PASS. This comparison does not check typing.')
