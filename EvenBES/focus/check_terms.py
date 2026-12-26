#!/usr/bin/env python3
"""Compare declarations from two exports after renumbering nodes.
Compare all fields, including binder labels.
No proof checking is performed by this comparison."""
import json, sys, hashlib
from pathlib import Path

if not __debug__ or len(sys.argv)!=3:
    raise SystemExit("python3 focus/check_terms.py ../article-only/main.jsonl certificate/proof.jsonl")
a,b=map(Path,sys.argv[1:])
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
assert sha(a)=="e1fc31e1f7f105deaa14642b155b2165eeedf378062e7e0a33d62b0239c86704"
assert sha(b)=="9411a2de6535f618520a2cac43bbf21d64bcc8beb35f4bc4adfc60e33616bc03"
print("Selected ",sha(a))
print("Original ",sha(b))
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
        k=sys.intern(k)
        if k=='const':
            assert set(v)=={'name','us'}
            return k,N(v['name']),tuple(map(U,v['us']))
        if k=='app':
            assert set(v)=={'fn','arg'}
            return k,E(v['fn']),E(v['arg'])
        if k in ('lam','forallE'):
            assert set(v)=={'binderInfo','name','type','body'}
            return k,sys.intern(v['binderInfo']),N(v['name']),E(v['type']),E(v['body'])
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
    assert json.loads(next(left))==json.loads(next(right))
    old=body(left)
    print("Selected declarations",len(old))
    new=body(right)
    print("Original declarations",len(new))
gone=set(old)-set(new)
added=set(new)-set(old)
changed={n for n in set(new)&set(old) if old[n]!=new[n]}
print('Only selected',len(gone),sorted(gone)[:8])
print('Only original',len(added),sorted(added)[:8])
print('Changed',len(changed),sorted(changed)[:8])
for name in ('BES.theorem11Standalone','BES.Revision.alternateStandalone',
    'BES.corollary12','BES.corollary12Rate','BES.strictTwelve','BES.multiplesLimit',
    'BES.tablePi','BES.tableD','BES.error12'):
    assert old[name]==new[name] and old[name][0]=='thm'
for w in (old,new):
    assert len([n for n in w if w[n][0]=='axiom'])==3
    assert ('BES.Tile.cert6' not in w) == (w is old)
assert not changed
assert not gone and len(added)==1758
assert len(old)==47912 and len(new)==49670
for n in ['BES.Assembly.Inputs','BES.Assembly.conditional','BES.Tile.cert6','BES.Templates.allFacts']:
    assert n in added
    print('Only in larger file:',n)
for n in ['BES.Growth.lemma56','BES.Growth.lemma57','BES.Block.lemma82',
          'BES.Block.shadowCount','BES.Block.forestCount','BES.theorem51',
          'BES.Six.theorem61','BES.Six.theorem62','BES.Eight.theorem81',
          'BES.Nine.theorem91','BES.Ten.light','BES.Revision.Sparse.gainVia83',
          'BES.Construct.packAll','BES.Construct.profitable','BES.Greedy.matching',
          'BES.Revision.Sampling.packing','BES.lower11','BES.upper11',
          'BES.Revision.revisedLower','BES.Revision.revisedUpper']:
    assert old[n]==new[n] and old[n][0]=='thm'
    print('Unchanged proof:',n)
print("UNALTERED DECLARATIONS PASS")
