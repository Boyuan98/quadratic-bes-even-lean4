#!/usr/bin/env python3
"""Enrich a finished run with independent #check and #print axioms reports.
Only run/display and run/index.html are changed. No result enters the proof."""
import csv, hashlib, html, json, os, re, subprocess, sys
from pathlib import Path
from collections import Counter

base=Path(__file__).resolve().parent
project=Path(sys.argv[1] if len(sys.argv)>1 else '.').resolve()
os.chdir(project)
out=Path('run')
def rows(name):
    with (out/name).open(encoding='utf8') as r:return list(csv.reader(r,delimiter='\t'))[1:]
defs=rows('index.tsv')
allowed={'Classical.choice','propext','Quot.sound'}
axioms={c:set(filter(None,ax.split(','))) for c,m,k,u,ax in rows('declarations.tsv')}
trees={tab:{c:p for c,m,k,p in rows(tab+'.tsv')} for tab in ('main','alternative','templates')}
links=set(tuple(r) for r in rows('references.tsv'))
dis=out/'display'
dis.mkdir(exist_ok=True)
# A direct check of the imported axiom lists along all project edges.
# Closing the finite graph handles cycles between inductives and constructors.
from collections import defaultdict
back=defaultdict(list)
for a,b in links:back[b].append(a)
complete={c:set(v) for c,v in axioms.items()}
for ax in sorted(allowed):
    stack=[c for c,v in axioms.items() if ax in v]
    while stack:
        for c in back[stack.pop()]:
            if ax not in complete[c]:
                complete[c].add(ax)
                stack.append(c)
diffs={c for c in complete if complete[c]!=axioms[c]}
if any(c in diffs and k in ('lemma','theorem') for c,k,*_ in defs):
    raise ValueError("named theorem has inconsistent imported and project-closed axiom lists")
clfile=dis/'closure.tsv'
with clfile.open('w',encoding='utf8',newline='') as store:
    wr=csv.writer(store,delimiter='\t',lineterminator='\n')
    wr.writerow(['declaration','kind','module','Lean_import','project_closure','added_by_closure'])
    for c,m,k,u,ax in rows('declarations.tsv'):
        if c in diffs:
            wr.writerow([c,k,m,ax,','.join(sorted(complete[c])),','.join(sorted(complete[c]-axioms[c]))])
src=dis/'ShowAll.lean'
raw=dis/'all-types.log'
header="""import TemplateAll
open Filter Topology Finset
open scoped Classical
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option format.width 114

"""
src.write_text(header+''.join(f'#check @{n}\n#print axioms {n}\n' for n,*_ in defs),encoding='utf-8')
env=os.environ.copy()
for n in ('LEAN_PATH','LEAN_SRC_PATH'):env.pop(n,None)
env.setdefault('LEAN_NUM_THREADS','1')
with raw.open('wb') as f:
    subprocess.run(['lake','--no-cache','env','lean','-DwarningAsError=true',str(src)],env=env,check=True,stdout=f,stderr=subprocess.STDOUT)
content=raw.read_text(encoding='utf8')
if re.search(r'warning:|error:|sorryAx',content):raise ValueError('unexpected Lean diagnostic')
matches=list(re.finditer(r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",content,re.M))
if len(defs)!=len(matches):raise ValueError('incomplete output')
subprocess.run([sys.executable,str(base/'graph.py'),str(out)],check=True)
page=(out/'index.html').read_text(encoding='utf8')
marker=re.search(r'<script id="dataset" type="application/json">(.*?)</script>',page,re.S)
data=json.loads(marker[1])
last=0
for (c,k,m,i),obj in zip(defs,matches):
    ty=content[last:obj.start()].strip()
    ax=list(filter(None,(obj[2] or '').split(', ')))
    last=obj.end()
    if obj[1]!=c or not ty.lstrip('@').startswith(c+' ') or not set(ax)==axioms[c]<=allowed:
        raise ValueError((c,ty[:100],ax))
    detail={}
    for name,prev in trees.items():
        chain=[];v=c
        visited=set()
        while v and v in prev:
            if v in visited:raise ValueError('cycle in recorded path')
            visited.add(v)
            if v in data:chain.append(v)
            if prev[v] and (prev[v],v) not in links:raise ValueError('missing dependency edge')
            v=prev[v]
        if bool(chain)!=data[c][name]:raise ValueError('incorrect image of the closure')
        if chain and chain[-1]!={'main':'BES.theorem11Standalone','alternative':'BES.Revision.alternateStandalone','templates':'BES.Templates.allFacts'}[name]:
            raise ValueError('missing root')
        detail[name]=chain[::-1]
    data[c].update(actual=ty,ax=ax,paths=detail)
    if c in diffs:data[c]['moreAx']=sorted(complete[c] - axioms[c])
if content[last:].strip():raise ValueError('unparsed Lean output')

payload=json.dumps(data,ensure_ascii=False,separators=(',',':')).replace('<','\\u003c')
page=page[:marker.start(1)]+payload+page[marker.end(1):]
def subst(key,val):
    global page
    if key not in page:raise ValueError('HTML template changed: '+key[:30])
    page=page.replace(key,val,1)
subst('</style>',"""header{gap:12px 16px;padding:13px 18px}header a{font-size:14px}
.mode{margin-top:16px;display:flex;flex-wrap:wrap;gap:6px;align-items:center}
.mode button{padding:6px 15px;cursor:pointer;font:inherit;font-size:14px;color:#164760;border:1px solid #bdced7;border-radius:5px;background:#fff}
.mode button[aria-pressed=true]{color:white;background:#115e56;border-color:#115e56}
.mode a{margin-left:auto;font-size:14px}
#src{white-space:pre-wrap;overflow-wrap:anywhere;word-break:normal;margin-top:10px}
#info{font-size:14px;color:#476176}#ax{font:13px/1.6 "DejaVu Sans Mono",monospace;color:#214359}
details{margin-top:12px;background:#f2f7f9;border:1px solid #dbe6ea;border-radius:5px;padding:10px 13px}
details summary{cursor:pointer;color:#1b5769;font-weight:600}
details ol{padding-left:24px;margin:5px 0 0}details li{overflow-wrap:anywhere}
details p{margin:6px 0;color:#496477;font-size:13px}
@media(max-width:780px){header strong{flex-basis:100%}header{padding:12px 14px;gap:8px 13px}aside{height:230px}#src{font-size:12px;padding:12px}h1{font-size:20px}.mode a{margin-left:0}}
</style>""")
subst('href="target.log">类型与公理','href="display/all-types.log">全部类型')
subst('<pre id="src"></pre>',"""<div id="ax"></div><div class="mode">
<button id="actual" aria-pressed="true">Lean 实际类型</button>
<button id="proof" aria-pressed="false">源码</button>
<a id="overview" href="../claims.html" hidden>论文对照</a></div>
<pre id="src"></pre>
<details id="alternative"><summary>修订证明到此处的依赖路径</summary><p>以下是一条最短路径中的具名声明。含辅助项的路径见 alternative.tsv。</p><ol id="alternativeSteps"></ol></details>
<details id="main"><summary>原证明到此处的依赖路径</summary><p>以下是一条最短路径中的具名声明。含辅助项的路径见 main.tsv。</p><ol id="mainSteps"></ol></details>
<details id="templates"><summary>补篇定理到此处的依赖路径</summary><p>含辅助项的路径见 templates.tsv。</p><ol id="templatesSteps"></ol></details>""")
subst("function current(){","""let mode='actual';
if(location.pathname.endsWith('/logs/index.html'))get('overview').hidden=false;
function render(){
 const s=data[current()];
 get('src').textContent=mode==='actual'?s.actual:s.source;
 get('actual').setAttribute('aria-pressed',String(mode==='actual'));
 get('proof').setAttribute('aria-pressed',String(mode==='proof'));
}
for(const id of ['actual','proof'])get(id).onclick=()=>{mode=id;render();};
function current(){""")
subst("get('src').textContent=s.source;", """get('ax').textContent='Lean 公理输出　'+(s.ax.length?s.ax.join(' · '):'空表');
 if(s.moreAx){
   const p=document.createElement('div'),a=document.createElement('a');
   p.textContent='沿项目内引用继续追踪还可达 '+s.moreAx.join(' · ')+'。';
   a.href='display/closure.tsv';a.textContent='差异表';p.appendChild(a);get('ax').appendChild(p);
 }
 for(const tag of ['main','alternative','templates']){
   get(tag).hidden=!s.paths[tag].length;const ol=get(tag+'Steps');ol.replaceChildren();
   for(const name of s.paths[tag]){
     const li=document.createElement('li'),ref=document.createElement('a');
     ref.textContent=name;ref.href='#'+encodeURIComponent(name);li.appendChild(ref);ol.appendChild(li);
   }
 }
 render();""")
subst("if(!xs.length)div.textContent='无匹配项';","if(!xs.length)div.textContent=id==='matches'?'无匹配项':'无';")
subst("片段按 Lean 记录的源码区间提取","类型及公理来自独立运行的 #check 和 #print axioms。源码按 Lean 记录的区间提取")
(out/'index.html').write_text(page,encoding='utf-8')
proofs=sum(k in ('theorem','lemma') for c,k,*_ in defs)
summary=f"""Review PASS. {len(matches)} separate #check and {len(matches)} separate #print axioms results.
{proofs} named project theorems and lemmas, all axioms matched against declarations.tsv.
Three proof closures checked against actual dependency paths.
Closing imported axiom lists along all project references adds standard axioms at {len(diffs)} declarations, zero named source theorems.
SHA-256 of closure.tsv: {hashlib.sha256(clfile.read_bytes()).hexdigest()}
SHA-256 of all-types.log: {hashlib.sha256(raw.read_bytes()).hexdigest()}"""
print(summary)
(dis/'review.log').write_text(summary+'\n',encoding='utf-8')
