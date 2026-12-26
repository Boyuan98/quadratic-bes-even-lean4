#!/usr/bin/env python3
"""Generate the DOT graphs plus an offline searchable source index.
The proof diagram uses actual environment references, not import order."""
import csv, html, json, re, shutil, subprocess, sys
from pathlib import Path
from collections import defaultdict,deque

out=Path(sys.argv[1])
def readtab(n):
    with (out/n).open(encoding='utf8') as f:return list(csv.reader(f,delimiter='\t'))[1:]
def stringify(n):return json.dumps(n,ensure_ascii=False)
def run(name,lines):
    dot=out/(name+'.dot')
    dot.write_text('\n'.join([*lines,'}'])+'\n')
    if shutil.which('dot'):
        subprocess.run(['dot','-Tsvg',dot,'-o',out/(name+'.svg')],check=True)

items=readtab('index.tsv')
where={n:(m,int(i)) for n,k,m,i in items}
names={n for n,k,m,i in items}
main={r[0] for r in readtab('main.tsv')}
refs=defaultdict(set)
for user,dep in readtab('references.tsv'):refs[user].add(dep)
def reach(n):
    q=deque([n]);seen={n}
    while q:
        x=q.popleft()
        for y in refs[x]:
            if y not in seen:seen.add(y);q.append(y)
    return seen-{n}

families=[
  ('#bfe6dc','theorem11Standalone theorem11Paper squeeze11 greatest'),
  ('#fbe6b5','Rec.satisfies Rec.unique Tree.exactRec Tree.countF'),
  ('#cddff7','lower11 Construct.lowerFrom Construct.construct Construct.lemma32 Construct.profitableCopies Construct.pickSaving Construct.liftHalf Construct.packAll Construct.packAdmissible Construct.packCovered'),
  ('#dcd4ff','Greedy.Mold.pack Greedy.Mold.regular Greedy.matching Greedy.uniform Greedy.reachLarge Greedy.Board.Indep.merge Greedy.cleanUp'),
  ('#f7d4c6','upper11 Construct.envelope Construct.maxAdmissible Construct.pruneBound Construct.pruneStep theorem51 Six.theorem62 Eight.theorem81 Nine.theorem91 Ten.lemma111 Ten.Model.mass Block.lemma82 Incidence.extractK')]
select={'BES.'+name:col for col,group in families for name in group.split()}
if not set(select)<=main:raise ValueError('proof DAG missing '+str(set(select)-main))
anc={s:reach(s)&select.keys() for s in select}
header=['digraph proof {','graph [rankdir=LR,bgcolor="white",nodesep=0.20,ranksep=0.44,pad=0.18];',
  'node [shape=box,style="rounded,filled",fontname="DejaVu Sans",fontsize=10,margin="0.09,0.065",fontcolor="#142a43",color="#9aaabe",penwidth=0.7];',
  'edge [color="#536b86",arrowsize=0.53,penwidth=0.85];']
focus=header.copy()
for s,col in select.items():
    mod,i=where[s]
    lab=s.removeprefix('BES.')
    bold=',penwidth=2.1,color="#007665"' if s=='BES.theorem11Standalone' else ''
    focus.append(f'"{s}" [label="{lab}",fillcolor="{col}",tooltip="{mod}.lean:{i}",URL="index.html#{s}"{bold}];')
for s in select:
    redundant=set()
    for d in anc[s]:redundant.update(anc[d])
    for d in sorted(anc[s]-redundant):
        focus.append(f'"{d}" -> "{s}";')
run('proof',focus)

# A second transitive reduction, using the revised counting argument and both revised bounds.
families2=[
  ('#bfe6dc','Revision.alternateStandalone Revision.revisedLimit greatest'),
  ('#ffefcb','Revision.countsUnique Revision.actualCounts Revision.divisionFreeA Revision.divisionFreeF Revision.markedMaxima Revision.markedBijection'),
  ('#cddff7','Revision.revisedLower Construct.construct Revision.Sampling.packing Construct.packCovered Greedy.matching Revision.Sampling.lift32 Revision.Sampling.liftWith Revision.Sampling.sharpCopies Revision.Sampling.supportCount Revision.Sampling.bankSize Revision.Sampling.selectParameters Revision.Sampling.componentFormula'),
  ('#f7d4c6','Revision.revisedUpper Revision.admBound Construct.pruneBound theorem51'),
  ('#fedacc','Revision.RowOne.theorem81 Revision.RowOne.integer71 Revision.RowOne.gainOf Revision.RowOne.packingSlack Revision.RowOne.restoredWithSlack'),
  ('#eddbb3','Revision.Sparse.lemma111 Revision.Sparse.perPrimary Revision.Sparse.exactTotal Revision.Sparse.gainVia83 Revision.Sparse.satisfies83 Revision.Sparse.clearBlock'),
  ('#cceadd','Revision.Return.fourBudgetI Revision.Return.fourBudgetII Revision.Return.sixBudget Revision.Return.sixBudgetI Revision.Return.casesI Revision.Return.casesII Revision.Return.lemma83II Revision.Return.restrictions Revision.Return.noPairedTransfer'),
  ('#dae8ff','Revision.Blocks.fourBlock Revision.Blocks.sixBlock Revision.Blocks.threeContacts Revision.Paths.noOverlap Revision.Paths.simpleFive'),
  ('#f3d0e2','Revision.Subsums.eleven Revision.Subsums.finite94 External.claim92'),
  ('#e1dbf9','Revision.Restore.lemma63 Revision.Restore.theorem91Via63 Revision.SixCase.via63 Revision.SixCase.allCases Revision.SixCase.layerTable Revision.Restore.massBound Revision.Restore.overlap63 Six.precise61 Revision.Eighteen.restore18 Revision.Eighteen.elevenHits Revision.Eighteen.matching')]
alternative={r[0] for r in readtab('alternative.tsv')}
select2={'BES.'+x:col for col,g in families2 for x in g.split()}
if not set(select2)<=alternative:raise ValueError('missing revision dependencies '+str(set(select2)-alternative))
anc2={s:reach(s)&select2.keys() for s in select2}
focus2=header.copy()
for s,col in select2.items():
    mod,i=where[s]
    label=s.removeprefix('BES.').removeprefix('Revision.')
    bold=',penwidth=2.1,color="#007665"' if s=='BES.Revision.alternateStandalone' else ''
    focus2.append(f'"{s}" [label="{label}",fillcolor="{col}",tooltip="{mod}.lean:{i}",URL="index.html#{s}"{bold}];')
for s in select2:
    indirect=set()
    for d in anc2[s]:indirect.update(anc2[d])
    for d in sorted(anc2[s]-indirect):focus2.append(f'"{d}" -> "{s}";')
run('alternative',focus2)

# The separate finite-template statement.
families3=[
 ('#bfe6dc','Templates.allFacts Templates.allDensities Templates.supremum Templates.allParameters Templates.criterion'),
 ('#cddff7','Templates.oddValue Templates.strictOdd Templates.oddStrict Templates.diamondSeed Revision.Sampling.liftWith theorem21 theorem22'),
 ('#f8e9ba','Templates.sizeCriterion Templates.sizeTwo Templates.sizeThree Templates.sizeFour Templates.sizeSix Templates.scale Templates.combine Construct.exactPayment Construct.construct branches11'),
 ('#f7d4c6','Templates.onlyTwelve Templates.strict51 Templates.closedShadow Templates.shadowStep Templates.noRepeatedPair Templates.strictForest'),
 ('#dae8ff','Templates.strictCore Templates.allLinks Templates.atMostOne Templates.chargeStrict Templates.strict18 Templates.strict62 Templates.strictRestore Templates.restoredHalf Templates.strictGain Revision.Restore.overlapBound'),
 ('#f3d0e2','Templates.rounding Templates.gap Templates.unboundedSize')]
templates={r[0] for r in readtab('templates.tsv')}
select3={'BES.'+x:col for col,g in families3 for x in g.split()}
if not set(select3)<=templates:raise ValueError('missing supplement dependencies '+str(set(select3)-templates))
anc3={s:reach(s)&select3.keys() for s in select3}
focus3=header.copy()
for s,col in select3.items():
    mod,i=where[s]
    label=s.removeprefix('BES.').removeprefix('Templates.')
    bold=',penwidth=2.1,color="#007665"' if s=='BES.Templates.allFacts' else ''
    focus3.append(f'"{s}" [label="{label}",fillcolor="{col}",tooltip="{mod}.lean:{i}",URL="index.html#{s}"{bold}];')
for s in select3:
    indirect=set()
    for d in anc3[s]:indirect.update(anc3[d])
    for d in sorted(anc3[s]-indirect):focus3.append(f'"{d}" -> "{s}";')
run('templates',focus3)

mods=(out/'modules.txt').read_text().splitlines()
text={m:Path(m+'.lean').read_text() for m in mods}
on={m for c,m,_,_ in readtab('main.tsv')}
imports=header.copy()
for m in mods:
    col='#cddff7' if m in on else '#f4f5f8'
    if m=='Paper':col='#bfe6dc'
    if m.startswith('Greedy'):col='#dcd4ff'
    imports.append(f'"{m}" [fillcolor="{col}",URL="../{m}.lean"];')
    for d in sorted(re.findall(r'^(?:public )?import (\w+)$',text[m],re.M)):
        if d in text:imports.append(f'"{d}" -> "{m}";')
run('imports',imports)

# From declared names through compiler auxiliaries to the next source declaration.
def adjacent(n):
    seen={n};res=set();q=[n]
    while q:
        p=q.pop()
        for d in refs[p]:
            if d in seen:continue
            seen.add(d)
            if d in names:res.add(d)
            else:q.append(d)
    return sorted(res)
limits={c:int(v) for c,m,u,v in readtab('locations.tsv')}
data={}
for c,k,m,i in items:
    start=int(i)-1; lines=text[m].splitlines()
    stop=limits[c]
    data[c]=dict(kind=k,module=m,line=i,last=stop,main=(c in main),alternative=(c in alternative),templates=(c in templates),deps=adjacent(c),
                 source='\n'.join(lines[start:stop]).rstrip())
rev=defaultdict(list)
for c,v in data.items():
    for d in v['deps']:rev[d].append(c)
for c,v in data.items():v['rev']=sorted(rev[c])

page="""<!doctype html><html lang="zh-Hans"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>EvenBES · Lean 4 证明索引</title>
<style>
*{box-sizing:border-box}body{overflow-wrap:anywhere;margin:0;background:#fafbfc;color:#132c40;font:15px/1.6 system-ui,"Microsoft YaHei",sans-serif}
header{padding:16px 22px;background:#132c40;color:white;display:flex;gap:20px;flex-wrap:wrap;align-items:center}
header strong{font-size:19px}header a{color:#beede2} a{color:#145e86;text-underline-offset:3px}
main{display:grid;grid-template-columns: minmax(260px,27%) 1fr;max-width:1800px;margin:auto}
aside{padding:17px;border-right:1px solid #dae3e9;height:calc(100vh - 69px);display:flex;flex-direction:column;background:white}
aside input[type=search]{display:block;width:100%;font:inherit;padding:8px;border:1px solid #aac0ce;border-radius:5px}
aside label{margin:9px 0;display:flex;gap:9px;align-items:center}select{font:inherit;max-width:100%;padding:4px 6px;border:1px solid #aac0ce;border-radius:5px;background:white;color:#132c40}a:focus-visible{outline:2px solid #c86826;outline-offset:2px}small,footer{color:#44637a}#matches{overflow:auto;margin-top:9px}
#matches a{display:block;padding:7px;border-bottom:1px solid #edf0f2;overflow-wrap:anywhere;text-decoration:none}
#matches a.active,#matches a:hover{background:#dbf0ec;color:#116456}
article{padding:24px 30px;min-width:0;height:calc(100vh - 69px);overflow:auto}
h1{font-size:23px;line-height:1.4;margin:7px 0;overflow-wrap:anywhere}h2{font-size:16px;margin-top:22px}
pre{font:14px/1.65 "DejaVu Sans Mono",Consolas,monospace;background:#142d40;color:#f1f5f8;border-radius:7px;padding:18px;overflow:auto;tab-size:2}
.links{display:flex;gap:7px;flex-wrap:wrap}.links a{padding:4px 9px;border:1px solid #d6e1e8;border-radius:5px;background:white;font-size:14px;overflow-wrap:anywhere}
footer{margin:18px 0;font-size:13px}#badge{color:#146754;font-weight:600;font-size:14px}
@media(max-width:780px){main{display:block}aside{height:242px;border-bottom:1px solid #dae3e9}article{height:auto;padding:16px}header{gap:9px}pre{font-size:13px;padding:12px}article pre{white-space:pre;overflow-x:auto;max-width:100%}.links a{max-width:100%}}
</style></head><body><header><strong>EvenBES · Lean 4 证明索引</strong>
<a href="#BES.theorem11Standalone">原证明</a><a href="#BES.Revision.alternateStandalone">修订证明</a><a href="#BES.Templates.allFacts">补篇定理</a><a href="#BES.Revision.revisedUpper">修订上界</a><a href="#BES.upper11">原上界</a><a href="#BES.Revision.revisedLower">修订下界</a><a href="#BES.lower11">原下界</a>
<a href="#BES.Revision.Sampling.arbitrarySeed">引理 3.2</a><a href="#BES.Revision.Sampling.packing">打包</a>
<a href="proof.svg">原证明图</a><a href="alternative.svg">新证明图</a><a href="templates.svg">补篇证明图</a><a href="target.log">类型与公理</a><a href="closure.tsv">统计</a></header>
<main><aside><input id="q" type="search" placeholder="搜索声明名或模块名" aria-label="搜索">
<label>范围<select id="filter"><option value="all">全部声明</option><option value="new">新主证明</option><option value="old">原主证明</option><option value="both">两条证明共用</option><option value="templates">补篇证明</option><option value="extra">主证明之外</option></select></label>
<small id="count"></small><div id="matches"></div></aside>
<article id="article"><div id="badge"></div><h1 id="title"></h1><div id="info"></div>
<pre id="src"></pre><h2>引用的具名声明</h2><div class="links" id="deps"></div>
<h2>引用它的具名声明</h2><div class="links" id="rev"></div>
<footer>片段按 Lean 记录的源码区间提取，省略文件级变量、命名空间与部分局部选项。链接会跨过编译器生成的辅助项。位置和依赖的完整记录见 index.tsv 与 references.tsv。全套源文件见 Lean 包。</footer></article></main>
<script id="dataset" type="application/json">PAYLOAD</script>
<script>
'use strict';
const get=id=>document.getElementById(id), data=JSON.parse(get('dataset').textContent);
const root='BES.Revision.alternateStandalone', names=Object.keys(data);
function current(){let k=decodeURIComponent(location.hash.slice(1));return Object.hasOwn(data,k)?k:root;}
function addLinks(id,xs){const div=get(id),active=current();div.replaceChildren();
 for(const x of xs){let a=document.createElement('a');a.href='#'+encodeURIComponent(x);a.textContent=x;
 if(x===active)a.className='active';div.appendChild(a);}
 if(!xs.length)div.textContent='无匹配项';}
function search(){let q=get('q').value.trim().toLowerCase();
 const mode=get('filter').value;
 let xs=names.filter(n=>{let x=data[n],b=x.main,c=x.alternative;
  return {all:true,templates:x.templates,old:b,new:c,both:b&&c,extra:!b&&!c}[mode]&&(n+' '+x.module).toLowerCase().includes(q);});
 get('count').textContent=xs.length+' / '+names.length+' 条具名声明';addLinks('matches',xs);}
function show(){let key=current(),s=data[key];get('title').textContent=key;
 get('badge').textContent=(s.main&&s.alternative)?'两条主证明共用':s.main?'原主证明':s.alternative?'新主证明':s.templates?'补篇证明':'其余声明';
 get('info').textContent=s.kind+' · '+s.module+'.lean · 第 '+s.line+'–'+s.last+' 行';
 get('src').textContent=s.source;addLinks('deps',s.deps);addLinks('rev',s.rev);
 get('article').scrollTop=0;search();}
get('q').addEventListener('input',search);get('filter').addEventListener('change',search);
window.addEventListener('hashchange',show);show();
</script></body></html>"""
payload=json.dumps(data,ensure_ascii=False,separators=(',',':')).replace('<','\\u003c')
(out/'index.html').write_text(page.replace('PAYLOAD',payload),encoding='utf-8')
print('Offline index: '+str(len(items))+' names, '+str(len(select))+' and '+str(len(select2))+' and '+str(len(select3))+' nodes in the three proof diagrams.')
