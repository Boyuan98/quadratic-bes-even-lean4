#!/usr/bin/env python3
"""Render the 36 checked declarations using only source text and review logs."""
import html, re, hashlib
from pathlib import Path
assert __debug__
D=Path(__file__).resolve().parent
esc=html.escape
names=(D/'extra.txt').read_text().splitlines()
labels=[
  "四边取等例有 11 个短见证点对，另有 4 个点对",
  "六边取等例有 16 个短见证点对，另有 12 个点对",
  "任意可容许系统中的两类块都不超过这两个例子",
  "只要顶点类型非空就有配对规则",
  "按给定的根赋值和顶点配对规则补全模型",
  "已填集合包含旧层，且只包含通过检验的菱形",
  "本层已读部分不改变下一个候选的资格",
  "当场计算的附着点对与模型一致",
  "再读一个理想后，三个集合和已赋值顶点仍然吻合",
  "检查表中任意一段开头的候选",
  "一层结束时的已填、请求、未填集合与模型相同",
  "每层都有无重复的枚举",
  "包括停下来的那一层，逐层证明状态对应",
  "每个理想何时产生请求，何时计为未填",
  "实际计算的请求点对与模型一致",
  "先定根和配对方式，再取适用于全部枚举的同一模型",
  "从一个已有模型反向恢复顶点配对规则",
  "指定计费模型后，给出重现它的逐次计算",
  "交错处理不同主菱形与单独处理各份相容",
  "交错处理后，各主菱形的一层仍与模型吻合",
  "每个候选恰在自己的层被检查一次",
  "新填入的两个点不会覆盖任何已赋值的顶点",
  "任一主菱形的初始赋值都存在",
  "直接比较两次计算，允许不同的枚举和域外初值",
  "即使不存在主菱形，初始选择仍可定义",
  "为所有主菱形各选恰好一个符合初始选择的模型",
  "从当层的记录读出请求，恢复原请求谓词",
  "五边请求层的继续标志确定跨份候选点对集",
  "在同一候选集上用同一选择函数，每个合格的根只取一对",
  "逐点计算的整数权重与修订证明的权重完全相同",
  "核对剩余系统的总费用和恢复块后的净增量",
  "先选分解和模型，对所有枚举得到支撑、总量与逐点上界",
  "从逐次计算得到引理 9.4 所需的剩余系统结论",
  "恢复到每个对 12m 可容许的有限系统",
  "换算成按顶点数平方归一化的上界",
  "用逐次计算所得上界与修订稿下界推出 12m 的密度极限"
]
assert len(labels)==len(names)==36
trace=(D/'paths.log').read_text().splitlines()
assert trace[-1]=='ADDITIONAL TRACE PASS'
seen=set(trace[trace.index('Additional public declarations used in the sequential limit:')+1].split(', '))
separate=set(trace[trace.index('Additional public declarations checked separately:')+1].split(', '))
assert seen.isdisjoint(separate) and (seen|separate)==set(names)
sources={}
pos={}
for fn in ['Sharp82','Order10','Weights10']:
    s=(D/(fn+'.lean')).read_text()
    digest=hashlib.sha256(s.encode()).hexdigest()
    for log in ('build.log','build6.log'):
        assert digest+' '+fn+'.lean' in (D/log).read_text()
    sources[fn]=s
    pref=re.search(r'^namespace (\S+)',s,re.M)[1]
    for m in re.finditer(r'^theorem (\S+)',s,re.M):
        start=m.start()
        end=s.find('\n\n',m.end())
        assert end>start
        i=s[:start].count('\n')+1
        j=i+s[start:end].count('\n')
        name=pref+'.'+m[1]
        assert name not in pos
        pos[name]=(fn,i,j,s[start:end].strip())
assert list(pos)==names
types={}
raw=(D/'types.log').read_text()
for name in names:
    assert raw.startswith(name+' :') or raw.startswith('@'+name+' :')
    mark="'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    before,ok,raw=raw.partition(mark)
    assert ok
    types[name]=before.rstrip()
assert not raw.strip()
out=['''<!doctype html>
<html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>逐层处理与取等例 · EvenBES</title>
<style>
*{box-sizing:border-box}
:root{--ink:#142f43;--muted:#526b7a;--link:#075170;--act:#05655e;--paper:#f5f8f9;--rule:#d2e0e7}
body{color:var(--ink);font:16px/1.75 system-ui,"Noto Sans CJK SC",sans-serif;margin:0;background:#fff;overflow-wrap:anywhere}
header{background:var(--ink);color:white}
header a{color:#c7efef}
.wrap,main{max-width:1060px;margin:auto;padding:27px 42px}
nav, .links{display:flex;flex-wrap:wrap;gap:5px 22px;font-size:14px}
a{color:var(--link);text-underline-offset:3px}
a:focus-visible,summary:focus-visible{outline:3px solid #bd7626;outline-offset:3px}
h1{font-size:clamp(26px,3vw,36px);line-height:1.4;margin:24px 0 9px}
h2{font-size:22px;border-bottom:2px solid #8ba4b0;padding:12px 0;margin:26px 0 2px}
h3{margin:12px 0 6px;font-size:16px}
header p{max-width:48em;color:#e2ebed;margin:6px 0 14px}
.note{font-size:14px;color:var(--muted);margin:6px 0 14px}
.tag{font-style:normal;color:var(--act);font-size:13px}
.ind{color:var(--muted)}
pre,code{font-family:"DejaVu Sans Mono",ui-monospace,monospace}
pre{color:#143a50;font-size:14px;background:var(--paper);line-height:1.56;white-space:pre-wrap;overflow-wrap:anywhere;padding:14px 18px;border-left:3px solid #c5d7dc;margin:6px 0 16px}
code{font-size:.91em}
details{border-bottom:1px solid var(--rule)}
summary{cursor:pointer;padding:14px 0 13px;font-weight:550;list-style-position:outside;margin-left:20px}
summary:hover{color:var(--act)}
summary::marker{color:#356778}
summary span{display:grid;gap:4px 16px;grid-template-columns:minmax(0,33%) minmax(0,1fr) 75px;align-items:baseline}
summary code{font-size:14px;color:var(--link)}
summary em{justify-self:end}
details[open]>summary,details:has(:target)>summary{color:var(--act)}
details:has(:target){background:#f5fbfa}
section{padding:4px 16px 13px;scroll-margin-top:95px}
.src pre{white-space:pre;overflow:auto;border-left-color:#648e9b}
.other{border-left:4px solid #9d612e;padding:0 18px;margin:22px 0 8px}
.track{display:flex;gap:5px 10px;flex-wrap:wrap;align-items:baseline}
.tnum{color:#e2d5ba;font-weight:500}
footer{margin:36px 0;border-top:1px solid var(--rule);padding-top:14px;color:var(--muted)}
@media(max-width:800px){.wrap,main{padding:19px}summary span{grid-template-columns:1fr 75px;gap:3px}summary b{grid-column:1/3;grid-row:2;font-weight:500}section{padding:3px 0}pre{font-size:13px;padding:11px}.src pre{white-space:pre-wrap}h2{font-size:19px}}
@media print{header,pre{color:#000;background:white}nav,.links{display:none}details:not([open]){display:none}pre{white-space:pre-wrap;font-size:10pt}}
</style></head><body>
<header><div class="wrap"><nav><a href="../START.html">阅读首页</a><a href="../Weights.zh.html">权重导读</a><a href="../claims.html">定理对照</a><a href="../EvenBES-Revised.pdf#page=27">英文稿第 10 节</a><a href="../logs/index.html">主工程声明</a></nav>
<h1>逐层处理与取等例</h1><p>把请求按任意次序逐个读入，能否恢复集合计数中的权重？这里列出 36 个附加结果。选择一行可看实际类型、对应证明和文件位置。</p>
<div class="links"><a href="#BES.Sharp82.sharp">四边块与六边块</a><a href="#BES.Order10.compareRuns">比较两种次序</a><a href="#BES.Order10.paidEq">逐点权重</a><a href="#BES.Order10.sequentialLimit">极限</a><a href="#source">完整源文件</a></div></div></header>
<main><div class="links"><a href="types.log">全部类型和公理</a><a href="paths.log">从证明项追溯依赖</a><a href="comparison.log">1,723 项比较</a><a href="checks.log">原六边证明的检查记录</a><a href="checks6.log">分步证明的检查记录</a></div>
<p class="other">“已使用”表示该声明在逐层处理所得极限定理的依赖闭包内，包含结论本身。“单查”表示该结果另有证明。两个主定理和独立补篇均不依赖以下新增声明。</p>
<h3>逐层计算的上界怎样进入极限</h3>''']
def link(s):
    if s in names:return '<a href="#'+s+'"><code>'+esc(s.rsplit('.',1)[-1])+'</code></a>'
    if any(('\t'+s+'\t') in '\t'+q+'\t' for q in idx):
        return '<a href="../logs/index.html#'+s+'"><code>'+esc(s.rsplit('.',1)[-1])+'</code></a>'
    return '<code>'+esc(s)+'</code>'
idx=(D.parent/'logs/index.tsv').read_text().splitlines()
for end in ('BES.Order10.visit','BES.Revision.Sparse.gainVia83','BES.Revision.revisedLower'):
    t=next(t for t in trace if t.endswith(' -> '+end))
    out.append('<p class="track">'+' <span aria-hidden="true">→</span> '.join(map(link,t.split(' -> ')))+'</p>')
out.append('<p class="note">箭头从结论指向它直接引用的声明。完整记录还列出跨份候选、赋值、计费及其余传递路径。三个文件的公开定理都只用 propext、Classical.choice 和 Quot.sound。</p>')
for i,n in enumerate(names):
    if i in (0,3,24):out.append('<h2>'+{0:'一　引理 8.2 的两个取等例',3:'二　第 10 节的次序与赋值',24:'三　第 10、11 节的费用与极限'}[i]+'</h2>')
    f,a,b,s=pos[n]
    k=n.split('.',2)[-1]
    mark='<em class="tag">已使用</em>' if n in seen else '<em class="tag ind">单查</em>'
    out.append(f'''<details><summary><span><code>{esc(k)}</code><b>{esc(labels[i])}</b>{mark}</span></summary>
<section id="{n}"><div class="links"><a href="#{n}">本项链接</a><a href="{f}.lean">{f}.lean 第 {a}–{b} 行</a><a href="#src-{f}">文件全文</a></div>
<h3>Lean 实际类型</h3><pre class="type">{esc(types[n])}</pre><p class="note">#print axioms　propext · Classical.choice · Quot.sound</p>
<h3>证明</h3><pre class="proof">{esc(s)}</pre></section></details>''')
out.append('<h2 id="source">完整源文件</h2><p>这里也可以查看定义、参数、局部引理和使用的选项。</p>')
for f in [*sources,'ReviewChecks']:
    data=(D/(f+'.lean')).read_text()
    out.append(f'<details class="src"><summary>{f}.lean</summary><section id="src-{f}"><a href="{f}.lean">读取原文件</a><pre>{esc(data)}</pre></section></details>')
out.append('''<footer><a href="../START.html">返回阅读首页</a>　·　<a href="../Weights.zh.html#part-7">逐层证明导读</a></footer></main>
<script>
function jump(){let el=document.getElementById(location.hash.slice(1));if(!el)return;let z=el.closest("details");if(z){z.open=true;z.scrollIntoView({block:"start"});}}
window.addEventListener("hashchange",jump);jump();
</script>
</body></html>''')
(D/'index.html').write_text('\n'.join(out)+'\n',encoding='utf8')
print(len(names),'results,',len(seen),'in the sequential limit,',len(separate),'checked separately.')
