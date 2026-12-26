#!/usr/bin/env python3
"""Optional regeneration of offline reading pages. Requires Pandoc 3."""
import re, html, subprocess
from pathlib import Path
from urllib.parse import unquote

top = Path(__file__).resolve().parent
full = (top/'Matching.zh.md').is_file()
kind = "完整证明与修订稿" if full else "论文与修订说明"
sources = ["README.md", "Weights.zh.md", "SmallCases.md", "THIRD_PARTY.md"] + (["Matching.zh.md"] if full else [])
pages = {src:("START.html" if src=="README.md" else src[:-3]+".html") for src in sources}
links = [
    ("START.html", "阅读首页"),
    ("EvenBES-Revised.pdf", "英文主稿"), ("EvenBES-Revision-Notes-zh.pdf", "中文说明"),
    ("EvenBES-Templates.pdf", "补篇"), ("replies.html", "十一项答复"),
    ("claims.html", "定理对照"), ("counts.html", "计数演示"), ("Weights.zh.html", "权重导读"), ("SmallCases.html", "小参数"),
] + ([("Matching.zh.html", "打包导读")] if full else []) + [("logs/index.html","Lean 声明")]
css=(top/"reading.css").read_text(encoding="utf-8")

def layout(src, doc):
    current=pages[src]
    def link(dest, label):
        if dest == current:
            return "<strong>"+label+"</strong>"
        return '<a href="'+dest+'">'+label+'</a>'
    nav="".join(link(url,name) for url,name in links)
    for md, ht in pages.items():
        doc=doc.replace('href="'+md+'"','href="'+ht+'"').replace('href="'+md+'#','href="'+ht+'#')
    found=re.search(r'<h1[^>]*>(.*?)</h1>',doc)
    title=found[1]
    doc=doc.replace(found[0],"",1).strip()
    toc=[]
    def anchor(m):
        tag, txt = m[1], m[2]
        slug="part-"+str(len(toc)+1)
        cls=' class="nested"' if tag=="3" else ""
        toc.append('<a'+cls+' href="#'+slug+'">'+re.sub(r"<[^>]*>", "", txt)+'</a>')
        return f'<h{tag} id="{slug}">{txt}</h{tag}>'
    doc=re.sub(r'<h([23])[^>]*>(.*?)</h\1>',anchor,doc)
    def mathbox(m):
        wrap="eq" if m[2]=="block" else "eqi"
        return f'<span class="{wrap}">{m[1]}</span>'
    doc=re.sub(r'(<math display="(block|inline)".*?</math>)',mathbox,doc,flags=re.S)
    assert "<merror" not in doc and "class=\"math " not in doc
    osrc="".join(toc)
    mnav=f'<aside><strong>本页目录</strong><nav>{osrc}</nav><a class="source" href="{src}">Markdown 源文件</a></aside>' if toc else '<aside><a href="START.html">回到阅读首页</a></aside>'
    foot=link("START.html","阅读首页")+link("THIRD_PARTY.html","材料与许可")+link(src,"Markdown 源文件")+'<a href="#top">返回页首</a>'
    page=f"""<!doctype html>
<html lang="zh-Hans"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="color-scheme" content="light">
<title>{title} · EvenBES</title>
<style>{css}</style></head><body>
<header id="top"><div class="inner">
<div class="head"><b>EvenBES</b><span>{kind}</span></div><h1>{title}</h1><nav aria-label="导航">{nav}</nav>
</div></header>
<div class="frame">{mnav}
<main>{doc}
<footer>{foot}</footer></main></div></body></html>
"""
    (top/current).write_text(page,encoding='utf-8')
    print(current, len(toc),"anchors,", doc.count("<math "), "formulas")

for src in sources:
    raw=subprocess.run(["pandoc","--fail-if-warnings","--mathml","--no-highlight","--wrap=none","-f","markdown+tex_math_dollars-smart","-t","html5",src],
        cwd=top,capture_output=True,encoding="utf-8")
    if raw.returncode:
        raise ValueError(raw.stderr)
    layout(src,raw.stdout)
for page in pages.values():
    content=(top/page).read_text(encoding="utf-8")
    for url in re.findall(r'href="([^"]*)"',content):
        if url.startswith("https://"):
            continue
        target,_,frag=unquote(html.unescape(url)).partition("#")
        if target:
            assert (top/target).is_file(),(page,target)
        if not target and frag:
            assert 'id="'+frag+'"' in content,(page,frag)
print("Offline reading pages PASS")
