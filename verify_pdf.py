#!/usr/bin/env python3
"""Read-only PDF check. Optional PyMuPDF 1.26+. Compare to a second directory if supplied."""
from pathlib import Path
import hashlib, sys, re, csv
import pymupdf as fitz
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
base=Path(sys.argv[1] if len(sys.argv)>1 else '.').resolve()
compare=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else None
def check(pdf):
    doc=fitz.open(pdf)
    assert not doc.needs_pass and not doc.is_repaired
    src=pdf.stem
    if src=='EvenBES-Revised':
        assert len(doc)==31
        assert len(doc.get_toc())==28
    elif src=='EvenBES-Templates':
        assert len(doc)==3 and len(doc.get_toc())==3
    else:
        assert src=='EvenBES-Revision-Notes-zh'
        assert len(doc)==9
        assert len(doc.get_toc())==9
    names=doc.resolve_names()
    assert all(0<=v['page']<len(doc) for v in names.values())
    assert all(1<=v[2]<=len(doc) for v in doc.get_toc())
    texts=[]
    links=[]
    pixels=[]
    total=hashlib.sha256()
    for pg in doc:
        text=pg.get_text()
        assert text.strip() and '??' not in text and '\ufffd' not in text,(src,pg.number)
        texts.append(text)
        for l in pg.get_links():
            if l['kind']==fitz.LINK_NAMED:
                dest=l['nameddest']
                assert 0<=l['page']<len(doc) and names[dest]['page']==l['page']
            elif l['kind']==fitz.LINK_GOTO:
                dest=l['page']
                assert 0<=dest<len(doc)
            else:
                assert l['kind']==fitz.LINK_URI and l['uri'].startswith('https://')
                dest=l['uri']
            links.append((pg.number,l['kind'],dest,tuple(l['from'])))
        for b in pg.get_text('blocks'):
            assert b[0]>18 and b[2]<pg.rect.width-18 and b[1]>12 and b[3]<pg.rect.height-12,(src,pg.number,b[:4])
        image=pg.get_pixmap(dpi=144,alpha=False)
        digest=hashlib.sha256(image.samples).hexdigest()
        pixels.append(digest)
        total.update(bytes.fromhex(digest))
    if src in ('EvenBES-Revised','EvenBES-Templates'):
        th={k[8:]:v['page']+1 for k,v in names.items() if k.startswith("theorem.")}
        if src=='EvenBES-Templates':
            th={chr(64+int(i)):p for i,p in th.items()}
            assert set(th)==set('ABCD')
        else:assert len(th)==30
        for n,p in th.items():
            assert re.search(r'(?:Claim|Theorem|Lemma|Corollary)\s+'+re.escape(n)+r'\.',texts[p-1]),(n,p)
        rows=base/'claims.tsv'
        if rows.exists():
            with rows.open(encoding="utf8") as f:
                for r in csv.DictReader(f,delimiter="\t"):
                    if r['document']!=pdf.name:continue
                    assert th[r['number']]==int(r['page_revision'])
        if src=='EvenBES-Revised':
            assert len([k for k in names if k.startswith("cite.")])==9
            assert len([k for k in names if k.startswith("equation.")])==7
    print(src, len(texts), "pages,",len(names),"destinations,",len(links),"links,",len(doc.get_toc()),"bookmarks")
    print("  Render digest at 144 dpi",total.hexdigest())
    return dict(text=texts,links=links,toc=doc.get_toc(),destinations=names,renders=pixels)
for stem in ('EvenBES-Revised','EvenBES-Templates','EvenBES-Revision-Notes-zh'):
    fn=stem+'.pdf'
    a=check(base/fn)
    if compare:
        b=check(compare/fn)
        for key in a:
            if a[key]!=b[key]:
                if key=='renders':
                    raise ValueError((stem,'page',next(i for i,(x,y) in enumerate(zip(a[key],b[key]),1) if x!=y)))
                else:
                    raise ValueError((stem,key))
        print("  Text, links, bookmarks, destinations and every rendered page match.")
print("PDF checks PASS")
