#!/usr/bin/env python3
"""Rebuild the 38 affected modules and export the same 1687 proof roots.

    python3 increment6/build.py PROJECT NEW

PROJECT is a previously checked cache or source build's EvenBES directory.
NEW must not exist. The original project and its compiled files are only read.
No source is patched in place. Verification of the new proof file is separate.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tomllib
from graphlib import TopologicalSorter
from pathlib import Path

if not __debug__ or len(sys.argv)!=3:
    raise SystemExit(__doc__)
folder=Path(__file__).resolve().parent
pkg=folder.parent
proj=Path(sys.argv[1]).resolve(strict=True)
out=Path(sys.argv[2]).resolve()
if out.exists() or out.is_relative_to(proj) or out.is_relative_to(pkg):
    raise SystemExit("Choose a new output directory outside the package and the previous build.")
os.environ.pop("LEAN_PATH",None)
os.environ.pop("LEAN_SRC_PATH",None)
os.environ.setdefault("LEAN_NUM_THREADS","1")
def run(*a, cwd=proj, **kw):
    return subprocess.run([str(x) for x in a],check=True,cwd=cwd,**kw)
def capture(*a):
    return run(*a,capture_output=True,text=True).stdout.strip()
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def equal(a,b):assert sha(a)==sha(b),(a,b)
def notify(*a):print(*a,flush=True)

version=capture("lean","--version")
assert "version 4.36.0," in version
notify(version)
os.environ["PATH"]=str(Path(capture("lean","--print-prefix"))/"bin")+os.pathsep+os.environ["PATH"]
run("sha256sum","--quiet","-c","SHA256SUMS",cwd=pkg)
run(sys.executable,pkg/"baseline.py")
for n in ("lean-toolchain","lakefile.toml","lake-manifest.json","audit.py"):
    equal(proj/n,pkg/n)
expected=proj/"run/independent"
equal(expected/"export.json",pkg/"logs/independent/export.json")
assert sha(expected/"full.jsonl")==json.loads((expected/"export.json").read_text())["sha256"]
roots=(expected/"theorems.txt").read_text().splitlines()
assert len(roots)==len(set(roots))==1687
assert roots[:1674]==(proj/"run/theorems.txt").read_text().splitlines()
assert roots[1674:1677]==["Independent.verified","Independent.revisedVerified","Independent.templatesVerified"]
assert roots[1677:]==(pkg/"independent/inversion.txt").read_text().splitlines()

modules=tomllib.loads((pkg/"lakefile.toml").read_text())["defaultTargets"]
assert len(modules)==248
imports={}
for m in modules:
    f=m+".lean"
    equal(proj/f,pkg/f)
    uses=set(re.findall(r"^(?:public )?import (\w+)$",(pkg/f).read_text(encoding="utf8"),re.M))
    imports[m]=sorted(uses.intersection(modules))
rebuild=set()
plan=[]
for m in TopologicalSorter(imports).static_order():
    if m=="TileCert" or rebuild.intersection(imports[m]):
        rebuild.add(m)
        plan.append(m)
assert plan[0]=="TileCert" and len(plan)==38 and {"Paper","Revision","TemplateAll"}<=rebuild
orig=(pkg/"TileCert.lean").read_text(encoding="utf8")
diff=(folder/"TileCert.lean").read_text(encoding="utf8")
assert diff.startswith(orig[:orig.index("set_option maxRecDepth 16384")])
assert diff.endswith(orig[orig.index("#print axioms cert4"):])
assert "theorem cert6 : root.check 6 63 61 165 steps6 = true" in diff
assert len(re.findall(r"^private lemma event\d+ ",diff,re.M))==30
assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx|run_cmd|initialize|macro|elab|ofReduceBool|ofReduceNat)\b",diff)
notify("All 248 original module inputs checked. Recompiling",len(plan),"including TileCert.")
full=capture("lake","--no-cache","env","printenv","LEAN_PATH")
own=proj/".lake/build/lib/lean"
paths=[Path(x).resolve() for x in full.split(os.pathsep) if x]
assert own in paths and (own/"TemplateAll.olean").exists()
deps=os.pathsep.join(str(x) for x in paths if x!=own)
assert not any((p/"Paper.olean").exists() for p in paths if p!=own)
out.mkdir(parents=True)
tmp=out/"modules"
tmp.mkdir()
oldpath=os.pathsep.join([str(tmp),str(own),deps])
def compile_lean(src,path):
    name=src.stem
    shutil.copyfile(src,tmp/src.name)
    env=dict(os.environ,LEAN_PATH=path)
    notify("Checking",name)
    run("lean","-DwarningAsError=true","-o",name+".olean",src.name,cwd=tmp,env=env)
compile_lean(pkg/"independent/IndependentSpec.lean",deps)
for name in plan:
    compile_lean((folder if name=="TileCert" else pkg)/(name+".lean"),oldpath)
for name in ("IndependentCheck","Inversion","Extended"):
    compile_lean(pkg/"independent"/(name+".lean"),oldpath)
assert {f.stem for f in tmp.glob("*.olean")}==rebuild|{"IndependentCheck","IndependentSpec","Inversion","Extended"}
logs=out/"logs/independent"
logs.mkdir(parents=True)
shutil.copyfile(expected/"theorems.txt",logs/"theorems.txt")
with (out/"full.jsonl").open("xb") as h:
    run("leanexport","Extended","--",*roots,cwd=tmp,env=dict(os.environ,LEAN_PATH=oldpath),stdout=h)
run(sys.executable,pkg/"audit.py","export",logs,out/"full.jsonl")
if (folder/"export.json").is_file():
    equal(folder/"export.json",logs/"export.json")
    notify("New proof file matches the published incremental export.")
shutil.copy2(pkg/"kernels.py",out/"kernels.py")
notify("INCREMENTAL BUILD PASS. The previous modules have not been edited.")
