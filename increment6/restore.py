#!/usr/bin/env python3
"""Restore and compare both exact leanexport streams. No compilation or network.

    python3 increment6/restore.py NEW

Choose a fresh directory outside the package with 800 MB of space.
Then run: python3 NEW/kernels.py check --existing NEW/full.jsonl
"""
import hashlib, json, shutil, subprocess, sys
from pathlib import Path

if not __debug__ or len(sys.argv)!=2:
    raise SystemExit(__doc__)
out=Path(sys.argv[1]).resolve()
inc=Path(__file__).resolve().parent
pkg=inc.parent
if out.exists() or out.is_relative_to(pkg):
    raise SystemExit("Supply a new directory outside the package.")
subprocess.run(["sha256sum","--quiet","-c","SHA256SUMS"],check=True,cwd=pkg)
cf=pkg/"certificate"
logs=pkg/"logs/independent"
target=out/"logs/independent"
tmp=out/"original"
tmp.mkdir(parents=True)
target.mkdir(parents=True)
def load(path):
    return json.loads(path.read_text(encoding="utf8"))
def check(path,meta):
    with path.open("rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest()==meta["sha256"]
    assert path.stat().st_size==meta["bytes"]
def append(dest,fragment):
    with fragment.open("rb") as inp:shutil.copyfileobj(inp,dest,length=2**20)
def execute(*argv):
    subprocess.run([sys.executable,*argv],check=True,cwd=out)
for f in (target,tmp):
    shutil.copyfile(logs/"theorems.txt",f/"theorems.txt")
with (tmp/"full.jsonl").open("xb") as dest:
    append(dest,cf/"proof.jsonl")
    append(dest,cf/"independent.append.jsonl")
check(tmp/"full.jsonl",load(logs/"export.json"))
n=load(inc/"prefix.json")["common_bytes"]
with (out/"full.jsonl").open("xb") as dest:
    with (tmp/"full.jsonl").open("rb") as inp:
        while n>0:
            block=inp.read(min(n,2**20))
            assert block
            n-=len(block)
            dest.write(block)
    append(dest,cf/"increment6.tail.jsonl")
check(out/"full.jsonl",load(inc/"export.json"))
execute(pkg/"audit.py","export",target,out/"full.jsonl")
assert (target/"export.json").read_bytes()==(inc/"export.json").read_bytes()
execute(inc/"compare.py",tmp/"full.jsonl",out/"full.jsonl")
shutil.copyfile(pkg/"kernels.py",out/"kernels.py")
print("RESTORE PASS. Both complete exports match the build logs.")
print("Run kernels.py separately for type checking.")
