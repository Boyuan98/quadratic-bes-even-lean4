#!/usr/bin/env python3
"""Check 1723 proof roots, including 36 additional results on Sections
8 and 10-11. No network or prior build needed for this replay.
"""
from pathlib import Path
import os, sys, argparse, json, hashlib, shutil, subprocess, tempfile
assert __debug__
here=Path(__file__).resolve().parent
pkg=here.parent
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument('--increment',action='store_true',help="Use the stepwise proof of cert6.")
cli.add_argument('--suite',action='store_true',help="Use five checkers with the original and six with the stepwise proof.")
cli.add_argument('--existing',type=Path,help="Use a fresh full.jsonl from extras/build.py with a matching hash.")
args=cli.parse_args()
if args.existing:args.existing=args.existing.resolve(strict=True)
os.chdir(pkg)
def stats(name):return json.loads(name.read_text(encoding='utf8'))
def run(*cmd,**kw):subprocess.run([str(x) for x in cmd],check=True,**kw)
def sha(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
cert=pkg/'certificate'
run('sha256sum','--quiet','-c','SHA256SUMS')
expected=here/('increment.json' if args.increment else 'export.json')
meta=stats(expected)
assert meta["project_roots"]==1723
assert meta["axioms"]==["Classical.choice","Quot.sound","propext"]
print("1723 roots. Six-edge proof:",'step by step' if args.increment else 'original',flush=True)
with tempfile.TemporaryDirectory(prefix="EvenBES-additional-") as tmp:
    tmp=Path(tmp)
    if args.existing:
        proof=args.existing
    else:
        proof=tmp/'full.jsonl'
        prefix=stats(pkg/'increment6/prefix.json')['common_bytes'] if args.increment else None
        with proof.open('xb') as out:
            with (cert/'proof.jsonl').open('rb') as f:
                if prefix is not None:
                    while prefix:
                        buf=f.read(min(2**20,prefix))
                        assert buf
                        out.write(buf)
                        prefix-=len(buf)
                else:
                    shutil.copyfileobj(f,out)
            second='increment6.tail.jsonl' if args.increment else 'independent.append.jsonl'
            with (cert/second).open('rb') as f:shutil.copyfileobj(f,out)
            third='steps6.append.jsonl' if args.increment else 'steps.append.jsonl'
            with (cert/third).open('rb') as f:shutil.copyfileobj(f,out)
    assert proof.stat().st_size==meta['bytes'] and sha(proof)==meta['sha256']
    folder=tmp/'logs/independent'
    folder.mkdir(parents=True)
    shutil.copyfile(expected,folder/'export.json')
    shutil.copyfile(pkg/'kernels.py',tmp/'kernels.py')
    checkers=['leanchecker']
    if args.suite or shutil.which("nanoda_bin") or os.environ.get('BES_REQUIRE_NANODA')=='1':
        checkers.append("nanoda_bin")
    if args.suite:
        checkers+=['leanchecker-paranoid','lean4lean','con-leche']
        if args.increment:checkers.append('con-ron')
    run(sys.executable,'-u',tmp/'kernels.py','check',*checkers,'--existing',proof,cwd=tmp)
print('ADDITIONAL REPLAY PASS')
