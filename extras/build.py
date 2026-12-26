#!/usr/bin/env python3
"""Compile the additional tests after a successful source or cache build.

Run from the proof package with a new output directory. No original file
is edited. Optionally use the modules built by increment6/build.py instead.
Use replay.py to replay the resulting export in an empty environment.
"""
from pathlib import Path
import argparse, sys, os, json, hashlib, re, shutil, subprocess

assert __debug__
here=Path(__file__).resolve().parent
pkg=here.parent
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument('project',type=Path,help="Built directory, ending in EvenBES")
cli.add_argument('output',type=Path,help="A new directory")
cli.add_argument('--increment',type=Path,help="Output of increment6/build.py")
args=cli.parse_args()
project=args.project.resolve(strict=True)
out=args.output.resolve()
alternate=args.increment is not None
if alternate:increment_path=args.increment.resolve(strict=True)
def sha(p):
    with p.open('rb') as h:return hashlib.file_digest(h,'sha256').hexdigest()
def run(*a,**kw):
    return subprocess.run([str(i) for i in a],check=True,**kw)
def inventory(p):
    return json.loads(p.read_text(encoding="utf8"))
def same(a,b):
    assert sha(a)==sha(b),(a,b)
def log(*a):print(*a,flush=True)
for n in ('LEAN_PATH','LEAN_SRC_PATH'):
    os.environ.pop(n,None)
os.environ.setdefault('LEAN_NUM_THREADS','1')
os.chdir(project)
os.environ['PATH']=subprocess.check_output(['lean','--print-prefix'],text=True).strip()+'/bin'+os.pathsep+os.environ['PATH']
version=subprocess.check_output(['lean','--version'],text=True).strip()
assert 'version 4.36.0,' in version
log(version)
log('Six-edge proof:', 'step by step' if alternate else 'original')
assert (project/'.lake/build/lib/lean/Revision.olean').is_file()
base=project/'run/independent'
if alternate:
    base=increment_path
    layer=base/'modules'
    stats=base/'logs/independent'
else:
    layers=sorted(p.parent for p in (project/'run').glob('spec.*/Extended.olean'))
    assert len(layers)==1, 'Use a fresh project with exactly one independent build.'
    layer=layers[0]
    stats=base
if (pkg/'SHA256SUMS').is_file():
    run('sha256sum','--quiet','-c','SHA256SUMS',cwd=pkg)
    same(stats/'export.json',pkg/('increment6/export.json' if alternate else 'logs/independent/export.json'))
    for name in ('IndependentSpec','IndependentCheck','Inversion','Extended'):
        same(layer/(name+'.lean'),pkg/'independent'/(name+'.lean'))
    same(pkg/'audit.py',project/'audit.py')
    for name in ('lean-toolchain','lakefile.toml','lake-manifest.json'):same(pkg/name,project/name)
old=base/'full.jsonl'
assert sha(old)==inventory(stats/'export.json')['sha256']
assert (layer/'Extended.olean').is_file()
out.mkdir()
lib=out/'modules'
lib.mkdir()
report=out/'logs/independent'
report.mkdir(parents=True)
roots=(stats/'theorems.txt').read_text().splitlines()
more=(here/'extra.txt').read_text().splitlines()
names=roots+more
assert len(roots)==1687 and len(more)==36
assert len(set(names))==len(names)==1723
(report/'theorems.txt').write_text('\n'.join(names)+'\n')
shutil.copyfile(report/'theorems.txt',out/'theorems.txt')
lp=subprocess.check_output(['lake','--no-cache','env','printenv','LEAN_PATH'],text=True).strip()
os.environ['LEAN_PATH']=os.pathsep.join([str(lib),str(layer),lp])
os.chdir(lib)
src=[]
for mod in ('Sharp82','Order10','Weights10','ReviewChecks'):
    f=mod+'.lean'
    shutil.copyfile(here/f,f)
    log(sha(Path(f)),f)
    s=Path(f).read_text(encoding='utf8')
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)\b',s)
    if mod!='ReviewChecks':
        ns=re.search(r'^namespace (\S+)',s,re.M)[1]
        src.extend(ns+'.'+v for v in re.findall(r'^(?:lemma|theorem) (\S+)',s,re.M))
    else:
        assert src==more
        for keyword in ('check @','print axioms '):
            assert re.findall(r'^#'+keyword+r'(\S+)$',s,re.M)==more
    opts=['lean','-DwarningAsError=true','-o',mod+'.olean',f]
    if mod=='ReviewChecks':
        with (out/'types.log').open('wb') as h:run(*opts,stdout=h)
    else:
        run(*opts)
        run('leanchecker','-v',mod)
txt=(out/'types.log').read_text(encoding='utf8')
for name in more:
    assert txt.count("'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]")==1,name
assert not re.search(r'sorryAx|error:|warning:',txt)
if (here/'types.log').exists():same(out/'types.log',here/'types.log')
log('All 36 public results checked. Only propext, Classical.choice and Quot.sound.')
log('Exporting',len(names),'proof roots')
with (out/'full.jsonl').open('wb') as w:run('leanexport','ReviewChecks','--',*names,stdout=w)
run(sys.executable,project/'audit.py','export',report,out/'full.jsonl')
comparison=here/('increment.json' if alternate else 'export.json')
if comparison.is_file():
    same(report/'export.json',comparison)
    log('Full export matches the published SHA-256 digest.')
with old.open('rb') as a,(out/'full.jsonl').open('rb') as b,(out/'append.jsonl').open('xb') as c:
    while buf:=a.read(1<<20):assert b.read(len(buf))==buf
    shutil.copyfileobj(b,c)
assert (out/'append.jsonl').stat().st_size>0
if (pkg/'SHA256SUMS').is_file():
    same(out/'append.jsonl',pkg/('certificate/steps6.append.jsonl' if alternate else 'certificate/steps.append.jsonl'))
    log('Suffix identical to the packaged one.')
log('Byte-identical prefix',old.stat().st_size,'bytes')
log('Appended bytes',(out/'append.jsonl').stat().st_size,'SHA-256',sha(out/'append.jsonl'))
log('EXTRA BUILD PASS')
