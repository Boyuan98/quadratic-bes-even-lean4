#!/usr/bin/env python3
"""Optional serial replays using the checkers shipped with Lean 4.36.0.

Python 3.11+. Run in the extracted proof directory. For the standard audit use
bash recheck.sh offline. This utility never changes either proof fragment.
It runs the binaries directly on the same export, without an OLean import.
Use it only for the checked files of this package.
"""
import argparse, datetime, hashlib, json, os, pathlib, re, resource, shutil, subprocess, tempfile, time

if not __debug__:
    raise RuntimeError("Run without Python optimization.")
root=pathlib.Path(__file__).resolve().parent
commands={
  "leanchecker": ["--from-export"],
  "nanoda_bin": [],
  "leanchecker-paranoid": ["--from-export"],
  "lean4lean": ["--import"],
  "con-leche": ["--verified","--jobs=2"],
  "con-ron": ["--verified","--jobs=1","--progress=2500"],
}
def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def out(*args): print(*args,flush=True)
def date():return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")
def run(argv, **opts):
    return subprocess.run(list(map(str,argv)),**opts)
def prepare():
    os.chdir(root)
    for key in ("LEAN_PATH","LEAN_SRC_PATH"):os.environ.pop(key,None)
    os.environ.setdefault("LEAN_NUM_THREADS","1")
    os.environ.setdefault("RAYON_NUM_THREADS","1")
    os.environ["LEAN_ABORT_ON_PANIC"]="1"
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    p=pathlib.Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip())/'bin'
    os.environ["PATH"]=str(p)+os.pathsep+os.environ["PATH"]
    s=subprocess.check_output(["lean","--version"],text=True).strip()
    out(s)
    assert "version 4.36.0," in s
    out("Started",date(),"LEAN_NUM_THREADS =",os.environ["LEAN_NUM_THREADS"])
    return p
def assemble(tmp,existing):
    info=json.loads((root/"logs/independent/export.json").read_text())
    proof=existing if existing else tmp/"extended.jsonl"
    if not existing:
        with proof.open("xb") as g:
            for part in ("proof.jsonl","independent.append.jsonl"):
                with (root/"certificate"/part).open("rb") as f:
                    shutil.copyfileobj(f,g,2**20)
    assert proof.stat().st_size==info["bytes"]
    assert sha(proof)==info["sha256"]
    out("Extended certificate",info["bytes"],"bytes, SHA-256",info["sha256"])
    return proof
def control(tmp,binpath):
    # Insert no test declarations into the mathematical project.
    tpl=root/"diagnostic"/"Tiny.lean"
    shutil.copy2(tpl,tmp)
    env=dict(os.environ, LEAN_PATH=str(tmp))
    run([binpath/"lean","-DwarningAsError=true","-o","Tiny.olean","Tiny.lean"],
        cwd=tmp,env=env,check=True)
    a=tmp/"positive.jsonl"
    b=tmp/"negative.jsonl"
    with a.open('xb') as f:
        run([binpath/"leanexport","Tiny","--","TinyCount"],cwd=tmp,env=env,stdout=f,check=True)
    # The sole changed literal is the right hand side of the equation.
    data=a.read_bytes()
    x,y=b'"natVal":"24"',b'"natVal":"19"'
    assert data.count(x)==1 and data.count(y)==0
    b.write_bytes(data.replace(x,y))
    rows=[json.loads(s) for s in data.splitlines()]
    assert "thm" in rows[-1]
    lit=next(r["ie"] for r in rows if r.get("natVal")=="24")
    expr={r["ie"]:r for r in rows if "ie" in r}
    def occurs(i):
        if i==lit:return True
        e=expr[i]
        if "app" in e:
            return occurs(e["app"]["fn"]) or occurs(e["app"]["arg"])
        assert set(e)-{"ie"} <= {"const","natVal"},e
        return False
    assert occurs(rows[-1]["thm"]["type"]) and not occurs(rows[-1]["thm"]["value"])
    out("Separate control, same proof term for both equations")
    out("Positive   4 + 5 + 5 + 5 + 5 = 24",sha(a))
    out("Negative   4 + 5 + 5 + 5 + 5 = 19",sha(b))
    return a,b
def replay(binpath,tmp,name,proof,negative):
    prog=binpath/name
    proc=[prog,*commands[name]]
    if name=="nanoda_bin":
        config={"use_stdin":False,"export_file_path":str(proof),
          "permitted_axioms":["propext","Quot.sound","Classical.choice"],
          "unpermitted_axiom_hard_error":True,"num_threads":1,
          "nat_extension":True,"string_extension":True,"print_success_message":True,"pp_to_stdout":True,
          "pp_declars":[]}
        f=tmp/"nanoda.json"
        f.write_text(json.dumps(config))
        proc.append(f)
    else:
        proc.append(proof)
    out("Tool",name,*commands[name],"binary SHA-256",sha(prog),date())
    t=time.monotonic()
    env=dict(os.environ)
    # On the negative control only, let the stock lean4lean finish its error
    # message with its raw printer if rendering the type raises an error.
    if negative and name=="lean4lean":
        env.pop("LEAN_ABORT_ON_PANIC",None)
    if name=="con-ron" and not negative:
        env.setdefault("MALLOC_ARENA_MAX","2")
        log=[]
        with subprocess.Popen(proc,cwd=tmp,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT) as child:
            for buf in child.stdout:
                line=buf.decode("utf-8",errors="replace").rstrip().replace(str(tmp),"<tmp>")
                out(line)
                log.append(line)
            rc=child.wait()
        msg="\n".join(log)
    else:
        reply=run(proc,cwd=tmp,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        msg=reply.stdout.decode("utf-8",errors="replace").strip().replace(str(tmp),"<tmp>")
        out(msg)
        rc=reply.returncode
    out(name,"exit",rc,"elapsed %.2f s"%(time.monotonic()-t),"cumulative child peak RSS (Linux KiB)", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if negative:
        if name=="nanoda_bin":
            return rc!=0 and "assertion failed: self.def_eq" in msg
        return rc!=0 and "TinyCount" in msg and "type mismatch" in msg
    if rc!=0 or re.search(r"PANIC|panicked|[1-9][0-9]* pretty printer errors?|unable to print",msg,re.I):
        return False
    if name=="nanoda_bin":return bool(re.search(r"Checked [1-9][0-9]* declarations with no errors",msg))
    if name=="lean4lean":return bool(re.search(r"checked [1-9][0-9]* declarations",msg))
    if name.startswith("con-"):return bool(re.search(r"accepted [1-9][0-9]* declarations \(--verified\)",msg))
    return "kernel accepts the solution" in msg
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=["control","check"])
    p.add_argument("tools",nargs="*",help="Executable names. Omit for all six.")
    p.add_argument("--existing",type=pathlib.Path,help="Use an already concatenated export, checked by SHA-256.")
    args=p.parse_args()
    if args.existing:args.existing=args.existing.resolve(strict=True)
    selected=args.tools or list(commands)
    if len(set(selected))!=len(selected) or not set(selected)<=commands.keys():
        p.error("Choose distinct names in "+", ".join(commands))
    binpath=prepare()
    with tempfile.TemporaryDirectory(prefix='EvenBES-checkers-') as d:
        tmp=pathlib.Path(d)
        if args.mode=="control":
            pos,neg=control(tmp,binpath)
        else:
            pos,neg=assemble(tmp,args.existing),None
        passed=[]
        for name in selected:
            ok=replay(binpath,tmp,name,pos,False)
            if neg is not None and ok:
                ok=replay(binpath,tmp,name,neg,True)
            if ok:passed.append(name)
            out("Result",name,"PASS" if ok else "FAILED")
        out(len(passed),"of",len(selected),"checks passed",date())
        if len(passed)!=len(selected):raise SystemExit(1)
        if neg is None:assert sha(pos)==json.loads((root/"logs/independent/export.json").read_text())["sha256"]
        out(args.mode.upper(),"PASS")
if __name__=="__main__":main()
