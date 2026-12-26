#!/usr/bin/env python3
"""How do the bundled checkers report the sizes of small Init exports?

This is a standalone experiment. It creates no Lean declarations and needs
neither the project nor Mathlib. Each run exports the named Init constants
to a temporary directory using Lean 4.36.0, then compares reported counts.
"""
import hashlib, json, os, re, subprocess, tempfile
from pathlib import Path
from collections import Counter
if not __debug__:
    raise RuntimeError("Run the checks with assertions enabled.")
for key in ("LEAN_PATH","LEAN_SRC_PATH"):
    os.environ.pop(key,None)
os.environ["LEAN_NUM_THREADS"]="1"
os.environ["LEAN_ABORT_ON_PANIC"]="1"
os.chdir(Path(__file__).resolve().parent.parent)
binroot=Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip())/"bin"
os.environ["PATH"]=str(binroot)+os.pathsep+os.environ["PATH"]
version=subprocess.check_output(["lean","--version"],text=True).strip()
print(version)
assert "version 4.36.0," in version

def count(cmd,pattern):
    res=subprocess.run(cmd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
    print(" ",cmd[0],res.stdout.strip().splitlines()[-1])
    m=re.search(pattern,res.stdout)
    assert m and not re.search("PANIC|pretty printer error|unable to print",res.stdout,re.I),res.stdout
    return int(m[1])

with tempfile.TemporaryDirectory(prefix="EvenBES-records-") as td:
    os.chdir(td)
    config={"use_stdin":False,"export_file_path":str(Path(td)/"init.jsonl"),
        "permitted_axioms":["propext","Quot.sound","Classical.choice"],
        "unpermitted_axiom_hard_error":True,"num_threads":1,"nat_extension":True,
        "string_extension":True,"pp_to_stdout":True,"pp_declars":[],"print_success_message":True}
    Path("nanoda.json").write_text(json.dumps(config))
    for roots in (["propext"],["Classical.choice"],["Quot.lift"],["Quot.sound"],
                  ["propext","Classical.choice","Quot.sound"]):
        proof=subprocess.check_output(["leanexport","Init","--",*roots])
        Path("init.jsonl").write_bytes(proof)
        print("Init"," ".join(roots), "SHA-256",hashlib.sha256(proof).hexdigest())
        rows=[json.loads(line) for line in proof.splitlines()]
        top=Counter(k for r in rows for k in r if k in {"inductive","thm","def","axiom","opaque","quot"})
        single=top.copy()
        del single["inductive"]
        for r in rows:
            if "inductive" in r:
                for part in ("types","ctors","recs"):single[part]+=len(r["inductive"][part])
        print("  top level",sum(top.values()),dict(sorted(top.items())))
        print("  expanded ",sum(single.values()),dict(sorted(single.items())))
        n=count(["nanoda_bin","nanoda.json"],r"Checked (\d+) declarations with no errors")
        t=count(["lean4lean","--import","init.jsonl"],r"checked (\d+) declarations")
        c=[count([name,"init.jsonl"],r"accepted (\d+) declarations \(--verified\)")
           for name in ("con-leche","con-ron")]
        q=sum(top.values()) - top["quot"] + int(bool(top["quot"]))
        assert n==sum(single.values()) and t==q and c==[q-int("Quot.sound" in roots)]*2
print("RECORD COUNT CONTROLS PASS")
