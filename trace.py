#!/usr/bin/env python3
"""Recompute dependencies from Lean's exported expression graph, without using Lean.

Run with Python 3.11+ from the extracted package. Types, terms, constructors
and projections are read from the JSON Lines certificate. The saved Lean logs
are comparison targets, never a source of edges in the reconstructed graph.
This checks dependencies only. Run recheck.sh for actual kernel checking.
"""
from array import array
from pathlib import Path
from collections import defaultdict, Counter
import csv
import hashlib
import json
import sys

if not __debug__:
    raise RuntimeError("Run without Python optimization.")

root = Path(__file__).resolve().parent
logs = root / "logs"
cert = root / "certificate"
targets = {
    "main": "BES.theorem11Standalone",
    "alternative": "BES.Revision.alternateStandalone",
    "templates": "BES.Templates.allFacts",
}
additional = (root / "independent" / "inversion.txt").read_text().splitlines()
assert len(additional)==len(set(additional))==10 and all(x.startswith("Inversion.") for x in additional)
extra = ["Independent.verified", "Independent.revisedVerified", "Independent.templatesVerified"]
allowed = {"propext", "Classical.choice", "Quot.sound"}

def lines(name):
    return (logs / name).read_text(encoding="utf-8").splitlines()

def table(name):
    with (logs / name).open(encoding="utf-8", newline="") as f:
        yield from csv.DictReader(f, delimiter="\t")

def same(a, b, where):
    if a != b:
        print(where, file=sys.stderr)
        print("In export only:", sorted(a-b)[:12], file=sys.stderr)
        print("In comparison only:", sorted(b-a)[:12], file=sys.stderr)
        raise AssertionError(where)

# The only property of an expression we need is the set of constants in it.
# A leaf is represented by a negative name id or 0 for the empty set.
# A positive integer points to a pair whose two sets are to be united.
# Ids and pairs are stored in flat arrays to keep memory use bounded.
class Terms:
    def __init__(self):
        self.ids = array("i")
        self.nodes = array("i", [0, 0])

    def merge(self, a, b):
        if a == 0 or a == b:
            return b
        if b == 0:
            return a
        i = len(self.nodes)
        self.nodes.append(a)
        self.nodes.append(b)
        return i

    def push(self, row):
        ids, merge = self.ids, self.merge
        assert row.pop("ie") == len(ids) and len(row) == 1
        key, t = row.popitem()
        if key == "const":
            assert t["name"] > 0
            x = -t["name"]
        elif key == "app":
            x = merge(ids[t["fn"]], ids[t["arg"]])
        elif key in ("lam", "forallE"):
            x = merge(ids[t["type"]], ids[t["body"]])
        elif key == "proj":
            assert t["typeName"] > 0
            x = merge(-t["typeName"], ids[t["struct"]])
        elif key == "letE":
            x = merge(ids[t["type"]], merge(ids[t["value"]], ids[t["body"]]))
        elif key in ("sort", "bvar", "natVal", "strVal"):
            x = 0
        else:
            raise ValueError(("unknown expression record", key))
        ids.append(x)

    def constants(self, e):
        seen, out, stack = set(), set(), [self.ids[e]]
        ns = self.nodes
        while stack:
            p = stack.pop()
            if p < 0:
                out.add(-p)
            elif p != 0 and p not in seen:
                seen.add(p)
                stack.append(ns[p])
                stack.append(ns[p+1])
        return out

def read_export(parts=None):
    terms = Terms()
    names, types, deps, kinds = [""], {}, {}, {}
    roots = set(targets.values()) | set(extra)
    seen_names = set()
    constructors = {}
    def record(kind, data):
        i = data["name"]
        assert 0 < i < len(names) and i not in deps and names[i] not in seen_names, names[i]
        seen_names.add(names[i])
        assert not data.get("isUnsafe", False) and data.get("safety", "safe") == "safe"
        kinds[i] = kind
        a = terms.constants(data["type"])
        if names[i] in roots:
            types[i] = a.copy()
        if kind in ("def", "thm", "opaque"):
            a.update(terms.constants(data["value"]))
        if kind == "inductive":
            a.update(data["ctors"])
            constructors[i] = data["ctors"]
        if kind == "rec":
            a.update(data["all"])
        a.discard(i)
        deps[i] = array("i", sorted(a))

    h = hashlib.sha256()
    header = False
    top_counts = Counter()
    if parts is None:
        parts=(("proof.jsonl", "export.json"), ("independent.append.jsonl", "independent/export.json"))
    for part, stats in parts:
        with (cert / part).open("rb") as fp:
            for raw in fp:
                h.update(raw)
                row = json.loads(raw)
                if "ie" in row:
                    terms.push(row)
                elif "in" in row:
                    assert row["in"] == len(names)
                    node = row["str"] if "str" in row else row["num"]
                    partname = node["str"] if "str" in row else str(node["i"])
                    prefix = names[node["pre"]]
                    names.append(prefix + "." + partname if prefix else partname)
                elif "il" in row:
                    continue    # Universe expressions contain no declaration references.
                elif "inductive" in row:
                    top_counts["inductive"] += 1
                    block = row["inductive"]
                    for key, kind in (("types","inductive"),("ctors","ctor"),("recs","rec")):
                        for item in block[key]:
                            record(kind, item)
                elif "meta" in row:
                    assert not header and row["meta"]["format"]["version"] == "3.1.0"
                    assert row["meta"]["lean"]["version"] == "4.36.0"
                    header = True
                else:
                    (kind, data), = row.items()
                    assert kind in ("def", "thm", "opaque", "quot", "axiom"), kind
                    top_counts[kind] += 1
                    record(kind, data)
        print(Path(part).name, "cumulative", len(terms.ids), "expressions,", len(deps), "declarations", flush=True)
        expected = json.loads((logs / stats).read_text(encoding="utf-8"))
        assert h.hexdigest() == expected["sha256"]
        assert top_counts["thm"] == expected["exported_theorems"]
        assert top_counts["def"] == expected["exported_defs"]
        assert top_counts["inductive"] == expected["inductive_groups"]
        decl_counts=Counter(kinds.values())
        print("  top-level records",sum(top_counts.values()), dict(sorted(top_counts.items())))
        print("  individual declarations",sum(decl_counts.values()), dict(sorted(decl_counts.items())))
        assert len(deps) == (sum(top_counts.values())-top_counts["inductive"]
                             +sum(decl_counts[k] for k in ("inductive","ctor","rec")))
        assert all(d in deps for ds in deps.values() for d in ds), "unresolved reference"
        assert all(kinds[j] == "ctor" for js in constructors.values() for j in js)
    assert header
    return names, types, deps, kinds

def reachable(starts, graph):
    seen = set(starts)
    stack = list(seen)
    while stack:
        for d in graph[stack.pop()]:
            if d not in seen:
                seen.add(d)
                stack.append(d)
    return seen

def main():
    names, types, deps, kinds = read_export()
    idx = {names[i]: i for i in deps}
    def strings(ids):
        return {names[i] for i in ids}
    axioms = {i for i in deps if kinds[i] == "axiom"}
    same(strings(axioms), allowed, "all axioms")
    proj = {r["declaration"]: r for r in table("declarations.tsv")}
    selected = {i for i in deps if names[i] in proj}
    actual = strings(selected)
    assert not any(i not in selected and
                   (names[i].startswith("BES.") or ".BES." in names[i]) for i in deps)
    thms = set(lines("theorems.txt"))
    assert all(kinds[idx[c]] == "thm" for c in thms | set(extra) | set(additional))
    print(len(thms), "project proof roots and", len(extra), "theorems with separate specifications.")
    print(len(additional), "additional inversion theorems checked in the export.")
    assert set(lines("independent/theorems.txt"))==thms|set(extra)|set(additional)
    for c in additional:
        assert strings(reachable([idx[c]],deps) & axioms)==allowed, c
        assert not any(names[i].startswith("Independent.") for i in reachable([idx[c]],deps))
    propagated = {r["declaration"]:set(r["project_closure"].split(","))
                  for r in table("display/closure.tsv")}
    expected = defaultdict(set)
    for r in table("references.tsv"):
        expected[r["user"]].add(r["depends_on"])
    backward = defaultdict(list)
    for c, ds in deps.items():
        for d in ds:
            backward[d].append(c)
    axsets = {a: reachable([a], backward) for a in axioms}
    del backward
    diffs = []
    edge_count = 0
    for i in selected:
        c = names[i]
        info = proj[c]
        assert info["kind"] == kinds[i] and info["codegen_unsafe"] == "false", c
        neighbours = strings(set(deps[i]) & selected)
        same(neighbours, expected[c], c + " dependencies")
        edge_count += len(neighbours)
        used = strings(a for a, reach in axsets.items() if i in reach)
        printed = set(info["axioms"].split(",")) - {""}
        same(used, propagated.get(c,printed), c + " project-closed axioms")
        if used != printed:
            assert printed < used and c not in thms
            diffs.append((c, info["kind"], ",".join(sorted(printed)), ",".join(sorted(used))))
    print(len(actual), "project declarations in the certificate,", edge_count,
          "direct project references. Kinds and references agree with Lean.")
    print("Differences from imported Lean axiom lists:", len(diffs), "in the export, zero project proof roots.")
    print("All match the project-closed lists. The following rows show name, kind, imported list, export closure.")
    for d in sorted(diffs):
        print("DIFF", *d, sep="\t")
    print(len(proj) - len(actual), "additional imported declarations are outside the exported proofs.")
    closures = {}
    for tag, target in [*targets.items(), *[("",c) for c in extra]]:
        i = idx[target]
        all_used = reachable([i], deps)
        local = strings(all_used & selected)
        used_ax = strings(all_used & axioms)
        same(used_ax, allowed, target + " axioms")
        if tag:
            expected_local = {r["declaration"] for r in table(tag + ".tsv")}
            same(local, expected_local, target + " closure")
            closures[tag] = local
        if tag in ("main", "alternative"):
            fn = "statement-constants.txt" if tag == "main" else "alternative-constants.txt"
            same(strings(types[i]), set(lines(fn)), target + " type")
        through_type = reachable(types[i], deps) & selected
        if tag != "templates":
            assert not through_type, (target, sorted(strings(through_type))[:4])
        print(target)
        print("  direct constants in type", len(types[i]),
              "| project dependencies of type, transitive", len(through_type))
        print("  closure including root", len(all_used), "| project", len(local),
              "| axioms", ", ".join(sorted(used_ax)))
        assert not any(names[v].startswith("Inversion.") for v in all_used)
    print("The three statements and the three proof roots never use the inversion addendum.")
    shared = closures["main"] & closures["alternative"]
    print("Two main closures, shared project declarations", len(shared),
          "| original only", len(closures["main"] - shared),
          "| revision only", len(closures["alternative"] - shared))
    same(set(shared) & {"BES.Greedy.matching"}, {"BES.Greedy.matching"}, "common matching theorem")
    assert {"BES.Construct.profitable","BES.Construct.packAll","BES.lower11","BES.upper11"} <= closures["main"]
    assert {"BES.Revision.Sampling.profitableOutcome","BES.Revision.Sampling.packing",
            "BES.Revision.revisedLower","BES.Revision.revisedUpper"} <= closures["alternative"]
    print("Both lower and upper proofs found. Both use the proved conflict-free matching theorem.")
    print("TRACE PASS. This checks dependency data. Run recheck.sh for kernel verification.")

if __name__ == "__main__":
    main()
