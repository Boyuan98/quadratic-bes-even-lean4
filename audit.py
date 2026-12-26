#!/usr/bin/env python3
"""Reproducible audit driver. It reads Lean's environment dump and export only.
No Python result is used by the mathematical proof."""
from collections import Counter, defaultdict, deque
from pathlib import Path
import hashlib, json, re, subprocess, sys, tomllib

ROOT = Path(__file__).resolve().parent
cfg = tomllib.loads((ROOT / 'lakefile.toml').read_text())
modules = sorted(cfg['defaultTargets'])
lock = json.loads((ROOT / 'lake-manifest.json').read_text())
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
pin = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
checks = ['CheckTarget','Check52','Check82','Example51','Check6','Check8','Check9','Check11','CheckProgress']
tests = set(checks + ['Inspect'])
head = 'BES.theorem11Standalone'
paper = 'BES.theorem11Paper'
verified = 'BES.theorem11Raw'
scope = [head, paper, verified, 'BES.lower11','BES.upper11','BES.Construct.throughAssembly',
         'BES.theorem21','BES.theorem22Any','BES.lemma32Any','BES.Construct.packAll',
         'BES.Construct.algorithm41','BES.Construct.lemma42Nodes','BES.theorem93',
         'BES.allEven','BES.corollary12','BES.corollary12Rate','BES.Obstruction.naiveFails']

scope += ['BES.Revision.alternateStandalone', 'BES.Revision.markedBijection', 'BES.Revision.markedMaxima', 'BES.Revision.divisionFreeA', 'BES.Revision.divisionFreeF', 'BES.Revision.Chain.withReserves', 'BES.Revision.Restore.lemma63', 'BES.Revision.Restore.theorem91Via63', 'BES.Revision.SixCase.via63', 'BES.Revision.Blocks.sixBlock', 'BES.Revision.Blocks.fourBlock', 'BES.Revision.Blocks.threeContacts', 'BES.Revision.Paths.noOverlap', 'BES.Revision.Paths.simpleFive', 'BES.Revision.Cost.fourI', 'BES.Revision.Cost.fourII', 'BES.Revision.Cost.sixI', 'BES.Revision.Cost.sixII', 'BES.Revision.Eighteen.elevenHits', 'BES.Revision.Eighteen.matching', 'BES.Revision.Eighteen.restore18', 'BES.Revision.SixCase.finite62', 'BES.Revision.Subsums.eleven', 'BES.Revision.Subsums.localBound', 'BES.Revision.Subsums.finite94', 'BES.Revision.Sparse.extensionIff', 'BES.Revision.Sparse.twoGaps', 'BES.Revision.Sparse.sixFromSecondary', 'BES.Revision.Sparse.fourBetween', 'BES.Revision.Sparse.whenExtra', 'BES.Revision.Sparse.ruleBoth', 'BES.Revision.Sparse.perPrimary', 'BES.Revision.Sparse.exactTotal', 'BES.Revision.Sparse.lemma101', 'BES.Revision.Sparse.lemma111', 'BES.Revision.Sparse.gainOf', 'BES.Revision.Sparse.gainVia83', 'BES.Revision.Return.fourBudgetI', 'BES.Revision.Return.fourBudgetII', 'BES.Revision.Return.sixBudget', 'BES.Revision.Return.lemma83II', 'BES.Revision.Return.restrictions', 'BES.Revision.Return.noPairedTransfer', 'BES.Revision.Return.otherEnd', 'BES.Revision.Return.endNotShadow', 'BES.Revision.Return.manyCount', 'BES.Revision.Sparse.gapRequests', 'BES.Revision.Sparse.noFiveOnEither', 'BES.Revision.Sparse.fixedOffset', 'BES.Revision.Sparse.satisfies83', 'BES.Revision.Sparse.clearBlock', 'BES.Revision.RowOne.listedIff', 'BES.Revision.RowOne.filledIff', 'BES.Revision.RowOne.lemma71', 'BES.Revision.RowOne.precise81', 'BES.Revision.RowOne.gainOf']
alt = 'BES.Revision.alternateStandalone'
scope += ["BES.Revision.Sampling.connectedCount","BES.Revision.Sampling.componentFormula","BES.Revision.Sampling.connectedOfMany","BES.Revision.Sampling.eachShares","BES.Revision.Sampling.exactTransversals","BES.Revision.Sampling.bankSize","BES.Revision.Sampling.supportCount","BES.Revision.Sampling.allSizes","BES.Revision.Sampling.selectParameters","BES.Revision.Sampling.profitableOutcome","BES.Revision.Sampling.sharpCopies","BES.Revision.Sampling.sharpProfitable","BES.Revision.Sampling.inside","BES.Revision.Sampling.analyze","BES.Revision.Sampling.valid","BES.Revision.Sampling.liftWith","BES.Revision.Sampling.lift32","BES.Revision.Sampling.dense","BES.Revision.Sampling.packing","BES.Revision.Sampling.arbitrarySeed","BES.Revision.Return.casesI","BES.Revision.Return.casesII","BES.Revision.Return.sixBudgetI","BES.Revision.Return.fewBound","BES.Revision.RowOne.packingSlack","BES.Revision.RowOne.restoredWithSlack","BES.Revision.RowOne.extendSix","BES.Revision.revisedLower","BES.Revision.revisedLimit"]

tmpl='BES.Templates.allFacts'
scope += ['BES.Revision.Restore.overlapBound', 'BES.Templates.criterion', 'BES.Templates.allParameters', 'BES.Templates.allDensities', 'BES.Templates.allFacts', 'BES.Templates.proportional', 'BES.Templates.exactRatio', 'BES.Templates.ratioIff', 'BES.Templates.coprimeScale', 'BES.Templates.blocked', 'BES.Templates.shadowStep', 'BES.Templates.missing', 'BES.Templates.noRepeatedPair', 'BES.Templates.closedShadow', 'BES.Templates.strictForest', 'BES.Templates.chooseLinks', 'BES.Templates.chargeStrict', 'BES.Templates.strictCore', 'BES.Templates.diamondCounts', 'BES.Templates.diamondSeed', 'BES.Templates.threeSeed', 'BES.Templates.strictOdd', 'BES.Templates.strict51', 'BES.Templates.atMostOne', 'BES.Templates.fewMarks', 'BES.Templates.allLinks', 'BES.Templates.onNaturals', 'BES.Templates.positive', 'BES.Templates.upper', 'BES.Templates.supremum', 'BES.Templates.add', 'BES.Templates.scale', 'BES.Templates.restoredHalf', 'BES.Templates.strictGain', 'BES.Templates.strictRestore', 'BES.Templates.emptyLoss', 'BES.Templates.strict18', 'BES.Templates.halfWeights', 'BES.Templates.strict62', 'BES.Templates.oddValue', 'BES.Templates.oddStrict', 'BES.Templates.saturate', 'BES.Templates.smallSizes', 'BES.Templates.sizeTwo', 'BES.Templates.sizeThree', 'BES.Templates.sizeFour', 'BES.Templates.sizeSix', 'BES.Construct.exactPayment', 'BES.Templates.firstTemplate', 'BES.Templates.onlyTwelve', 'BES.Templates.sizeCriterion', 'BES.Templates.attained', 'BES.Templates.across', 'BES.Templates.combine']

scope += ['BES.Templates.rounding', 'BES.Templates.gap', 'BES.Templates.unboundedSize']
def require(t, msg):
    if not t: raise RuntimeError(msg)
def save(p, lines):
    p.write_text('\n'.join(lines) + '\n', encoding='utf-8')
def sha(p):
    with p.open('rb') as f: return hashlib.file_digest(f, 'sha256').hexdigest()
def src(m): return (ROOT / (m+'.lean')).read_text()
def tsv(file, title, rows):
    save(file, ['\t'.join(map(str, r)) for r in [title, *rows]])
def imported(s):
    return set(re.findall(r'^(?:public )?import ([\w.]+)$', s, re.M))
def declarations():
    for f in modules:
        ns=[]
        for i,line in enumerate(src(f).splitlines(),1):
            if line.startswith('namespace '): ns.append(line.split()[1])
            elif line.startswith('end ') and ns and line.split()[1]==ns[-1]: ns.pop()
            elif m:=re.match(r'^(?:@\[[^]]+\] )?(?:noncomputable )?(theorem|lemma|structure|def|abbrev|inductive) ([^ :()]+)',line):
                yield ('.'.join(ns+[m[2]]),m[1],f,i)

def prepare(out):
    require((ROOT/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.36.0', 'toolchain changed')
    require(cfg['require'][0]['rev'] == pin and lock['packages'][0]['rev'] == pin, 'Mathlib pin')
    require(len(modules) == len(set(modules)) and set(modules) == {k['name'] for k in cfg['lean_lib']}, 'defaultTargets mismatch')
    actual = {p.stem for p in ROOT.glob('*.lean')}
    expected = set(modules)|tests
    require(actual == expected, f'unaccounted Lean files: {actual ^ expected}')
    bad=re.compile(r'(?<![\w])(?:sorry|admit|axiom|native_decide|sorryAx|implemented_by|extern|unsafe|postulate|ofReduceBool|ofReduceNat|trustCompiler|debug\.skipKernelTC)(?![\w])')
    extra=re.compile(r'^\s*(?:run_cmd|#eval|elab|macro|initialize|builtin_initialize|syntax|opaque|partial|meta)\b')
    math=set()
    lines=0
    for f in sorted(expected):
        text=src(f)
        for i,line in enumerate(text.splitlines(),1):
            if f=='Inspect':
                require(not re.search(r'\b(?:sorry|admit|axiom|native_decide|sorryAx)\b',line), f'{f}:{i}')
                continue
            require(not bad.search(line) and not extra.search(line),f'disallowed text {f}:{i} {line}')
        if f in modules:
            lines+=len(text.splitlines())
            require(text.startswith('module\n'),f'missing module directive {f}')
            for m in imported(text):
                if m.startswith('Mathlib.'): math.add(m)
                else: require(m in modules, f'unaccounted import {f} -> {m}')
    save(out/'modules.txt',modules)
    save(out/'mathlib-roots.txt',sorted(math))
    save(out/'checks.txt',checks)
    decls=sorted(declarations())
    named=[x for x,k,_,_ in decls if k in ('lemma','theorem')]
    require(len(named)==len(set(named)) and set(scope)<=set(named),'named theorem inventory')
    tsv(out/'index.tsv',['declaration','kind','module','line'],decls)
    save(out/'theorems.txt',named)
    print(f'Source scan PASS. {len(modules)} proof modules, {lines} lines, {len(decls)} named declarations, {len(named)} handwritten theorems/lemmas, {len(tests)} tests.')
    print(f'{len(math)} Mathlib entry modules. No proof placeholders, custom axioms, native_decide or proof-side metaprogram commands detected.')

def versions(out):
    rows=[]
    for p in lock['packages']:
        base = ROOT/'.lake'/'packages'/p['name']
        def git(*args):
            return subprocess.check_output(['git','-C',str(base),*args],text=True).strip()
        rev=git('rev-parse','HEAD')
        require(rev==p['rev'],f"{p['name']}: found {rev}, expected {p['rev']}")
        require(not git('status','--porcelain','--untracked-files=no'),f"modified tracked dependency files: {p['name']}")
        rows.append((p['name'],rev,p['url']))
    tsv(out/'packages.tsv',['package','git_commit','url'],rows)
    print('PASS: all '+str(len(rows))+' dependency checkouts match the manifest with clean tracked files.')

def reach(deps,root):
    prev={root:None}
    q=deque([root])
    while q:
        a=q.popleft()
        for b in sorted(deps.get(a,())):
            if b not in prev:prev[b]=a;q.append(b)
    return prev

def trace(parent,leaf):
    path=[]
    while leaf is not None:
        path.append(leaf)
        leaf=parent[leaf]
    return path[::-1]

def collect(out):
    a={}; ms={}; dup=[]; refs=defaultdict(set); final=None
    used=set(); alternate=set(); loc={}
    for line in (out/'inspect.log').read_text().splitlines():
        tag,*r=line.split('\t')
        if tag=='MOD':
            m,num=r
            ms[m]=int(num)
        elif tag=='DUP':
            dup.append(r)
        elif tag=='DEC':
            m,k,c,unsafe,ax=r
            require(c not in a and k!='ax',f'new axiom or duplicate: {c}')
            require(unsafe in ('true','false'), 'safety field')
            require(not (set(filter(None,ax.split(',')))-allowed),f'axioms: {line}')
            a[c]=(m,k,unsafe,ax)
        elif tag=='REF':
            c,d=r; refs[c].add(d)
        elif tag=='TYP':
            used.add(r[0])
        elif tag=='ALT':
            alternate.add(r[0])
        elif tag=='LOC':
            loc[r[0]]=(int(r[1]),int(r[2]))
        elif tag=='PASS':
            final=tuple(map(int,r))
        else: raise ValueError(line)
    require(set(ms)==set(modules),f'missing or extra imported modules: {set(ms)^set(modules)}')
    require(final==(len(modules),len(a)), 'truncated declaration audit')
    require(Counter(v[0] for v in a.values()) + Counter(d[0] for d in dup) == Counter(ms),'module count mismatch')
    for m,other,c in dup:
        require(m in ms and other in ms and a[c][1]=='thm' and c.endswith(('.eq_1','.congr_simp')), 'unexpected repeated name '+c)
    tsv(out/'generated-duplicates.tsv',['module','also_emitted_in','generated_name'],dup)
    unsafe={c for c,v in a.items() if v[2]=='true'}
    require(unsafe <= {'BES.Greedy.Tag.ctorIdx._impl'},f'unknown compiler auxiliary: {unsafe}')
    for c,ds in refs.items():
        require(c in a and ds <= a.keys(), 'unknown endpoint')
        require(not (ds & unsafe), 'code generator helper used in proof or definition: '+c)
    tsv(out/'declarations.tsv',['declaration','module','kind','codegen_unsafe','axioms'],
        ((c,*v) for c,v in sorted(a.items())))
    tsv(out/'references.tsv',['user','depends_on'], ((c,d) for c in sorted(refs) for d in sorted(refs[c])))
    require(len(used)>0 and not (used & a.keys()),'project reference in standalone statement')
    save(out/'statement-constants.txt', sorted(used))
    require(len(alternate)>0 and not (alternate & a.keys()),'project reference in alternative statement')
    save(out/'alternative-constants.txt', sorted(alternate))
    print(f'Alternative type PASS. {len(alternate)} constants, zero project constants, no free variables or metavariables.')
    print(f'Standalone type PASS. {len(used)} referenced constants, zero project constants, no free variables or metavariables.')
    named=list(declarations())
    for c,k,m,i in named:
        require(c in a and a[c][0]==m, f'source/environment mismatch {m}:{i} {c}')
        if k in ('lemma','theorem'): require(a[c][1]=='thm',f'wrong declaration kind {c}')
        require(c in loc and loc[c][0]==i and loc[c][1]>=i, f'Lean range mismatch for {c}')
    tsv(out/'locations.tsv',['declaration','module','start','end'],
        ((c,m,*loc[c]) for c,k,m,i in named))
    checked=0
    for f in checks:
        log=(out/('target.log' if f=='CheckTarget' else f+'.log')).read_text()
        require(not re.search(r'sorryAx|warning:|error:|error\(',log),f'Lean diagnostic {f}')
        for c in re.findall(r'^#print axioms (\S+)',src(f),re.M):
            match=re.search("'"+re.escape(c)+r"' depends on axioms: \[([^\]]*)\]",log)
            if match:
                require(set(match[1].split(', '))<=allowed,c)
                if c in a: require(set(match[1].split(', ')) == set(a[c][3].split(',')),c)
            else: require("'"+c+"' does not depend on any axioms" in log, 'missing output: '+c)
            checked+=1
    targets=re.findall(r'^#print axioms (BES\.\S+)',src('CheckTarget'),re.M)
    require(set(scope)<=set(targets),'missing target')
    trees={s:reach(refs,s) for s in scope}
    required={'BES.Greedy.matching','BES.Construct.profitable','BES.Construct.packAll',
      'BES.Construct.construct','BES.Construct.pruneBound','BES.Six.theorem62',
      'BES.Block.lemma82','BES.Eight.theorem81','BES.Ten.lemma111','BES.Nine.theorem91'}
    for root in [head,paper,verified]:
        require(required<=trees[root].keys(),f'missing genuine dependencies of {root}: {required-trees[root].keys()}')
        require('BES.Obstruction.naiveFails' not in trees[root],'counterexample is only a test')
    require({'BES.lower11','BES.upper11','BES.Rec.satisfies','BES.Rec.unique'}<=trees[head].keys(),'missing direct route')
    require('BES.Construct.mainInputs' in trees['BES.Construct.throughAssembly'],'second route')
    alt_required={'BES.Revision.divisionFreeF','BES.Revision.divisionFreeA','BES.Revision.markedBijection',
      'BES.Revision.SixCase.via63','BES.Revision.Eighteen.restore18','BES.Revision.Eighteen.matching','BES.Revision.Eighteen.elevenHits','BES.Revision.Restore.lemma63','BES.Revision.Restore.theorem91Via63',
      'BES.Revision.Sampling.connectedCount',
      'BES.Revision.Sampling.componentFormula',
      'BES.Revision.Sampling.connectedOfMany',
      'BES.Revision.Sampling.eachShares',
      'BES.Revision.Sampling.exactTransversals',
      'BES.Revision.Sampling.bankSize',
      'BES.Revision.Sampling.supportCount',
      'BES.Revision.Sampling.allSizes',
      'BES.Revision.Sampling.selectParameters',
      'BES.Revision.Sampling.profitableOutcome',
      'BES.Revision.Sampling.sharpCopies',
      'BES.Revision.Sampling.inside',
      'BES.Revision.Sampling.analyze',
      'BES.Revision.Sampling.valid',
      'BES.Revision.Sampling.liftWith',
      'BES.Revision.Sampling.lift32',
      'BES.Revision.Sampling.dense',
      'BES.Revision.Sampling.packing',
      'BES.Revision.Return.casesI',
      'BES.Revision.Return.casesII',
      'BES.Revision.Return.sixBudgetI',
      'BES.Revision.Return.fewBound',
      'BES.Revision.RowOne.packingSlack',
      'BES.Revision.RowOne.restoredWithSlack',
      'BES.Revision.RowOne.extendSix',
      'BES.Revision.revisedLower',
      'BES.Revision.revisedLimit',
      'BES.Construct.packCovered',
      'BES.Construct.construct',
      'BES.Construct.pruneBound',
      'BES.Revision.revisedUpper',
      'BES.Greedy.matching','BES.Revision.Sparse.lemma111','BES.Revision.RowOne.theorem81','BES.theorem51',
      'BES.Revision.RowOne.integer71','BES.Revision.Sparse.exactTotal','BES.Revision.Sparse.perPrimary',
      'BES.Revision.Sparse.gainVia83','BES.Revision.Sparse.satisfies83','BES.Revision.Sparse.noFiveOnEither',
      'BES.Revision.Return.fourBudgetI','BES.Revision.Return.fourBudgetII','BES.Revision.Return.sixBudget',
      'BES.Revision.Return.lemma83II','BES.Revision.Return.restrictions','BES.Revision.Return.noPairedTransfer',
      'BES.Revision.Blocks.fourBlock','BES.Revision.Blocks.sixBlock','BES.Revision.Blocks.threeContacts',
      'BES.Revision.Paths.simpleFive','BES.Revision.Paths.noOverlap','BES.Revision.Paths.endpoints',
      'BES.Revision.Cost.fourI','BES.Revision.Cost.fourII','BES.Revision.RowOne.gainOf','BES.Revision.Subsums.localBound','BES.Revision.Subsums.eleven'}
    require(alt_required<=trees[alt].keys(),f'missing alternate dependencies: {alt_required-trees[alt].keys()}')
    require(not {'BES.theorem11Standalone','BES.lower11','BES.Construct.profitable','BES.Construct.profitableCopies',
      'BES.Construct.packAll','BES.Eight.bBudget','BES.Nine.theorem91','BES.upper11','BES.Construct.maxAdmissible',
      'BES.Ten.lemma111','BES.Eight.theorem81','BES.Ten.gain','BES.Six.theorem62','BES.Ten.budgetA','BES.Ten.budgetB','BES.Eight.aBudget','BES.Ten.Model.total','BES.Nine.local94'} & trees[alt].keys(),'alternate proof folded back into old route')
    for root in [head,paper,verified,alt]:
        require(not any(a[c][0].startswith("Template") for c in trees[root]),f'supplement used by {root}')
    req_sup={'BES.Templates.'+n for n in 'rounding gap unboundedSize supremum allDensities allParameters criterion scale combine strict51 closedShadow strict62 strict18 strictCore strictRestore oddValue oddStrict sizeTwo sizeThree sizeFour sizeSix sizeCriterion'.split()}
    req_sup |= {'BES.Construct.exactPayment','BES.Revision.Restore.overlapBound','BES.Revision.Sampling.liftWith'}
    require(req_sup<=trees[tmpl].keys(),f'missing supplement dependencies: {req_sup-trees[tmpl].keys()}')
    print('No dependency on the supplement in either proof of the main theorem.')
    tsv(out/'templates.tsv',['declaration','module','kind','predecessor_in_shortest_path'],
        ((c,a[c][0],a[c][1],trees[tmpl][c] or '') for c in sorted(trees[tmpl])))
    tsv(out/'alternative.tsv',['declaration','module','kind','predecessor_in_shortest_path'],
        ((c,a[c][0],a[c][1],trees[alt][c] or '') for c in sorted(trees[alt])))
    tsv(out/'closure.tsv',['root','project_constants','modules','axioms'],
       ((s,len(v),len({a[c][0] for c in v}),a[s][3]) for s,v in trees.items()))
    tsv(out/'paths.tsv',['root','dependency','steps','one_shortest_dependency_path'],
       ((s,t,len(p)-1,' -> '.join(p)) for s,v in trees.items() for t in targets if t!=s and t in v for p in [trace(v,t)]))
    tsv(out/'main.tsv',['declaration','module','kind','predecessor_in_shortest_path'],
        ((c,a[c][0],a[c][1],trees[head][c] or '') for c in sorted(trees[head])))
    counts=Counter(v[1] for v in a.values())
    info=dict(modules=len(ms),generated_duplicates=len(dup),declarations=len(a),kinds=dict(counts),named=len(named),
        source_theorems=sum(k in ('theorem','lemma') for _,k,_,_ in named),
        references=sum(map(len,refs.values())),checked_prints=checked,target_prints=len(targets)+2,
        statement_constants=len(used),statement_project_constants=len(used & a.keys()),
        alternative_statement_constants=len(alternate),alternative_project_constants=len(alternate & a.keys()),
        alternative_constants=len(trees[alt]),alternative_modules=len({a[c][0] for c in trees[alt]}),
        template_constants=len(trees[tmpl]),template_modules=len({a[c][0] for c in trees[tmpl]}),
        template_axioms=a[tmpl][3].split(','),template_dependencies_of_main=0,
        alternative_axioms=a[alt][3].split(','),compiler_helpers=sorted(unsafe),main_constants=len(trees[head]),
        main_modules=len({a[c][0] for c in trees[head]}),main_axioms=a[head][3].split(','))
    (out/'summary.json').write_text(json.dumps(info,indent=2,ensure_ascii=False)+'\n')
    print(json.dumps(info,ensure_ascii=False))
    print('PASS: all imported project declarations, printed axiom lists and critical proof paths checked.')

def exported(out,export):
    # leanexport 3.1.0 is JSON Lines. Inspect every name and declaration record,
    # skipping expression records to keep memory consumption bounded.
    names={0:''}; axs=set(); thms=set(); defs=0; ind=0; version=None
    wanted=set((out/'theorems.txt').read_text().splitlines())
    with export.open('rb') as handle:
        for raw in handle:
            if not raw.startswith((b'{"in":',b'{"thm":',b'{"def":',b'{"axiom":',b'{"inductive":',b'{"meta":',b'{"opaque":')):
                continue
            row=json.loads(raw)
            if 'in' in row:
                data=row['str'] if 'str' in row else row['num']
                part=data['str'] if 'str' in data else str(data['i'])
                pre=names[data['pre']]
                names[row['in']]=pre+'.'+part if pre else part
            elif 'thm' in row:
                require('value' in row['thm'], 'theorem without proof')
                thms.add(names[row['thm']['name']])
            elif 'axiom' in row:
                v=row['axiom']
                require(not v['isUnsafe'],'unsafe exported axiom')
                axs.add(names[v['name']])
            elif 'def' in row:
                v=row['def']
                require(v['safety']=='safe', f"unsafe exported definition {names[v['name']]}")
                defs+=1
            elif 'opaque' in row:
                v=row['opaque']
                require(not v['isUnsafe'],f"unsafe opaque definition {names[v['name']]}")
            elif 'inductive' in row:ind+=1
            elif 'meta' in row:version=row['meta']
    require(version is not None and version['lean']['version']=='4.36.0','unrecognized exporter header')
    require(axs==allowed, f'Export contains unexpected axioms: {axs}')
    require(wanted<=thms,'missing theorem(s): '+', '.join(sorted(wanted-thms)[:20]))
    stats=dict(exporter=version,bytes=export.stat().st_size,sha256=sha(export),project_roots=len(wanted),
               exported_theorems=len(thms),exported_defs=defs,inductive_groups=ind,axioms=sorted(axs))
    (out/'export.json').write_text(json.dumps(stats,indent=2,ensure_ascii=False)+'\n')
    print(json.dumps(stats,ensure_ascii=False))
    print('PASS: every named project theorem occurs as a theorem with its proof in the export. Exported axioms match the whitelist.')

if __name__=='__main__':
    command=sys.argv[1]
    dest=Path(sys.argv[2])
    dest.mkdir(parents=True,exist_ok=True)
    if command=='export': exported(dest,Path(sys.argv[3]))
    else: {'prepare':prepare,'versions':versions,'collect':collect}[command](dest)
