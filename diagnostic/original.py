#!/usr/bin/env python3
"""Compare the revised proof tree to the original proof ZIP, without extracting it.

Optional. From the revised proof directory run
    python3 diagnostic/original.py /path/to/EvenBES-Lean4.zip
The original ZIP is not redistributed. No Lean installation is necessary.
"""
from pathlib import Path
import hashlib, sys, re, tomllib, zipfile

if not __debug__:
    raise RuntimeError('Use ordinary Python without -O.')
if len(sys.argv)!=2:
    raise SystemExit(__doc__)
orig = Path(sys.argv[1])
base = Path(__file__).resolve().parents[1]
with orig.open('rb') as f:
    fingerprint = hashlib.file_digest(f,'sha256').hexdigest()
if fingerprint != '2d4b9060648841af06522c5d60b929d01aa5a3475e6a83fa9a21a4e36e0ba9fd':
    raise ValueError('Expected the exact earlier proof ZIP. See THIRD_PARTY.md for input hashes.')
print('Earlier ZIP SHA-256',fingerprint)
with zipfile.ZipFile(orig) as archive:
    def read(name):
        return archive.read('EvenBES/'+name)
    def same(name):
        assert read(name)==(base/name).read_bytes(),name
    cfg=tomllib.loads(read('lakefile.toml').decode())
    new=tomllib.loads((base/'lakefile.toml').read_text(encoding='utf8'))
    for key in ('name','version','require'):
        assert cfg[key]==new[key]
    for key in ('lean_lib','defaultTargets'):
        assert len(cfg[key])==201 and len(new[key])==248
        assert cfg[key]==new[key][:201]
    for key in ('lean-toolchain','lake-manifest.json','Matching.zh.md'):
        same(key)
    print('Unchanged toolchain, dependency locks, original Lake targets and matching guide.')
    paths={s+'.lean' for s in cfg['defaultTargets']}
    expected={n:h for h,n in (x.split('  ') for x in (base/'baseline.sha256').read_text().splitlines())}
    assert len(paths)==201 and paths==expected.keys()
    for n in sorted(paths):
        assert hashlib.sha256(read(n)).hexdigest()==expected[n],n
        same(n)
    print('201 original proof modules byte-identical in the ZIP and the revision.')
    extra={Path(s).name for s in archive.namelist() if re.fullmatch(r'EvenBES/\w+\.lean',s)}-paths
    assert len(extra)==10
    edited={n for n in extra if read(n)!=(base/n).read_bytes()}
    assert edited=={'CheckTarget.lean','Inspect.lean'}
    print('Of 10 extra root-level Lean files, 8 unchanged. Updated:',*sorted(edited))
    assert {n+'.lean' for n in new['defaultTargets']}|extra=={p.name for p in base.glob('*.lean')}
    print('47 new target modules. INPUT COMPARISON PASS.')
