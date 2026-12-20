#!/usr/bin/env python3
"""Archive a complete Gauss replay only after the independent Lean import passes."""
from pathlib import Path
import hashlib, re, zipfile

r=Path(__file__).resolve().parent
b=r/'.build'
logs=b/'check-axioms.log'
txt=logs.read_text()
allowed="[propext, Classical.choice, Quot.sound]"
names=['classification','brocard','kihel_luca_10','odd_double_factorial']
for n in names:
    assert f"'KihelGauss.{n}' depends on axioms: {allowed}" in txt,n
assert all(x not in txt for x in ('sorryAx','ofReduceBool','admit','error:'))
assert (b/'olean'/'KihelGauss.olean').stat().st_size>0
# The standalone VM-only partial is deliberately not in the final import graph.
lean_files=sorted(p for p in r.glob('*.lean') if p.name!='GaussHostSolved.lean')
files={p.name:p.read_bytes() for p in [*lean_files,*r.glob('*.cpp'),*r.glob('*.py'),
    r/'replay_local.sh',r/'proof.md',r/'profile.json',r/'profile-odd-5.json',
    r/'certificate.sha256',r/'vendor-matveev-LICENSE.txt']}
selected=[
 'check-axioms','GaussDoubleAssembled','KihelGauss','GaussOddSolved','GaussDoubleJoin',
 'GaussOddTight','GaussKernelOddSound','GaussKernelDoubleSound','double-prefix192-aggregate',
 'double-kernel-middle-compatibility','odd-kernel-compatibility','double-verify','odd-verify',
 'GaussReducedAssembly','GaussSpectral','GaussProfile','GaussDoubleLarge',
 'double-prefix192-replay','double-kernel-mid-final','odd-kernel-kept',
 'odd-early-three-replay','odd-three-full-replay','brocard-final-replay',
]
for k in selected:
    p=b/(k+'.log')
    if p.is_file():
        data=p.read_bytes()
        assert b'sorryAx' not in data and b'error:' not in data,k
        files['verification/'+k+'.log']=data
# Add split-host evidence only after every returned proof body was checked.
pc=b/'pc-tail-independent-replay-v2.log'
if pc.is_file():
    report=pc.read_text()
    shards=re.findall(r'^Kernel-rechecked GaussDoubleKernelGenerated\.B(\d+)$',report,re.M)
    assert len(shards)==77 and set(map(int,shards))==set(range(25600,30528,64)),shards
    tail=(b/'verified-pc-tail-v2'/'verified-axioms.log').read_text()
    assert tail.strip()=="'GaussDoubleKernelGenerated.tailBlocks' depends on axioms: [propext]",tail
    assert 'Returned proof bodies and exact tail statement verified.' in report
    files['verification/pc-tail-independent-replay.log']=report.encode()
    files['verification/pc-tail-axioms.log']=tail.encode()
for k,v in files.items():
    assert (b'/home/'+b'agent/') not in v and (b'lib'+b'file_') not in v,k
doc="""# Gauss factorials — checked Lean sources and replay

The exact theorem and its three named corollaries were imported independently
and checked by Lean v4.36.0. Their precise signatures and axiom lists are
in verification/check-axioms.log. The only reported axioms are propext,
Classical.choice and Quot.sound. No native reduction or supplemental axiom
is used. No public deposit or registration is implied by this archive.

The Kihel input commit is 927929b7a62949cc539679772aafe18cdd0842fc.
Use this archive under generalizations/gauss of that checkout.
The Brocard/spectral pin is 064826230832ae3fdbad50cc0b242df1a528839b.
Lean v4.36.0 compiler commit: 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
Mathlib pin: fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

To reproduce in a fresh directory, check out the Kihel input commit above,
extract this package into that checkout's `generalizations/gauss`, and run
`GAUSS_JOBS=2 bash replay_local.sh` with Elan, Python 3 and a C++17 compiler.
If needed first run `elan toolchain install leanprover/lean4:v4.36.0`.
This regenerates the exact finite certificate inputs and then compiles all Lean
shards, including the tail. It does not need artifacts from another machine.
An existing pinned dependency checkout may be selected with GAUSS_PALOMAR.
In the checked run, the VM built double lots 0–399 and independently
replayed the Lean proof bodies of lots 400–476 returned by a manual Windows
run, using freshly rebuilt trusted Init imports. It then rebuilt the tail
aggregate from source, assembled the full cover, and compiled the final
module and separate literal-check file in Lean on Linux. No Windows trust is
required. The complete proof can alternatively be regenerated on one host;
that all-in-one script is the component-by-component replay recipe.
Use a smaller GAUSS_JOBS on memory-constrained environments. Use
bash replay_local.sh analytic for the static steps only.
The optional LP search is not part of proof replay; all selected floor weights
are certified by Lean and the numerical inequalities are kernel-checked.

The two C++ inputs have reproducible hashes in certificate.sha256. The
guarded archive here does not contain binary proofs or raw certificate blobs.
This package concerns only the Gauss proof, not the separate divisors
mission and not a manuscript change. proof.md gives the
mathematical reduction and finite replay scope.
"""
files['README.md']=doc.encode()
files['proof.md']=files['proof.md'].decode().replace(
 'Les réductions générales et l’assemblage conditionnel sont vérifiés dans Lean. L’assemblage final reste à vérifier tant que les couvertures finies intégrales ne sont pas toutes compilées.',
 'Les réductions générales, toutes les couvertures finies et l’assemblage final ont été vérifiés dans Lean.').encode()
files['SHA256SUMS.txt']=''.join(f'{hashlib.sha256(v).hexdigest()}  {k}\n' for k,v in sorted(files.items())).encode()
zname=r/'Kihel-Gauss-Verified-Lean.zip'
with zipfile.ZipFile(zname,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for k,v in sorted(files.items()):
        member=zipfile.ZipInfo(k,date_time=(2026,12,19,0,0,0))
        member.compress_type=zipfile.ZIP_DEFLATED
        z.writestr(member,v,compresslevel=9)
with zipfile.ZipFile(zname) as z:assert z.testzip() is None
print(zname.name,zname.stat().st_size,hashlib.sha256(zname.read_bytes()).hexdigest())
