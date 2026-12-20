#!/usr/bin/env python3
"""Materialize Init-only Gauss finite shards plus the one semantic bridge.
Both arguments are lane-local generated-source directories. No proof inputs
are synthesized here: the row data and factorial tables are copied verbatim.
"""
import argparse,pathlib,re
ap=argparse.ArgumentParser()
ap.add_argument('source',type=pathlib.Path)
ap.add_argument('out',type=pathlib.Path)
a=ap.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
old='GaussOddGenerated'
new='GaussOddKernelGenerated'
p=a.source/old
q=a.out/new
q.mkdir(exist_ok=True)
header=(a.source/(old+'.lean')).read_text()
qdefs=re.search(r'^def qs.*\ndef primes.*\ndef stride.*$',header,re.M)[0].replace('ℕ','Nat')
(a.out/(new+'.lean')).write_text(f'''module
public import GaussKernelOdd

@[expose] public section
set_option autoImplicit false
namespace {new}
open KihelGauss.KernelOdd
{qdefs}
end {new}
''')
for f in [*sorted(p.glob('S[0-9]*.lean')),p/'Snapshot.lean',*sorted(p.glob('K[0-9]*.lean')),p/'KeptAll.lean']:
    text=f.read_text().replace(old,new).replace('ℕ','Nat')
    text=text.replace('Kihel.Certificate.Fac.readAt','KihelGauss.KernelOdd.readAt')
    text=text.replace('public import GaussOddKept\n','').replace('open KihelGauss.OddSieve','open KihelGauss.KernelOdd')
    (q/f.name).write_text(text)
(q/'Compatibility.lean').write_text(f'''module
public import {new}.KeptAll
public import {old}.Snapshot
public import GaussKernelOddSound

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace {new}
open KihelGauss

private theorem eqPrimes : primes=KernelOdd.ofSet {old}.primes := rfl
private theorem eqSnapshot : snapshot={old}.snapshot := rfl

private theorem eqFactorial : factorialAt={old}.factorialAt := by
  funext i
  rw [factorialAt,{old}.factorialAt,KernelOdd.readAt_eq,eqSnapshot,eqPrimes]
  rfl

theorem checkedKeptOdd : OddSieve.Kept {old}.primes {old}.factorialAt 1 350000 := by
  have h := keptOdd
  rw [eqPrimes,eqFactorial] at h
  exact h.to_math

#print axioms checkedKeptOdd
end {new}
''')
print('Copied',len(list(q.glob('S[0-9]*.lean'))),'data shards and',len(list(q.glob('K[0-9]*.lean'))),'pure certificate shards.')
