#!/usr/bin/env python3
"""Materialize the isolated Init-only Gauss kernel checker.
The proof of equivalence lives in GaussKernelOddSound.lean, not in this script.
"""
from pathlib import Path
import math,re

src={i:Path(i+'.lean').read_text() for i in ('GaussOddSieve','GaussOddFast','GaussOddKept')}
def decl(f,n):
    t=re.search(r'^(?:def |inductive )'+n+r'\b.*?(?=\n\s*\n|\Z)',src[f],re.M|re.S)
    assert t,(f,n)
    return t[0].replace('ℕ','Nat').replace('l.dedup.filter','(dedupLast l).filter')+'\n'
pa=re.search(r'^def pa : ℕ := (\d+)$',Path('GaussSmallPrime.lean').read_text(),re.M)[1]
small=sum(1<<p for p in range(2,1001) if all(p%d!=0 for d in range(2,math.isqrt(p)+1)))
h='''module

/- Init-only finite checker. No imports of Mathlib or the analytic argument. -/
public import Init

@[expose] public section
set_option autoImplicit false
namespace KihelGauss.KernelOdd
structure PrimeSet where
  modulus : Nat
  pick : Nat → Nat
  count : Nat

def dedupLast : List Nat → List Nat
  | [] => []
  | p::l => if l.contains p then dedupLast l else p::dedupLast l
'''
h+=f'''
def smallPrimeBits : Nat := {hex(small)}
def pa : Nat := {pa}
def checkedPrime (p : Nat) : Bool :=
  if p≤1000 then smallPrimeBits.testBit p else decide (p<1000000) && (p.gcd pa==1)

def advance (M : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k+1, n, x => advance M k (n+1) (x*(n+1)%M)

def readAt (M stride : Nat) (read : Nat → Nat) (i : Nat) : Nat :=
  advance M (i%stride) (stride*(i/stride)) (read (i/stride))
'''
for f,names in [('GaussOddSieve','decode subsets oddSupport'),('GaussOddFast','powFuel powQuick productQuick subsetQuick'),('GaussOddKept','residue8 keepBasic timeKeep keep scanKept testKept scanKeptRows Kept')]:
    for n in names.split():h+='\n'+decl(f,n)
h+='\nend KihelGauss.KernelOdd\n'
Path('GaussKernelOdd.lean').write_text(h)
