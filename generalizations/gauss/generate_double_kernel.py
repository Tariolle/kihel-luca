#!/usr/bin/env python3
"""Materialize Init-only double-factorial shards from the exact standard sources."""
import argparse,pathlib,re
ap=argparse.ArgumentParser()
ap.add_argument('source',type=pathlib.Path)
ap.add_argument('out',type=pathlib.Path)
ap.add_argument('--first',type=int,default=0,help='zero-based first 64-block shard')
ap.add_argument('--stop',type=int,help='exclusive shard bound, default all')
ap.add_argument('--aggregate',default='All')
a=ap.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
old='GaussDoubleGenerated'
new='GaussDoubleKernelGenerated'
p=a.source/old
q=a.out/new
q.mkdir(exist_ok=True)
head=(a.source/(old+'.lean')).read_text()
defs='\n'.join(re.search(r'^def '+n+r' .*$',head,re.M)[0] for n in ('qs','primes','bits','offsets','radix')).replace('ℕ','Nat')
(a.out/(new+'.lean')).write_text(f'''module
public import GaussKernelDouble

@[expose] public section
set_option autoImplicit false
namespace {new}
open KihelGauss.KernelOdd (PrimeSet)
{defs}
end {new}
''')
rows=sorted(p.glob('B[0-9]*.lean'))
assert 0<=a.first<len(rows) and (a.stop is None or a.first<a.stop<=len(rows))
rows=rows[a.first:a.stop]
spans=[]
for f in rows:
    text=f.read_text().replace(old,new).replace('open KihelGauss.DoubleSieve','open KihelGauss.KernelDouble')
    pat=r'(private theorem row\d+ : )Verified primes (\d+) (\d+) (\d+) (\d+) :=\n  Verified.sparseChunk \(w:=(0x[0-9a-f]+)\) \(len:=(\d+)\) \(radix:=radix\) primes_valid bits_ok offsets_ok \(by decide \+kernel\) \(by decide \+kernel\)'
    def replace(m):
        pre,s,e,x,y,w,k=m.groups()
        assert int(e)==int(s)+int(k)
        return f'{pre}Checked primes offsets radix {s} {e} {x} {y} :=\n  Checked.chunk {s} {k} {x} {y} {w} (by decide +kernel) (by decide +kernel)'
    text,count=re.subn(pat,replace,text)
    assert 0<count<=64
    ai=re.search(r'^theorem '+f.stem+r' : Verified primes (\d+) (\d+) (\d+) (\d+) :=$',text,re.M)
    assert ai, f
    spans.append((f.stem,*ai.groups()))
    text=text.replace('Verified primes','Checked primes offsets radix').replace('Verified.join','Checked.join')
    assert 'Verified' not in text
    (q/f.name).write_text(text)
assert all(a[2]==b[1] and a[4]==b[3] for a,b in zip(spans,spans[1:]))

def join(names,op):
    if len(names)==1:return names[0]
    h=len(names)//2
    return f'({op} {join(names[:h],op)} {join(names[h:],op)})'
imports='\n'.join(f'public import {new}.{n[0]}' for n in spans)
_,s,_,x,_=spans[0]
_,_,e,_,y=spans[-1]
agg=a.aggregate[0].lower()+a.aggregate[1:]+'Blocks'
(q/(a.aggregate+'.lean')).write_text(f'''module
{imports}

@[expose] public section
namespace {new}
open KihelGauss.KernelDouble
theorem {agg} : Checked primes offsets radix {s} {e} {x} {y} :=
  {join([ar[0] for ar in spans],"Checked.join")}
#print axioms {agg}
end {new}
''')
(q/('Compatibility'+a.aggregate+'.lean')).write_text(f'''module
public import {new}.{a.aggregate}
public import {old}
public import GaussKernelDoubleSound

@[expose] public section
namespace {new}
open KihelGauss

private theorem eqPrimes : primes=KernelOdd.ofSet {old}.primes := rfl
private theorem eqOffsets : offsets={old}.offsets := rfl
private theorem eqRadix : radix={old}.radix := rfl

theorem checkedBlocks : DoubleSieve.Verified {old}.primes {s} {e} {x} {y} := by
  have h := {agg}
  rw [eqPrimes,eqOffsets,eqRadix] at h
  exact h.to_math {old}.primes_valid {old}.bits_ok {old}.offsets_ok
#print axioms checkedBlocks
end {new}
''')
print(f'{len(rows)} shards; range m∈[{s},{e}); first {rows[0].stem}; last {rows[-1].stem}')
