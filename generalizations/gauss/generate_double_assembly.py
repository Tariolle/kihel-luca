#!/usr/bin/env python3
"""Materialize the exact three-interval double-factorial proof assembly."""
import argparse,pathlib,re
p=argparse.ArgumentParser()
p.add_argument('prefix',type=pathlib.Path)
p.add_argument('middle',type=pathlib.Path)
p.add_argument('tail',type=pathlib.Path)
p.add_argument('out',type=pathlib.Path)
a=p.parse_args()
pre=re.search(r'^theorem prefix192 : Verified primes (\d+) (\d+) (\d+) (\d+) :=$',a.prefix.read_text(),re.M).groups()
mid=re.search(r'^theorem middleBlocks : Checked primes offsets radix (\d+) (\d+) (\d+) (\d+) :=$',a.middle.read_text(),re.M).groups()
tal=re.search(r'^theorem tailBlocks : Checked primes offsets radix (\d+) (\d+) (\d+) (\d+) :=$',a.tail.read_text(),re.M).groups()
assert (pre[0],pre[1],mid[0],mid[1],tal[0],tal[1],pre[2])==('0','50331648','50331648','104857600','104857600','125000000','1')
assert pre[3]==mid[2] and mid[3]==tal[2]
a.out.write_text(f'''module
public import GaussDoubleJoin
public import GaussDoubleGenerated.Prefix192
public import GaussDoubleKernelGenerated.Middle
public import GaussDoubleKernelGenerated.Tail

@[expose] public section
namespace GaussDoubleAssembled
open KihelGauss GaussDoubleGenerated
open scoped Nat

private theorem eqPrimes : GaussDoubleKernelGenerated.primes=KernelOdd.ofSet primes := rfl
private theorem eqOffsets : GaussDoubleKernelGenerated.offsets=offsets := rfl
private theorem eqRadix : GaussDoubleKernelGenerated.radix=radix := rfl

theorem allBlocks : DoubleSieve.Verified primes 0 125000000 1 {tal[3]} := by
  have hm := GaussDoubleKernelGenerated.middleBlocks
  have ht := GaussDoubleKernelGenerated.tailBlocks
  rw [eqPrimes,eqOffsets,eqRadix] at hm ht
  exact KernelDouble.joinThree primes_valid bits_ok offsets_ok prefix192 hm ht

#print axioms allBlocks
end GaussDoubleAssembled
''')
