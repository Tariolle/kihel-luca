module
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

theorem allBlocks : DoubleSieve.Verified primes 0 125000000 1 591718064616563806584803053818240232788161495763719859406580390259815852899138920898799743138778071883323285591165763156236935888347012280245338808991022880463967661520038852788754986503516800062272517243250339 := by
  have hm := GaussDoubleKernelGenerated.middleBlocks
  have ht := GaussDoubleKernelGenerated.tailBlocks
  rw [eqPrimes,eqOffsets,eqRadix] at hm ht
  exact KernelDouble.joinThree primes_valid bits_ok offsets_ok prefix192 hm ht

#print axioms allBlocks
end GaussDoubleAssembled
