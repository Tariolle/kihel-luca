module
public import GaussOddKernelGenerated.KeptAll
public import GaussOddGenerated.Snapshot
public import GaussKernelOddSound

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddKernelGenerated
open KihelGauss

private theorem eqPrimes : primes=KernelOdd.ofSet GaussOddGenerated.primes := rfl
private theorem eqSnapshot : snapshot=GaussOddGenerated.snapshot := rfl

private theorem eqFactorial : factorialAt=GaussOddGenerated.factorialAt := by
  funext i
  rw [factorialAt,GaussOddGenerated.factorialAt,KernelOdd.readAt_eq,eqSnapshot,eqPrimes]
  rfl

theorem checkedKeptOdd : OddSieve.Kept GaussOddGenerated.primes GaussOddGenerated.factorialAt 1 350000 := by
  have h := keptOdd
  rw [eqPrimes,eqFactorial] at h
  exact h.to_math

#print axioms checkedKeptOdd
end GaussOddKernelGenerated
