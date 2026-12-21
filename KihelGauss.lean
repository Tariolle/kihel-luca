module

/- Final imports are generated locally from checked certificates by the replay.
   This module is not a verified theorem until every imported shard has replayed. -/
public import GaussReducedAssembly
public import GaussDoubleAssembled
public import GaussOddGenerated.FactorAll
public import GaussOddKernelGenerated.Compatibility
public import GaussOddGenerated.EarlyAll
public import GaussOddGenerated.ThreeAll
public import Erdos398Pure
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KihelGauss
open scoped BigOperators Nat

private theorem finiteInputs : FiniteInputs :=
  finiteInputs_of_reduced_covers GaussDoubleAssembled.allBlocks (by decide +kernel)
    GaussOddGenerated.primes_valid GaussOddGenerated.factorialAt GaussOddGenerated.fac_correct
    GaussOddKernelGenerated.checkedKeptOdd GaussOddGenerated.earlyThree
    GaussOddGenerated.bandThree GaussOddGenerated.startEarly
    (fun n ↦ (_root_.erdos_398 n).mp)

/-- Complete Gauss factorial classification for positive n and a positive divisor d. -/
theorem classification (n d y : ℕ) (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n) :
    (∏ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k d), k) + 1 = y ^ 2 ↔
      (n = 4 ∧ d = 1 ∧ y = 5) ∨
      (n = 4 ∧ d = 2 ∧ y = 2) ∨
      (n = 4 ∧ d = 4 ∧ y = 2) ∨
      (n = 5 ∧ d = 1 ∧ y = 11) ∨
      (n = 5 ∧ d = 5 ∧ y = 5) ∨
      (n = 6 ∧ d = 2 ∧ y = 4) ∨
      (n = 7 ∧ d = 1 ∧ y = 71) :=
  classification_of_coverage finiteInputs n d y hn hd hdn

theorem brocard (n y : ℕ) (hn : 0<n) :
    n.factorial+1=y^2 ↔ (n=4 ∧ y=5) ∨ (n=5 ∧ y=11) ∨ (n=7 ∧ y=71) :=
  brocard_of_coverage finiteInputs n y hn

theorem kihel_luca_10 (n y : ℕ) (hn : 0<n) :
    (∏ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), k)+1=y^2 ↔
    (n=4 ∧ y=2) ∨ (n=5 ∧ y=5) :=
  kihel_luca_10_of_coverage finiteInputs n y hn

theorem odd_double_factorial (n y : ℕ) (hn : 0<n) (he : Even n) :
    (n-1)‼+1=y^2 ↔ (n=4 ∧ y=2) ∨ (n=6 ∧ y=4) :=
  odd_double_factorial_of_coverage finiteInputs n y hn he

#print axioms classification
#print axioms brocard
#print axioms kihel_luca_10
#print axioms odd_double_factorial
end KihelGauss
