module
public import GaussFastJump
public import GaussDoubleKernelGenerated
import GaussPrimeWitness
import Mathlib.Tactic.IntervalCases
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussDoubleGenerated
open KihelGauss.DoubleSieve
private theorem p2 : Nat.Prime 2 := by decide +kernel
private theorem p23 : Nat.Prime 23 := by decide +kernel
private theorem p3 : Nat.Prime 3 := by decide +kernel
private theorem p5 : Nat.Prime 5 := by decide +kernel
private theorem p17 : Nat.Prime 17 := by decide +kernel
private theorem p1021 : Nat.Prime 1021 := by
  refine KihelGauss.PrimeWitness.prove 1021 10 [2, 2, 3, 5, 17] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5 | exact p17
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p13 : Nat.Prime 13 := by decide +kernel
private theorem p443 : Nat.Prime 443 := by
  refine KihelGauss.PrimeWitness.prove 443 2 [2, 13, 17] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p13 | exact p17
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p887 : Nat.Prime 887 := by
  refine KihelGauss.PrimeWitness.prove 887 5 [2, 443] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    all_goals first | exact p2 | exact p443
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> decide +kernel
private theorem p5323 : Nat.Prime 5323 := by
  refine KihelGauss.PrimeWitness.prove 5323 5 [2, 3, 887] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p887
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p250000019 : Nat.Prime 250000019 := by
  refine KihelGauss.PrimeWitness.prove 250000019 2 [2, 23, 1021, 5323] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p23 | exact p1021 | exact p5323
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p11 : Nat.Prime 11 := by decide +kernel
private theorem p7 : Nat.Prime 7 := by decide +kernel
private theorem p337 : Nat.Prime 337 := by
  refine KihelGauss.PrimeWitness.prove 337 10 [2, 2, 2, 2, 3, 7] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p7
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p3371 : Nat.Prime 3371 := by
  refine KihelGauss.PrimeWitness.prove 3371 2 [2, 5, 337] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p337
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p250000103 : Nat.Prime 250000103 := by
  refine KihelGauss.PrimeWitness.prove 250000103 5 [2, 11, 3371, 3371] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p11 | exact p3371
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p31 : Nat.Prime 31 := by decide +kernel
private theorem p1489 : Nat.Prime 1489 := by
  refine KihelGauss.PrimeWitness.prove 1489 14 [2, 2, 2, 2, 3, 31] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p31
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p137 : Nat.Prime 137 := by
  refine KihelGauss.PrimeWitness.prove 137 3 [2, 2, 2, 17] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p17
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p823 : Nat.Prime 823 := by
  refine KihelGauss.PrimeWitness.prove 823 3 [2, 3, 137] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p137
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p27983 : Nat.Prime 27983 := by
  refine KihelGauss.PrimeWitness.prove 27983 5 [2, 17, 823] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p17 | exact p823
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p250000123 : Nat.Prime 250000123 := by
  refine KihelGauss.PrimeWitness.prove 250000123 2 [2, 3, 1489, 27983] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p1489 | exact p27983
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p19 : Nat.Prime 19 := by decide +kernel
private theorem p131 : Nat.Prime 131 := by
  refine KihelGauss.PrimeWitness.prove 131 2 [2, 5, 13] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p13
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p50221 : Nat.Prime 50221 := by
  refine KihelGauss.PrimeWitness.prove 50221 13 [2, 2, 3, 3, 3, 3, 5, 31] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5 | exact p31
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000139 : Nat.Prime 250000139 := by
  refine KihelGauss.PrimeWitness.prove 250000139 2 [2, 19, 131, 50221] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p19 | exact p131 | exact p50221
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p271 : Nat.Prime 271 := by
  refine KihelGauss.PrimeWitness.prove 271 6 [2, 3, 3, 3, 5] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p41 : Nat.Prime 41 := by decide +kernel
private theorem p92251 : Nat.Prime 92251 := by
  refine KihelGauss.PrimeWitness.prove 92251 2 [2, 3, 3, 5, 5, 5, 41] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5 | exact p41
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000211 : Nat.Prime 250000211 := by
  refine KihelGauss.PrimeWitness.prove 250000211 6 [2, 5, 271, 92251] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p271 | exact p92251
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p29 : Nat.Prime 29 := by decide +kernel
private theorem p401 : Nat.Prime 401 := by
  refine KihelGauss.PrimeWitness.prove 401 3 [2, 2, 2, 2, 5, 5] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p199 : Nat.Prime 199 := by
  refine KihelGauss.PrimeWitness.prove 199 3 [2, 3, 3, 11] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p11
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p3583 : Nat.Prime 3583 := by
  refine KihelGauss.PrimeWitness.prove 3583 3 [2, 3, 3, 199] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p199
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000243 : Nat.Prime 250000243 := by
  refine KihelGauss.PrimeWitness.prove 250000243 3 [2, 3, 29, 401, 3583] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p29 | exact p401 | exact p3583
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p53 : Nat.Prime 53 := by
  refine KihelGauss.PrimeWitness.prove 53 2 [2, 2, 13] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p13
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p883 : Nat.Prime 883 := by
  refine KihelGauss.PrimeWitness.prove 883 2 [2, 3, 3, 7, 7] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p7
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p89 : Nat.Prime 89 := by
  refine KihelGauss.PrimeWitness.prove 89 3 [2, 2, 2, 11] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p11
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p2671 : Nat.Prime 2671 := by
  refine KihelGauss.PrimeWitness.prove 2671 7 [2, 3, 5, 89] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5 | exact p89
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000259 : Nat.Prime 250000259 := by
  refine KihelGauss.PrimeWitness.prove 250000259 2 [2, 53, 883, 2671] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p53 | exact p883 | exact p2671
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p48733 : Nat.Prime 48733 := by
  refine KihelGauss.PrimeWitness.prove 48733 2 [2, 2, 3, 31, 131] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p31 | exact p131
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000291 : Nat.Prime 250000291 := by
  refine KihelGauss.PrimeWitness.prove 250000291 7 [2, 3, 3, 3, 5, 19, 48733] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5 | exact p19 | exact p48733
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p113 : Nat.Prime 113 := by
  refine KihelGauss.PrimeWitness.prove 113 3 [2, 2, 2, 2, 7] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p7
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p1013 : Nat.Prime 1013 := by
  refine KihelGauss.PrimeWitness.prove 1013 3 [2, 2, 11, 23] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p11 | exact p23
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p5952389 : Nat.Prime 5952389 := by
  refine KihelGauss.PrimeWitness.prove 5952389 2 [2, 2, 13, 113, 1013] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p13 | exact p113 | exact p1013
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000339 : Nat.Prime 250000339 := by
  refine KihelGauss.PrimeWitness.prove 250000339 2 [2, 3, 7, 5952389] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p7 | exact p5952389
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p43 : Nat.Prime 43 := by decide +kernel
private theorem p331 : Nat.Prime 331 := by
  refine KihelGauss.PrimeWitness.prove 331 3 [2, 3, 5, 11] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5 | exact p11
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p1987 : Nat.Prime 1987 := by
  refine KihelGauss.PrimeWitness.prove 1987 2 [2, 3, 331] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p331
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p250000367 : Nat.Prime 250000367 := by
  refine KihelGauss.PrimeWitness.prove 250000367 5 [2, 7, 11, 19, 43, 1987] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p7 | exact p11 | exact p19 | exact p43 | exact p1987
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p751 : Nat.Prime 751 := by
  refine KihelGauss.PrimeWitness.prove 751 3 [2, 3, 5, 5, 5] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p73 : Nat.Prime 73 := by
  refine KihelGauss.PrimeWitness.prove 73 5 [2, 2, 2, 3, 3] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p33289 : Nat.Prime 33289 := by
  refine KihelGauss.PrimeWitness.prove 33289 29 [2, 2, 2, 3, 19, 73] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p19 | exact p73
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000391 : Nat.Prime 250000391 := by
  refine KihelGauss.PrimeWitness.prove 250000391 7 [2, 5, 751, 33289] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p751 | exact p33289
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p181 : Nat.Prime 181 := by
  refine KihelGauss.PrimeWitness.prove 181 2 [2, 2, 3, 3, 5] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p230203 : Nat.Prime 230203 := by
  refine KihelGauss.PrimeWitness.prove 230203 2 [2, 3, 3, 3, 3, 7, 7, 29] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p7 | exact p29
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000459 : Nat.Prime 250000459 := by
  refine KihelGauss.PrimeWitness.prove 250000459 3 [2, 3, 181, 230203] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p181 | exact p230203
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p1033 : Nat.Prime 1033 := by
  refine KihelGauss.PrimeWitness.prove 1033 5 [2, 2, 2, 3, 43] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p43
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p37 : Nat.Prime 37 := by decide +kernel
private theorem p593 : Nat.Prime 593 := by
  refine KihelGauss.PrimeWitness.prove 593 3 [2, 2, 2, 2, 37] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p37
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p3559 : Nat.Prime 3559 := by
  refine KihelGauss.PrimeWitness.prove 3559 3 [2, 3, 593] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p593
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p121007 : Nat.Prime 121007 := by
  refine KihelGauss.PrimeWitness.prove 121007 5 [2, 17, 3559] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p17 | exact p3559
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p250000463 : Nat.Prime 250000463 := by
  refine KihelGauss.PrimeWitness.prove 250000463 5 [2, 1033, 121007] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p1033 | exact p121007
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p251 : Nat.Prime 251 := by
  refine KihelGauss.PrimeWitness.prove 251 6 [2, 5, 5, 5] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p8737 : Nat.Prime 8737 := by
  refine KihelGauss.PrimeWitness.prove 8737 5 [2, 2, 2, 2, 2, 3, 7, 13] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p7 | exact p13
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000519 : Nat.Prime 250000519 := by
  refine KihelGauss.PrimeWitness.prove 250000519 3 [2, 3, 19, 251, 8737] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p19 | exact p251 | exact p8737
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p79 : Nat.Prime 79 := by
  refine KihelGauss.PrimeWitness.prove 79 3 [2, 3, 13] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p13
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p1601 : Nat.Prime 1601 := by
  refine KihelGauss.PrimeWitness.prove 1601 3 [2, 2, 2, 2, 2, 2, 5, 5] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p3203 : Nat.Prime 3203 := by
  refine KihelGauss.PrimeWitness.prove 3203 2 [2, 1601] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    all_goals first | exact p2 | exact p1601
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> decide +kernel
private theorem p125000279 : Nat.Prime 125000279 := by
  refine KihelGauss.PrimeWitness.prove 125000279 17 [2, 13, 19, 79, 3203] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p13 | exact p19 | exact p79 | exact p3203
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000559 : Nat.Prime 250000559 := by
  refine KihelGauss.PrimeWitness.prove 250000559 7 [2, 125000279] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    all_goals first | exact p2 | exact p125000279
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> decide +kernel
private theorem p1069 : Nat.Prime 1069 := by
  refine KihelGauss.PrimeWitness.prove 1069 6 [2, 2, 3, 89] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p89
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p4032269 : Nat.Prime 4032269 := by
  refine KihelGauss.PrimeWitness.prove 4032269 2 [2, 2, 23, 41, 1069] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p23 | exact p41 | exact p1069
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000679 : Nat.Prime 250000679 := by
  refine KihelGauss.PrimeWitness.prove 250000679 11 [2, 31, 4032269] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p31 | exact p4032269
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p107 : Nat.Prime 107 := by
  refine KihelGauss.PrimeWitness.prove 107 2 [2, 53] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    all_goals first | exact p2 | exact p53
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> decide +kernel
private theorem p13697 : Nat.Prime 13697 := by
  refine KihelGauss.PrimeWitness.prove 13697 3 [2, 2, 2, 2, 2, 2, 2, 107] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p107
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p82183 : Nat.Prime 82183 := by
  refine KihelGauss.PrimeWitness.prove 82183 21 [2, 3, 13697] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p13697
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p250000687 : Nat.Prime 250000687 := by
  refine KihelGauss.PrimeWitness.prove 250000687 3 [2, 3, 3, 13, 13, 82183] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p13 | exact p82183
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p191 : Nat.Prime 191 := by
  refine KihelGauss.PrimeWitness.prove 191 19 [2, 5, 19] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p19
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p383 : Nat.Prime 383 := by
  refine KihelGauss.PrimeWitness.prove 383 5 [2, 191] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    all_goals first | exact p2 | exact p191
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> decide +kernel
private theorem p193799 : Nat.Prime 193799 := by
  refine KihelGauss.PrimeWitness.prove 193799 7 [2, 11, 23, 383] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p11 | exact p23 | exact p383
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000711 : Nat.Prime 250000711 := by
  refine KihelGauss.PrimeWitness.prove 250000711 7 [2, 3, 5, 43, 193799] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5 | exact p43 | exact p193799
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p7541 : Nat.Prime 7541 := by
  refine KihelGauss.PrimeWitness.prove 7541 2 [2, 2, 5, 13, 29] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p13 | exact p29
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p241313 : Nat.Prime 241313 := by
  refine KihelGauss.PrimeWitness.prove 241313 3 [2, 2, 2, 2, 2, 7541] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p7541
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p482627 : Nat.Prime 482627 := by
  refine KihelGauss.PrimeWitness.prove 482627 2 [2, 241313] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    all_goals first | exact p2 | exact p241313
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> decide +kernel
private theorem p250000787 : Nat.Prime 250000787 := by
  refine KihelGauss.PrimeWitness.prove 250000787 5 [2, 7, 37, 482627] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p7 | exact p37 | exact p482627
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p277 : Nat.Prime 277 := by
  refine KihelGauss.PrimeWitness.prove 277 5 [2, 2, 3, 23] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p23
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p1327 : Nat.Prime 1327 := by
  refine KihelGauss.PrimeWitness.prove 1327 3 [2, 3, 13, 17] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p13 | exact p17
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p5309 : Nat.Prime 5309 := by
  refine KihelGauss.PrimeWitness.prove 5309 2 [2, 2, 1327] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p1327
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p250000811 : Nat.Prime 250000811 := by
  refine KihelGauss.PrimeWitness.prove 250000811 2 [2, 5, 17, 277, 5309] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p17 | exact p277 | exact p5309
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p59 : Nat.Prime 59 := by
  refine KihelGauss.PrimeWitness.prove 59 2 [2, 29] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    all_goals first | exact p2 | exact p29
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> decide +kernel
private theorem p211 : Nat.Prime 211 := by
  refine KihelGauss.PrimeWitness.prove 211 2 [2, 3, 5, 7] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5 | exact p7
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p239 : Nat.Prime 239 := by
  refine KihelGauss.PrimeWitness.prove 239 7 [2, 7, 17] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p7 | exact p17
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p3347 : Nat.Prime 3347 := by
  refine KihelGauss.PrimeWitness.prove 3347 2 [2, 7, 239] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p7 | exact p239
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p250000819 : Nat.Prime 250000819 := by
  refine KihelGauss.PrimeWitness.prove 250000819 3 [2, 3, 59, 211, 3347] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p59 | exact p211 | exact p3347
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p149 : Nat.Prime 149 := by
  refine KihelGauss.PrimeWitness.prove 149 2 [2, 2, 37] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p37
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p439 : Nat.Prime 439 := by
  refine KihelGauss.PrimeWitness.prove 439 15 [2, 3, 73] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p73
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p250000843 : Nat.Prime 250000843 := by
  refine KihelGauss.PrimeWitness.prove 250000843 2 [2, 3, 7, 7, 13, 149, 439] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p7 | exact p13 | exact p149 | exact p439
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p163 : Nat.Prime 163 := by
  refine KihelGauss.PrimeWitness.prove 163 2 [2, 3, 3, 3, 3] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p653 : Nat.Prime 653 := by
  refine KihelGauss.PrimeWitness.prove 653 2 [2, 2, 163] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p163
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p3919 : Nat.Prime 3919 := by
  refine KihelGauss.PrimeWitness.prove 3919 3 [2, 3, 653] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p653
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p13888937 : Nat.Prime 13888937 := by
  refine KihelGauss.PrimeWitness.prove 13888937 3 [2, 2, 2, 443, 3919] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p443 | exact p3919
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000867 : Nat.Prime 250000867 := by
  refine KihelGauss.PrimeWitness.prove 250000867 2 [2, 3, 3, 13888937] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p13888937
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p647 : Nat.Prime 647 := by
  refine KihelGauss.PrimeWitness.prove 647 5 [2, 17, 19] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p17 | exact p19
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p3571441 : Nat.Prime 3571441 := by
  refine KihelGauss.PrimeWitness.prove 3571441 7 [2, 2, 2, 2, 3, 5, 23, 647] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5 | exact p23 | exact p647
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000871 : Nat.Prime 250000871 := by
  refine KihelGauss.PrimeWitness.prove 250000871 7 [2, 5, 7, 3571441] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p7 | exact p3571441
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p233 : Nat.Prime 233 := by
  refine KihelGauss.PrimeWitness.prove 233 3 [2, 2, 2, 29] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p29
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p467 : Nat.Prime 467 := by
  refine KihelGauss.PrimeWitness.prove 467 2 [2, 233] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    all_goals first | exact p2 | exact p233
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> decide +kernel
private theorem p6373 : Nat.Prime 6373 := by
  refine KihelGauss.PrimeWitness.prove 6373 2 [2, 2, 3, 3, 3, 59] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p59
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p267667 : Nat.Prime 267667 := by
  refine KihelGauss.PrimeWitness.prove 267667 3 [2, 3, 7, 6373] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p7 | exact p6373
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p250000979 : Nat.Prime 250000979 := by
  refine KihelGauss.PrimeWitness.prove 250000979 2 [2, 467, 267667] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p467 | exact p267667
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel

def qs : List ℕ := [250000019, 250000103, 250000123, 250000139, 250000211, 250000243, 250000259, 250000291, 250000339, 250000367, 250000391, 250000459, 250000463, 250000519, 250000559, 250000679, 250000687, 250000711, 250000787, 250000811, 250000819, 250000843, 250000867, 250000871, 250000979]
def primes : PrimeSet := ⟨888222968235317111016448176820574067526843997243016480750971084458798799596775346673114393194026450110539808239376524740184826542807635101850808614920252790774815523999283252134571499645559909570343606179729923, GaussDoubleKernelGenerated.pickFast, 32⟩
def bits : ℕ := 0x8004000c0004000c0004800c0004000c0004000c0004000c0004800c0004000c8004000c0004000c8004800c0004000c0004000c0004000c0004800c0004000c0004000c0004000c0004800c0004000c0004000c0004000c0004800c0004000c0004000c0004000c8004800c0004000c0004000c0004000c0004800c0004000c8004000c0004000c0004800c0004000c0004000c0004000c0004800c0004000c8004000c0004000c8004800c0004000c0004000c0004000c0004800c0004000c0004000c0004000c0004800c0004000c0004000c0004000c0004800c0004000c0004000c0004000c8004800c0004000c0004000c0004000c0004800c0004000c
def offsets : List ℕ := [2, 3, 18, 34, 35, 47, 50, 66, 67, 82, 98, 99, 114, 130, 131, 146, 162, 163, 175, 178, 191, 194, 195, 210, 226, 227, 242, 258, 259, 274, 290, 291, 303, 306, 322, 323, 338, 354, 355, 370, 386, 387, 402, 418, 419, 431, 434, 450, 451, 466, 482, 483, 498, 514, 515, 530, 546, 547, 559, 562, 578, 579, 594, 610, 611, 626, 642, 643, 658, 674, 675, 687, 690, 703, 706, 707, 722, 738, 739, 754, 767, 770, 771, 786, 802, 803, 815, 818, 834, 835, 850, 866, 867, 882, 898, 899, 914, 930, 931, 943, 946, 962, 963, 978, 994, 995, 1010, 1023, 1026, 1027, 1042, 1058, 1059, 1071, 1074, 1090, 1091, 1106, 1122, 1123, 1138, 1154, 1155, 1170, 1186, 1187, 1199, 1202, 1215, 1218, 1219, 1234, 1250, 1251, 1266, 1282, 1283, 1298, 1314, 1315, 1327, 1330, 1346, 1347, 1362, 1378, 1379, 1394, 1410, 1411, 1426, 1442, 1443, 1455, 1458, 1474, 1475, 1490, 1506, 1507, 1522, 1538, 1539, 1554, 1570, 1571, 1583, 1586, 1602, 1603, 1618, 1634, 1635, 1650, 1666, 1667, 1682, 1698, 1699, 1711, 1714, 1727, 1730, 1731, 1746, 1762, 1763, 1778, 1791, 1794, 1795, 1810, 1826, 1827, 1839, 1842, 1858, 1859, 1874, 1890, 1891, 1906, 1922, 1923, 1938, 1954, 1955, 1967, 1970, 1986, 1987, 2002, 2018, 2019, 2034, 2047]
theorem offsets_ok : offsetCheck bits offsets=true := by decide +kernel
def radix : ℕ := 1099511627776
theorem bits_ok : bitCheck bits period 0 1=true := by decide +kernel
private def test (i : ℕ) : Bool := decide (primes.pick i%4=3 ∧ 2<primes.pick i ∧ primes.pick i ∣ primes.modulus)
private theorem test_all : (List.range primes.count).all test=true := by decide +kernel
theorem primes_valid : primes.Valid := by
  constructor
  intro i hi
  refine ⟨?_,of_decide_eq_true (List.all_eq_true.mp test_all i (List.mem_range.mpr hi))⟩
  change i<32 at hi
  interval_cases i
  · exact p250000019
  · exact p250000103
  · exact p250000123
  · exact p250000139
  · exact p250000211
  · exact p250000243
  · exact p250000259
  · exact p250000291
  · exact p250000339
  · exact p250000367
  · exact p250000391
  · exact p250000459
  · exact p250000463
  · exact p250000519
  · exact p250000559
  · exact p250000679
  · exact p250000687
  · exact p250000711
  · exact p250000787
  · exact p250000811
  · exact p250000819
  · exact p250000843
  · exact p250000867
  · exact p250000871
  · exact p250000979
  · exact p250000019
  · exact p250000019
  · exact p250000019
  · exact p250000019
  · exact p250000019
  · exact p250000019
  · exact p250000019
end GaussDoubleGenerated
