module
public import GaussOddSieve
public import GaussThreeSieve
public import GaussPrimeWitness
public import Mathlib.Tactic.IntervalCases

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open KihelGauss.DoubleSieve
private theorem p2 : Nat.Prime 2 := by decide +kernel
private theorem p5 : Nat.Prime 5 := by decide +kernel
private theorem p19 : Nat.Prime 19 := by decide +kernel
private theorem p23 : Nat.Prime 23 := by decide +kernel
private theorem p7 : Nat.Prime 7 := by decide +kernel
private theorem p1373 : Nat.Prime 1373 := by
  refine KihelGauss.PrimeWitness.prove 1373 2 [2, 2, 7, 7, 7] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p7
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000011 : Nat.Prime 6000011 := by
  refine KihelGauss.PrimeWitness.prove 6000011 2 [2, 5, 19, 23, 1373] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p19 | exact p23 | exact p1373
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p41 : Nat.Prime 41 := by decide +kernel
private theorem p3 : Nat.Prime 3 := by decide +kernel
private theorem p13 : Nat.Prime 13 := by decide +kernel
private theorem p11 : Nat.Prime 11 := by decide +kernel
private theorem p67 : Nat.Prime 67 := by
  refine KihelGauss.PrimeWitness.prove 67 2 [2, 3, 11] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p11
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p10453 : Nat.Prime 10453 := by
  refine KihelGauss.PrimeWitness.prove 10453 5 [2, 2, 3, 13, 67] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p13 | exact p67
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000023 : Nat.Prime 6000023 := by
  refine KihelGauss.PrimeWitness.prove 6000023 5 [2, 7, 41, 10453] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p7 | exact p41 | exact p10453
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p47 : Nat.Prime 47 := by decide +kernel
private theorem p491 : Nat.Prime 491 := by
  refine KihelGauss.PrimeWitness.prove 491 2 [2, 5, 7, 7] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p7
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p230771 : Nat.Prime 230771 := by
  refine KihelGauss.PrimeWitness.prove 230771 2 [2, 5, 47, 491] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p47 | exact p491
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000047 : Nat.Prime 6000047 := by
  refine KihelGauss.PrimeWitness.prove 6000047 5 [2, 13, 230771] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p13 | exact p230771
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p4831 : Nat.Prime 4831 := by
  refine KihelGauss.PrimeWitness.prove 4831 3 [2, 3, 5, 7, 23] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5 | exact p7 | exact p23
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000103 : Nat.Prime 6000103 := by
  refine KihelGauss.PrimeWitness.prove 6000103 3 [2, 3, 3, 3, 23, 4831] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p23 | exact p4831
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p29 : Nat.Prime 29 := by decide +kernel
private theorem p193 : Nat.Prime 193 := by
  refine KihelGauss.PrimeWitness.prove 193 5 [2, 2, 2, 2, 2, 2, 3] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p44777 : Nat.Prime 44777 := by
  refine KihelGauss.PrimeWitness.prove 44777 3 [2, 2, 2, 29, 193] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p29 | exact p193
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000119 : Nat.Prime 6000119 := by
  refine KihelGauss.PrimeWitness.prove 6000119 11 [2, 67, 44777] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p67 | exact p44777
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p17 : Nat.Prime 17 := by decide +kernel
private theorem p2381 : Nat.Prime 2381 := by
  refine KihelGauss.PrimeWitness.prove 2381 3 [2, 2, 5, 7, 17] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p7 | exact p17
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p85717 : Nat.Prime 85717 := by
  refine KihelGauss.PrimeWitness.prove 85717 2 [2, 2, 3, 3, 2381] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p2381
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000191 : Nat.Prime 6000191 := by
  refine KihelGauss.PrimeWitness.prove 6000191 13 [2, 5, 7, 85717] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p7 | exact p85717
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p43 : Nat.Prime 43 := by decide +kernel
private theorem p947 : Nat.Prime 947 := by
  refine KihelGauss.PrimeWitness.prove 947 2 [2, 11, 43] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p11 | exact p43
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p1000033 : Nat.Prime 1000033 := by
  refine KihelGauss.PrimeWitness.prove 1000033 5 [2, 2, 2, 2, 2, 3, 11, 947] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p11 | exact p947
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000199 : Nat.Prime 6000199 := by
  refine KihelGauss.PrimeWitness.prove 6000199 3 [2, 3, 1000033] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p1000033
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p181 : Nat.Prime 181 := by
  refine KihelGauss.PrimeWitness.prove 181 2 [2, 2, 3, 3, 5] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p1087 : Nat.Prime 1087 := by
  refine KihelGauss.PrimeWitness.prove 1087 3 [2, 3, 181] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p181
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p200009 : Nat.Prime 200009 := by
  refine KihelGauss.PrimeWitness.prove 200009 3 [2, 2, 2, 23, 1087] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p23 | exact p1087
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000271 : Nat.Prime 6000271 := by
  refine KihelGauss.PrimeWitness.prove 6000271 3 [2, 3, 5, 200009] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5 | exact p200009
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p27779 : Nat.Prime 27779 := by
  refine KihelGauss.PrimeWitness.prove 27779 2 [2, 17, 19, 43] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p17 | exact p19 | exact p43
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p333349 : Nat.Prime 333349 := by
  refine KihelGauss.PrimeWitness.prove 333349 10 [2, 2, 3, 27779] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p27779
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000283 : Nat.Prime 6000283 := by
  refine KihelGauss.PrimeWitness.prove 6000283 3 [2, 3, 3, 333349] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p333349
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p37 : Nat.Prime 37 := by decide +kernel
private theorem p149 : Nat.Prime 149 := by
  refine KihelGauss.PrimeWitness.prove 149 2 [2, 2, 37] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p37
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p1789 : Nat.Prime 1789 := by
  refine KihelGauss.PrimeWitness.prove 1789 6 [2, 2, 3, 149] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p149
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000307 : Nat.Prime 6000307 := by
  refine KihelGauss.PrimeWitness.prove 6000307 12 [2, 3, 13, 43, 1789] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p13 | exact p43 | exact p1789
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
private theorem p89 : Nat.Prime 89 := by
  refine KihelGauss.PrimeWitness.prove 89 3 [2, 2, 2, 11] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p11
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p18869 : Nat.Prime 18869 := by
  refine KihelGauss.PrimeWitness.prove 18869 2 [2, 2, 53, 89] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p53 | exact p89
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000343 : Nat.Prime 6000343 := by
  refine KihelGauss.PrimeWitness.prove 6000343 3 [2, 3, 53, 18869] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p53 | exact p18869
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p83 : Nat.Prime 83 := by
  refine KihelGauss.PrimeWitness.prove 83 2 [2, 41] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    all_goals first | exact p2 | exact p41
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> decide +kernel
private theorem p251 : Nat.Prime 251 := by
  refine KihelGauss.PrimeWitness.prove 251 6 [2, 5, 5, 5] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p12049 : Nat.Prime 12049 := by
  refine KihelGauss.PrimeWitness.prove 12049 13 [2, 2, 2, 2, 3, 251] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p251
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000403 : Nat.Prime 6000403 := by
  refine KihelGauss.PrimeWitness.prove 6000403 3 [2, 3, 83, 12049] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p83 | exact p12049
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p31 : Nat.Prime 31 := by decide +kernel
private theorem p7937 : Nat.Prime 7937 := by
  refine KihelGauss.PrimeWitness.prove 7937 3 [2, 2, 2, 2, 2, 2, 2, 2, 31] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p31
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p111119 : Nat.Prime 111119 := by
  refine KihelGauss.PrimeWitness.prove 111119 7 [2, 7, 7937] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p7 | exact p7937
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p6000427 : Nat.Prime 6000427 := by
  refine KihelGauss.PrimeWitness.prove 6000427 11 [2, 3, 3, 3, 111119] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p111119
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p97 : Nat.Prime 97 := by
  refine KihelGauss.PrimeWitness.prove 97 5 [2, 2, 2, 2, 2, 3] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p103 : Nat.Prime 103 := by
  refine KihelGauss.PrimeWitness.prove 103 5 [2, 3, 17] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p17
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p1031 : Nat.Prime 1031 := by
  refine KihelGauss.PrimeWitness.prove 1031 14 [2, 5, 103] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p103
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p600043 : Nat.Prime 600043 := by
  refine KihelGauss.PrimeWitness.prove 600043 3 [2, 3, 97, 1031] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p97 | exact p1031
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000431 : Nat.Prime 6000431 := by
  refine KihelGauss.PrimeWitness.prove 6000431 13 [2, 5, 600043] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p600043
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p151 : Nat.Prime 151 := by
  refine KihelGauss.PrimeWitness.prove 151 6 [2, 3, 5, 5] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6343 : Nat.Prime 6343 := by
  refine KihelGauss.PrimeWitness.prove 6343 3 [2, 3, 7, 151] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p7 | exact p151
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000479 : Nat.Prime 6000479 := by
  refine KihelGauss.PrimeWitness.prove 6000479 7 [2, 11, 43, 6343] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p11 | exact p43 | exact p6343
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p109 : Nat.Prime 109 := by
  refine KihelGauss.PrimeWitness.prove 109 6 [2, 2, 3, 3, 3] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p1091 : Nat.Prime 1091 := by
  refine KihelGauss.PrimeWitness.prove 1091 2 [2, 5, 109] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p109
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p3000251 : Nat.Prime 3000251 := by
  refine KihelGauss.PrimeWitness.prove 3000251 2 [2, 5, 5, 5, 11, 1091] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p11 | exact p1091
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000503 : Nat.Prime 6000503 := by
  refine KihelGauss.PrimeWitness.prove 6000503 5 [2, 3000251] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    all_goals first | exact p2 | exact p3000251
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> decide +kernel
private theorem p120011 : Nat.Prime 120011 := by
  refine KihelGauss.PrimeWitness.prove 120011 11 [2, 5, 11, 1091] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p11 | exact p1091
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000551 : Nat.Prime 6000551 := by
  refine KihelGauss.PrimeWitness.prove 6000551 7 [2, 5, 5, 120011] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p120011
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p61 : Nat.Prime 61 := by
  refine KihelGauss.PrimeWitness.prove 61 2 [2, 2, 3, 5] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p1093 : Nat.Prime 1093 := by
  refine KihelGauss.PrimeWitness.prove 1093 5 [2, 2, 3, 7, 13] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p7 | exact p13
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000571 : Nat.Prime 6000571 := by
  refine KihelGauss.PrimeWitness.prove 6000571 3 [2, 3, 3, 5, 61, 1093] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p5 | exact p61 | exact p1093
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p487 : Nat.Prime 487 := by
  refine KihelGauss.PrimeWitness.prove 487 3 [2, 3, 3, 3, 3, 3] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p7793 : Nat.Prime 7793 := by
  refine KihelGauss.PrimeWitness.prove 7793 3 [2, 2, 2, 2, 487] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p487
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000611 : Nat.Prime 6000611 := by
  refine KihelGauss.PrimeWitness.prove 6000611 2 [2, 5, 7, 11, 7793] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5 | exact p7 | exact p11 | exact p7793
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p4049 : Nat.Prime 4049 := by
  refine KihelGauss.PrimeWitness.prove 4049 3 [2, 2, 2, 2, 11, 23] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p11 | exact p23
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000619 : Nat.Prime 6000619 := by
  refine KihelGauss.PrimeWitness.prove 6000619 2 [2, 3, 13, 19, 4049] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p13 | exact p19 | exact p4049
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p173 : Nat.Prime 173 := by
  refine KihelGauss.PrimeWitness.prove 173 2 [2, 2, 43] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p43
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p6000679 : Nat.Prime 6000679 := by
  refine KihelGauss.PrimeWitness.prove 6000679 11 [2, 3, 3, 41, 47, 173] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p41 | exact p47 | exact p173
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p2137 : Nat.Prime 2137 := by
  refine KihelGauss.PrimeWitness.prove 2137 10 [2, 2, 2, 3, 89] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p89
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p1000117 : Nat.Prime 1000117 := by
  refine KihelGauss.PrimeWitness.prove 1000117 2 [2, 2, 3, 3, 13, 2137] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p13 | exact p2137
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p6000703 : Nat.Prime 6000703 := by
  refine KihelGauss.PrimeWitness.prove 6000703 3 [2, 3, 1000117] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p1000117
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p101 : Nat.Prime 101 := by
  refine KihelGauss.PrimeWitness.prove 101 2 [2, 2, 5, 5] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p5
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p607 : Nat.Prime 607 := by
  refine KihelGauss.PrimeWitness.prove 607 3 [2, 3, 101] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p3 | exact p101
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p353 : Nat.Prime 353 := by
  refine KihelGauss.PrimeWitness.prove 353 3 [2, 2, 2, 2, 2, 11] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact p2 | exact p11
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem p4943 : Nat.Prime 4943 := by
  refine KihelGauss.PrimeWitness.prove 4943 7 [2, 7, 353] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p7 | exact p353
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
private theorem p6000803 : Nat.Prime 6000803 := by
  refine KihelGauss.PrimeWitness.prove 6000803 2 [2, 607, 4943] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first | exact p2 | exact p607 | exact p4943
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel

def qs : List ℕ := [6000011, 6000023, 6000047, 6000103, 6000119, 6000191, 6000199, 6000271, 6000283, 6000307, 6000343, 6000403, 6000427, 6000431, 6000479, 6000503, 6000551, 6000571, 6000611, 6000619, 6000679, 6000703, 6000803]
def primes : PrimeSet := ⟨790873081718303346650136853247116193610400580250487680394510207654218277091410860221528183818333119888808636683320706230711654151822311861818733671139062907, fun i ↦ qs[i]?.getD 6000011,32⟩
def stride : ℕ := 4
private def test (i : ℕ) : Bool := decide (primes.pick i%4=3 ∧ 2<primes.pick i ∧ primes.pick i∣primes.modulus)
private theorem test_all : (List.range primes.count).all test=true := by decide +kernel
theorem primes_valid : primes.Valid := by
  constructor
  intro i hi
  refine ⟨?_,of_decide_eq_true (List.all_eq_true.mp test_all i (List.mem_range.mpr hi))⟩
  change i<32 at hi
  interval_cases i
  · exact p6000011
  · exact p6000023
  · exact p6000047
  · exact p6000103
  · exact p6000119
  · exact p6000191
  · exact p6000199
  · exact p6000271
  · exact p6000283
  · exact p6000307
  · exact p6000343
  · exact p6000403
  · exact p6000427
  · exact p6000431
  · exact p6000479
  · exact p6000503
  · exact p6000551
  · exact p6000571
  · exact p6000611
  · exact p6000619
  · exact p6000679
  · exact p6000703
  · exact p6000803
  · exact p6000011
  · exact p6000011
  · exact p6000011
  · exact p6000011
  · exact p6000011
  · exact p6000011
  · exact p6000011
  · exact p6000011
  · exact p6000011
end GaussOddGenerated
