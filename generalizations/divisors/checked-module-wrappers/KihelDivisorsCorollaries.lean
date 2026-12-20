module

public import KihelFareyLiteral
public import KihelDivisorsCorollariesCore

@[expose] public section

open scoped BigOperators
namespace KihelDivisors

/-- Brocard–Ramanujan problem (`Q = 1`), deduced from `KihelDivisors.classification`. -/
theorem brocard (n y : ℕ) (hn : 0 < n) :
    n.factorial + 1 = y ^ 2 ↔
      (n = 4 ∧ y = 5) ∨ (n = 5 ∧ y = 11) ∨ (n = 7 ∧ y = 71) :=
  brocard_of_classification classification n y hn

/-- Kihel–Luca equation (9) (`Q = T(n)`), deduced from `KihelDivisors.classification`. -/
theorem kihel_luca_9 (n y : ℕ) (hn : 0 < n) :
    (∏ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ∣ n), k) + 1 = y ^ 2 ↔
      (n = 4 ∧ y = 2) ∨ (n = 5 ∧ y = 5) :=
  kihel_luca_9_of_classification classification n y hn

#check @brocard
#check @kihel_luca_9
#print axioms brocard
#print axioms kihel_luca_9
end KihelDivisors
