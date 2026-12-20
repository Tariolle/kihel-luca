module

import KihelGauss
open scoped BigOperators Nat

example (n d y : ℕ) (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n) :
    (∏ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k d), k) + 1 = y ^ 2 ↔
      (n = 4 ∧ d = 1 ∧ y = 5) ∨
      (n = 4 ∧ d = 2 ∧ y = 2) ∨
      (n = 4 ∧ d = 4 ∧ y = 2) ∨
      (n = 5 ∧ d = 1 ∧ y = 11) ∨
      (n = 5 ∧ d = 5 ∧ y = 5) ∨
      (n = 6 ∧ d = 2 ∧ y = 4) ∨
      (n = 7 ∧ d = 1 ∧ y = 71) :=
  KihelGauss.classification n d y hn hd hdn

#check @KihelGauss.classification
#check @KihelGauss.brocard
#check @KihelGauss.kihel_luca_10
#check @KihelGauss.odd_double_factorial
#print axioms KihelGauss.classification
#print axioms KihelGauss.brocard
#print axioms KihelGauss.kihel_luca_10
#print axioms KihelGauss.odd_double_factorial
