module
import KihelLuca10

open Finset Nat

example (n y : ℕ) (hn : 0 < n) :
    (∏ k ∈ (Icc 1 n).filter (fun k ↦ Nat.Coprime k n), k) + 1 = y^2 ↔
      (n = 4 ∧ y = 2) ∨ (n = 5 ∧ y = 5) :=
  KihelLuca.equation10 n y hn

#check @KihelLuca.equation10
#print axioms KihelLuca.equation10
