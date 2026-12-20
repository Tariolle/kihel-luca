module

public import KihelFareyLiteral

@[expose] public section

open scoped BigOperators

example (n Q y : ℕ) (hn : 0 < n) (hQ : 0 < Q) (hd : Q ∣ ∏ d ∈ n.divisors, d) :
    n.factorial / Q + 1 = y ^ 2 ↔
      (n = 4 ∧ Q = 1 ∧ y = 5) ∨ (n = 4 ∧ Q = 8 ∧ y = 2) ∨
      (n = 5 ∧ Q = 1 ∧ y = 11) ∨ (n = 5 ∧ Q = 5 ∧ y = 5) ∨
      (n = 6 ∧ Q = 2 ∧ y = 19) ∨ (n = 6 ∧ Q = 6 ∧ y = 11) ∨ (n = 6 ∧ Q = 9 ∧ y = 9) ∨
      (n = 7 ∧ Q = 1 ∧ y = 71) ∨ (n = 8 ∧ Q = 8 ∧ y = 71) :=
  KihelDivisors.classification n Q y hn hQ hd

#check @KihelDivisors.classification
#print axioms KihelDivisors.classification
