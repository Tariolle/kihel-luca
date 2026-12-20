import KihelFareyFinite
import KihelFareyIdentities

open scoped BigOperators
namespace KihelDivisors

theorem finite_literal (n Q y : ℕ) (hn : 0 < n) (hb : n < 8000)
    (hQ : 0 < Q) (hd : Q ∣ ∏ d ∈ n.divisors, d) :
    n.factorial/Q+1=y^2 ↔
      (n = 4 ∧ Q = 1 ∧ y = 5) ∨ (n = 4 ∧ Q = 8 ∧ y = 2) ∨
      (n = 5 ∧ Q = 1 ∧ y = 11) ∨ (n = 5 ∧ Q = 5 ∧ y = 5) ∨
      (n = 6 ∧ Q = 2 ∧ y = 19) ∨ (n = 6 ∧ Q = 6 ∧ y = 11) ∨ (n = 6 ∧ Q = 9 ∧ y = 9) ∨
      (n = 7 ∧ Q = 1 ∧ y = 71) ∨ (n = 8 ∧ Q = 8 ∧ y = 71) := by
  change n.factorial/Q+1=y^2 ↔ KihelFarey.Solutions n Q y
  rw [← KihelFarey.factorial_eq_nat n]
  exact KihelFarey.finite_classification hn hb hQ ((KihelFarey.divProd_eq_T hn).symm ▸ hd)

#check @finite_literal
#print axioms finite_literal
end KihelDivisors
