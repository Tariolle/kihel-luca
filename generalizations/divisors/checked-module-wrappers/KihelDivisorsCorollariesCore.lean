module

public import KihelDivisorsCore

@[expose] public section

open scoped BigOperators
namespace KihelDivisors

theorem T_pos (n : ℕ) : 0 < T n :=
  Nat.pos_of_dvd_of_pos (T_dvd_factorial n) (Nat.factorial_pos n)

theorem factorial_div_T (n : ℕ) : n.factorial / T n = F n := by
  rw [partition n, Nat.mul_div_cancel_left (F n) (T_pos n)]

theorem brocard_of_classification
    (hcls : ∀ (n Q y : ℕ), 0 < n → 0 < Q → Q ∣ ∏ d ∈ n.divisors, d →
      (n.factorial / Q + 1 = y ^ 2 ↔
        (n = 4 ∧ Q = 1 ∧ y = 5) ∨ (n = 4 ∧ Q = 8 ∧ y = 2) ∨
        (n = 5 ∧ Q = 1 ∧ y = 11) ∨ (n = 5 ∧ Q = 5 ∧ y = 5) ∨
        (n = 6 ∧ Q = 2 ∧ y = 19) ∨ (n = 6 ∧ Q = 6 ∧ y = 11) ∨ (n = 6 ∧ Q = 9 ∧ y = 9) ∨
        (n = 7 ∧ Q = 1 ∧ y = 71) ∨ (n = 8 ∧ Q = 8 ∧ y = 71)))
    (n y : ℕ) (hn : 0 < n) :
    n.factorial + 1 = y ^ 2 ↔
      (n = 4 ∧ y = 5) ∨ (n = 5 ∧ y = 11) ∨ (n = 7 ∧ y = 71) := by
  have hh := hcls n 1 y hn (by decide) (Nat.one_dvd _)
  rw [Nat.div_one] at hh
  constructor
  · intro h
    rcases hh.mp h with ⟨h1, _, h3⟩ | ⟨_, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨_, h2, _⟩ |
      ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨_, h2, _⟩ <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide +kernel

theorem kihel_luca_9_of_classification
    (hcls : ∀ (n Q y : ℕ), 0 < n → 0 < Q → Q ∣ ∏ d ∈ n.divisors, d →
      (n.factorial / Q + 1 = y ^ 2 ↔
        (n = 4 ∧ Q = 1 ∧ y = 5) ∨ (n = 4 ∧ Q = 8 ∧ y = 2) ∨
        (n = 5 ∧ Q = 1 ∧ y = 11) ∨ (n = 5 ∧ Q = 5 ∧ y = 5) ∨
        (n = 6 ∧ Q = 2 ∧ y = 19) ∨ (n = 6 ∧ Q = 6 ∧ y = 11) ∨ (n = 6 ∧ Q = 9 ∧ y = 9) ∨
        (n = 7 ∧ Q = 1 ∧ y = 71) ∨ (n = 8 ∧ Q = 8 ∧ y = 71)))
    (n y : ℕ) (hn : 0 < n) :
    (∏ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ∣ n), k) + 1 = y ^ 2 ↔
      (n = 4 ∧ y = 2) ∨ (n = 5 ∧ y = 5) := by
  have hh := hcls n (T n) y hn (T_pos n) (dvd_rfl)
  change n.factorial / T n + 1 = y ^ 2 ↔ _ at hh
  rw [factorial_div_T n] at hh
  change F n + 1 = y ^ 2 ↔ _
  constructor
  · intro h
    rcases hh.mp h with
      ⟨rfl, hT, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, hT, _⟩ | ⟨rfl, _, rfl⟩ |
      ⟨rfl, hT, _⟩ | ⟨rfl, hT, _⟩ | ⟨rfl, hT, _⟩ | ⟨rfl, hT, _⟩ | ⟨rfl, hT, _⟩
    · exact False.elim ((by decide +kernel : T 4 ≠ 1) hT)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact False.elim ((by decide +kernel : T 5 ≠ 1) hT)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim ((by decide +kernel : T 6 ≠ 2) hT)
    · exact False.elim ((by decide +kernel : T 6 ≠ 6) hT)
    · exact False.elim ((by decide +kernel : T 6 ≠ 9) hT)
    · exact False.elim ((by decide +kernel : T 7 ≠ 1) hT)
    · exact False.elim ((by decide +kernel : T 8 ≠ 8) hT)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide +kernel

#print axioms brocard_of_classification
#print axioms kihel_luca_9_of_classification
end KihelDivisors
