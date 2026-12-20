module

/-
The near-end nondivisor and square splitting arguments are adapted from
Tariolle/kihel-luca at 927929b7a62949cc539679772aafe18cdd0842fc,
equation-9/KihelLuca9PackedPilot.lean; see upstream LICENSE and NOTICE.
-/
public import KihelDivisorsCore
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

namespace KihelDivisors
open scoped BigOperators

theorem near_end_nondiv {n d : Nat} (h₁ : d < n) (h₂ : n < 2*d) : ¬ d ∣ n := by
  rintro ⟨c,hc⟩
  have hc' : c ≠ 0 ∧ c ≠ 1 := by
    constructor
    · intro he; simp [he] at hc; omega
    · intro he; simp [he] at hc; omega
  have htwo : 2 ≤ c := by omega
  have hle := Nat.mul_le_mul_left d htwo
  rw [← hc, Nat.mul_comm d 2] at hle
  omega

theorem two_dvd_F {n : ℕ} (hn : 10 ≤ n) : 2 ∣ F n := by
  let d := 2*(n/2-1)
  have hd : d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d ∣ n) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by dsimp [d]; omega, by dsimp [d]; omega⟩,
      near_end_nondiv (by dsimp [d]; omega) (by dsimp [d]; omega)⟩
  exact (show 2 ∣ d from ⟨n/2-1,rfl⟩).trans (Finset.dvd_prod_of_mem id hd)

theorem prime_dvd_T {p n : ℕ} (hp : Nat.Prime p) (h : p ∣ T n) : p ∣ n := by
  classical
  have aux (s : Finset ℕ) (hs : s ⊆ n.divisors) (hd : p ∣ ∏ d ∈ s, d) : p ∣ n := by
    induction s using Finset.induction_on with
    | empty => simp [hp.ne_one] at hd
    | insert a s has ih =>
      rw [Finset.prod_insert has] at hd
      rcases (hp.dvd_mul.mp hd) with ha | hs'
      · exact ha.trans (Nat.mem_divisors.mp (hs (Finset.mem_insert_self _ _))).1
      · exact ih (fun x hx => hs (Finset.mem_insert_of_mem hx)) hs'
  exact aux _ (fun _ hx => hx) h

theorem quotient_even {n Q : ℕ} (hn : 10 ≤ n) (hQ : 0 < Q) (hd : Q ∣ T n) :
    2 ∣ n.factorial / Q := by
  obtain ⟨R, hR⟩ := hd
  rw [partition, Nat.mul_comm (T n), quotient_factor hQ hR]
  exact (two_dvd_F hn).trans (Nat.dvd_mul_right _ _)
theorem split_square {F y : Nat} (h : F + 1 = y^2) (he : F % 2 = 0)
    (hy : 2 ≤ y) : ∃ X : Nat, 0 < X ∧ F = 4*(X*(X+1)) := by
  have hm := congrArg (· % 2) h
  rw [Nat.add_mod, he, Nat.pow_succ, Nat.pow_one, Nat.mul_mod] at hm
  have ho : y%2=1 := by
    have hh : y%2 < 2 := Nat.mod_lt _ (by decide)
    by_cases hz : y%2=0
    · simp [hz] at hm
    · omega
  let X := y/2
  have hyX : y=2*X+1 := by
    dsimp [X]
    omega
  have hx : 0 < X := by omega
  refine ⟨X,hx,?_⟩
  have hiden : (2*X+1)^2=4*(X*(X+1))+1 := by
    rw [Nat.pow_succ, Nat.pow_one]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    have hm : 2*X*(2*X)=4*(X*X) := by
      calc
        2*X*(2*X) = (2*2)*(X*X) := by ac_rfl
        _ = _ := rfl
    rw [hm]
    omega
  rw [hyX, hiden] at h
  omega

theorem quotient_split_square {n Q y : ℕ} (hn : 10 ≤ n) (hQ : 0 < Q)
    (hd : Q ∣ T n) (h : n.factorial / Q + 1 = y^2) :
    ∃ X : ℕ, 0 < X ∧ n.factorial / Q = 4*(X*(X+1)) := by
  apply split_square h (Nat.dvd_iff_mod_eq_zero.mp (quotient_even hn hQ hd))
  have he := quotient_exact hd
  have hp := Nat.factorial_pos n
  have hle : Q ≤ n.factorial := Nat.le_of_dvd hp (hd.trans (T_dvd_factorial n))
  by_contra! hy
  interval_cases y <;> simp_all <;> omega


theorem quotient_factorization_off_bad {n Q X p : ℕ} (hQ : 0 < Q)
    (hd : Q ∣ T n) (hp : Nat.Prime p) (hpn : ¬ p ∣ 2*n)
    (hX : 0 < X) (hM : n.factorial / Q = 4*(X*(X+1))) :
    n.factorial.factorization p = (X*(X+1)).factorization p := by
  have hp2 : ¬ p ∣ 2 := fun h => hpn (h.trans (Nat.dvd_mul_right _ _))
  have hN : ¬ p ∣ n := fun h => hpn (h.trans (Nat.dvd_mul_left _ _))
  have hpQ : ¬ p ∣ Q := fun h => hN (prime_dvd_T hp (h.trans hd))
  have hp4 : ¬ p ∣ 4 := by
    change ¬ p ∣ 2*2
    intro h
    exact (hp.dvd_mul.mp h).elim hp2 hp2
  have ex := quotient_exact hd
  rw [hM] at ex
  have pos : 0 < X*(X+1) := Nat.mul_pos hX (Nat.succ_pos _)
  have e := congrArg (fun t : ℕ => t.factorization p) ex.symm
  rw [Nat.factorization_mul (Nat.mul_ne_zero (by decide) pos.ne') hQ.ne',
      Nat.factorization_mul (by decide) pos.ne'] at e
  simpa [Nat.factorization_eq_zero_of_not_dvd hpQ,
    Nat.factorization_eq_zero_of_not_dvd hp4] using e

#print axioms quotient_factorization_off_bad

#print axioms prime_dvd_T
#print axioms quotient_split_square
end KihelDivisors
