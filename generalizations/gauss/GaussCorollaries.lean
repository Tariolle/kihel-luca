module
public import GaussAssembly
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
@[expose] public section
set_option autoImplicit false
namespace KihelGauss
open Finset Nat
open scoped BigOperators Nat
theorem brocard_of_coverage (H : FiniteInputs) (n y : ℕ) (hn : 0<n) :
    n.factorial+1=y^2 ↔ (n=4 ∧ y=5) ∨ (n=5 ∧ y=11) ∨ (n=7 ∧ y=71) := by
  have hh := classification_of_coverage H n 1 y hn (by decide) (Nat.one_dvd n)
  change G n 1+1=y^2 ↔ _ at hh
  rw [G_one] at hh
  simpa using hh

theorem kihel_luca_10_of_coverage (H : FiniteInputs) (n y : ℕ) (hn : 0<n) :
    (∏ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), k)+1=y^2 ↔
    (n=4 ∧ y=2) ∨ (n=5 ∧ y=5) := by
  have hh := classification_of_coverage H n n y hn hn (dvd_rfl)
  constructor
  · intro h
    rcases hh.mp h with ⟨h,n1,hy⟩|⟨h,n2,hy⟩|⟨h,n4,hy⟩|⟨h,n1,hy⟩|
      ⟨h,n5,hy⟩|⟨h,n2,hy⟩|⟨h,n1,hy⟩ <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

private theorem G_two_double (n : ℕ) (_hn : 0<n) (he : Even n) :
    G n 2=(n-1)‼ := by
  obtain ⟨m,hm⟩ := even_iff_two_dvd.mp he
  rw [hm,G_two]
  cases m with
  | zero => decide +kernel
  | succ m =>
    rw [show 2*(m+1)-1=2*m+1 by omega,Nat.doubleFactorial_eq_prod_odd]
    unfold oddProd
    rw [Finset.prod_range_succ']
    simp

theorem odd_double_factorial_of_coverage (H : FiniteInputs) (n y : ℕ) (hn : 0<n) (he : Even n) :
    (n-1)‼+1=y^2 ↔ (n=4 ∧ y=2) ∨ (n=6 ∧ y=4) := by
  have hh := classification_of_coverage H n 2 y hn (by decide) (even_iff_two_dvd.mp he)
  change G n 2+1=y^2 ↔ _ at hh
  rw [G_two_double n hn he] at hh
  simpa using hh

#print axioms brocard_of_coverage
#print axioms kihel_luca_10_of_coverage
#print axioms odd_double_factorial_of_coverage
end KihelGauss
