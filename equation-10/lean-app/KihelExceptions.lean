module
public import KihelFiniteTest
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option autoImplicit false
namespace Kihel.Certificate.Finite
open Kihel.Reduced Nat

theorem prefix_match {q n r : ℕ} (hq : q.Prime) (hn : n≤q-1)
    (ht : (r*(n+1).ascFactorial (q-1-n)+1)%q=0) :
    (n.factorial:ZMod q)=(r:ZMod q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let a := (n+1).ascFactorial (q-1-n)
  have hc : (r:ZMod q)*(a:ZMod q)+1=0 := by
    have hh := (ZMod.natCast_eq_zero_iff _ q).mpr (Nat.dvd_of_mod_eq_zero ht)
    simpa only [a, Nat.cast_add,Nat.cast_mul,Nat.cast_one] using hh
  have ha : (a:ZMod q)≠0 := by
    intro he
    simp [he] at hc
  have hh := congrArg (fun x:ℕ ↦ (x:ZMod q)) (Nat.factorial_mul_ascFactorial n (q-1-n))
  rw [Nat.cast_mul,show n+(q-1-n)=q-1 by omega,ZMod.wilsons_lemma] at hh
  apply mul_right_cancel₀ ha
  change (n.factorial:ZMod q)*(a:ZMod q)=(r:ZMod q)*(a:ZMod q)
  rw [hh]
  linear_combination -hc

theorem witness_three {n q r v z w y : ℕ} {read : ℕ → ℕ}
    (hf : Fac.Good M stride read 0 limit) (h0 : read 0=1%M)
    (hn : 0<n) (hfac : n.primeFactorsList.dedup=[3]) (hsize : n/3 ≤ 1594323)
    (hq : q.Prime) (hq3 : q%4=3) (hq2 : 2<q) (hqm : q∣M) (hl : n≤q-1)
    (hr : (r*(n+1).ascFactorial (q-1-n)+1)%q=0)
    (hv : (v*(Nat.powMod 3 (n/3) q * fac read (n/3)))%q=r%q)
    (hz : (Nat.powMod 3 (n/3) q * fac read (n/3))%q≠0)
    (hw : (v+1+w^2)%q=0) (hw0 : 0<w) (hwq : w<q) :
    R n + 1 ≠ y^2 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let d := Nat.powMod 3 (n/3) q * fac read (n/3)
  have hd : (d:ZMod q)≠0 := by rwa [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  have hD : (d:ZMod q)=(3:ZMod q)^(n/3)*((n/3).factorial:ZMod q) := by
    have hc := (ZMod.natCast_eq_natCast_iff' _ _ q).mpr (fac_spec hf h0 hqm hsize)
    simp [d,Nat.powMod_def,hc]
  have he := baseProduct_insert 3 [] n 1 (by decide)
  rw [← hfac, ← reduced_as_baseProduct hn.ne', one_mul,
    baseProduct_nil n 3 (by decide), baseProduct_nil n 1 (by decide)] at he
  simp at he
  have hEn := congrArg (fun t:ℕ ↦ (t:ZMod q)) he
  push_cast at hEn
  rw [prefix_match hq hl hr,← hD] at hEn
  have hvR := (ZMod.natCast_eq_natCast_iff' _ _ q).mpr hv
  change (↑(v*d):ZMod q)=(r:ZMod q) at hvR
  rw [Nat.cast_mul] at hvR
  have hRv := mul_right_cancel₀ hd (hEn.trans hvR.symm)
  exact witness q (R n) v w hq hq3 hq2 hw0 hwq
    ((ZMod.natCast_eq_natCast_iff' _ _ q).mp hRv) hw y

end Kihel.Certificate.Finite
