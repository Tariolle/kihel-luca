module
/-
Prime witness for a nonsquare. Adapts the proof pattern of BrocardKernel.negOne,
Florent Tariolle, brocard-ramanujan at 064826230832ae3fdbad50cc0b242df1a528839b,
Apache-2.0. The residue can be supplied by either product formula.
-/
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false
namespace Kihel.Certificate

theorem negOne {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hp2 : 2 < p)
    {x : ZMod p} (hx : x^2 = -1) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : x ≠ 0 := by
    intro h
    simp [h] at hx
  have ht := ZMod.pow_card_sub_one_eq_one hn
  have he : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  rw [he,pow_mul,hx,pow_succ,pow_mul] at ht
  have hterr : (-1 : ZMod p) = 1 := by simpa using ht
  have hmod : p ∣ 2 := by
    apply (ZMod.natCast_eq_zero_iff 2 p).mp
    rw [Nat.cast_ofNat,show (2:ZMod p) = 1 + 1 from one_add_one_eq_two.symm]
    exact neg_eq_iff_add_eq_zero.mp hterr
  exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hmod)

theorem witness_square (p R r a : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3)
    (hp2 : 2 < p) (ha0 : 0 < a) (hap : a < p)
    (hr : R % p = r % p) (hw : (r+a^2)%p = 0) :
    ∀ y : ℕ, R ≠ y^2 := by
  intro y he
  let _ : Fact p.Prime := ⟨hp⟩
  have ha : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ (not_le_of_gt hap) (Nat.le_of_dvd ha0 hd)
  have hc : (r : ZMod p) = (R : ZMod p) := by
    rw [← ZMod.natCast_mod r p, ← ZMod.natCast_mod R p, hr]
  have hyy := congrArg (fun n : ℕ ↦ (n : ZMod p)) he
  simp only [Nat.cast_pow] at hyy
  have hz := (ZMod.natCast_eq_zero_iff (r+a^2) p).mpr (Nat.dvd_of_mod_eq_zero hw)
  simp only [Nat.cast_add, Nat.cast_pow] at hz
  rw [hc, hyy] at hz
  apply negOne hp hp3 hp2 (x := (y : ZMod p) / (a : ZMod p))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 ha), neg_one_mul]
  exact eq_neg_of_add_eq_zero_left hz

/-- The check only assumes the exact residue of the non-shifted product. -/
theorem witness (p R r a : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3)
    (hp2 : 2 < p) (ha0 : 0 < a) (hap : a < p)
    (hr : R % p = r % p) (hw : (r+1+a^2)%p = 0) :
    ∀ y : ℕ, R+1 ≠ y^2 := by
  apply witness_square p (R+1) (r+1) a hp hp3 hp2 ha0 hap _ hw
  rw [Nat.add_mod R 1 p, Nat.add_mod r 1 p, hr]

#print axioms witness

end Kihel.Certificate

