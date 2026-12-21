module

public import KihelLcmBridge
public import KihelDivisorsCheby
public import OAI.NumberTheory.Beal.Numerics
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped Chebyshev
namespace KihelDivisors

noncomputable def lowerW (n : ℕ) : ℝ := 0.736 * ψ (n : ℝ)
  - (264/1000) * ψ ((n : ℝ)/2)
  - (72/1000) * ψ ((n : ℝ)/3)
  - (72/1000) * ψ ((n : ℝ)/4)
  - (58/1000) * ψ ((n : ℝ)/5)
  - (40/1000) * ψ ((n : ℝ)/6)
  - (31/1000) * ψ ((n : ℝ)/7)
  - (26/1000) * ψ ((n : ℝ)/8)
  - (19/1000) * ψ ((n : ℝ)/9)
  - (16/1000) * ψ ((n : ℝ)/10)

private theorem bit_bounds (i : ℕ) :
    0.6931 * (extend 1 0 i).log2 ≤ ψ (i : ℝ) ∧
    ψ (i : ℝ) < 0.6932 * ((extend 1 0 i).log2 + 1) := by
  rw [extend_eq_lcmUpto, Chebyshev.psi_eq_log_lcmUpto]
  let L := Nat.lcmUpto i
  have hp : 0 < L := Nat.lcmUpto_pos i
  have h₁ := Nat.log2_self_le hp.ne'
  have h₂ := Nat.lt_log2_self (n := L)
  have hlo := Real.log_le_log (show (0:ℝ) < (2:ℝ)^L.log2 by positivity)
    (show (2:ℝ)^L.log2 ≤ (L:ℝ) by exact_mod_cast h₁)
  have hhi := Real.log_lt_log (show (0:ℝ) < (L:ℝ) by exact_mod_cast hp)
    (show (L:ℝ) < (2:ℝ)^(L.log2+1) by exact_mod_cast h₂)
  rw [Real.log_pow] at hlo hhi
  have l₂a : (0.6931:ℝ) < Real.log 2 := by beal_num
  have l₂b : Real.log 2 < (0.6932:ℝ) := by beal_num
  change 0.6931 * (L.log2:ℝ) ≤ Real.log (L:ℝ) ∧
    Real.log (L:ℝ) < 0.6932 * ((L.log2:ℝ)+1)
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr l₂a.le) (Nat.cast_nonneg (α := ℝ) L.log2)]
  · push_cast at hhi
    linarith [mul_nonneg (sub_nonneg.mpr l₂b.le)
      (show 0 ≤ (L.log2:ℝ)+1 by positivity)]

private lemma floor_term {a n j : ℕ} (han : a ≤ n) (hj : 0 < j) :
    ψ ((a/j : ℕ) : ℝ) ≤ ψ ((n:ℝ)/(j:ℝ)) := by
  apply Chebyshev.psi_mono
  apply (le_div_iff₀ (show (0:ℝ)<(j:ℝ) by exact_mod_cast hj)).2
  exact_mod_cast (Nat.div_mul_le_self a j).trans han

theorem block_local {a n : ℕ} (han : a ≤ n) (hna : n < a+40)
    (hrow : 736*6932*((extend 1 0 (a+40)).log2+1) <
      5400000*a + 6931*(264*(extend 1 0 (a/2)).log2 + 72*(extend 1 0 (a/3)).log2 + 72*(extend 1 0 (a/4)).log2 + 58*(extend 1 0 (a/5)).log2 + 40*(extend 1 0 (a/6)).log2 + 31*(extend 1 0 (a/7)).log2 + 26*(extend 1 0 (a/8)).log2 + 19*(extend 1 0 (a/9)).log2 + 16*(extend 1 0 (a/10)).log2)) : lowerW n < 0.540 * (a:ℝ) := by
  have hu := (bit_bounds (a+40)).2
  have hmono : ψ (n:ℝ) ≤ ψ ((a+40:ℕ):ℝ) :=
    Chebyshev.psi_mono (by exact_mod_cast hna.le)
  have hl2 := (bit_bounds (a/2)).1.trans (floor_term han (j:=2) (by decide))
  have hl3 := (bit_bounds (a/3)).1.trans (floor_term han (j:=3) (by decide))
  have hl4 := (bit_bounds (a/4)).1.trans (floor_term han (j:=4) (by decide))
  have hl5 := (bit_bounds (a/5)).1.trans (floor_term han (j:=5) (by decide))
  have hl6 := (bit_bounds (a/6)).1.trans (floor_term han (j:=6) (by decide))
  have hl7 := (bit_bounds (a/7)).1.trans (floor_term han (j:=7) (by decide))
  have hl8 := (bit_bounds (a/8)).1.trans (floor_term han (j:=8) (by decide))
  have hl9 := (bit_bounds (a/9)).1.trans (floor_term han (j:=9) (by decide))
  have hl10 := (bit_bounds (a/10)).1.trans (floor_term han (j:=10) (by decide))
  have hh : (736:ℝ)*6932*(((extend 1 0 (a+40)).log2:ℝ)+1) <
      5400000*(a:ℝ) + 6931*(264*((extend 1 0 (a/2)).log2:ℝ) + 72*((extend 1 0 (a/3)).log2:ℝ) + 72*((extend 1 0 (a/4)).log2:ℝ) + 58*((extend 1 0 (a/5)).log2:ℝ) + 40*((extend 1 0 (a/6)).log2:ℝ) + 31*((extend 1 0 (a/7)).log2:ℝ) + 26*((extend 1 0 (a/8)).log2:ℝ) + 19*((extend 1 0 (a/9)).log2:ℝ) + 16*((extend 1 0 (a/10)).log2:ℝ) ) := by exact_mod_cast hrow
  unfold lowerW
  linarith only [hu, hmono, hh, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10]

theorem G_large {n : ℕ} (hn : 40000 ≤ n) : lowerW n < 0.64103*(n:ℝ) := by
  have hnR : (40000 : ℝ) ≤ n := by exact_mod_cast hn
  have hu := Kihel.Cheby.psi_upper_40000 hnR
  have hl2 := Kihel.Cheby.psi_lower_4000 (by linarith only [hnR] : (4000:ℝ) ≤ (n:ℝ)/2)
  have hl3 := Kihel.Cheby.psi_lower_4000 (by linarith only [hnR] : (4000:ℝ) ≤ (n:ℝ)/3)
  have hl4 := Kihel.Cheby.psi_lower_4000 (by linarith only [hnR] : (4000:ℝ) ≤ (n:ℝ)/4)
  have hl5 := Kihel.Cheby.psi_lower_4000 (by linarith only [hnR] : (4000:ℝ) ≤ (n:ℝ)/5)
  have hl6 := Kihel.Cheby.psi_lower_4000 (by linarith only [hnR] : (4000:ℝ) ≤ (n:ℝ)/6)
  have hl7 := Kihel.Cheby.psi_lower_4000 (by linarith only [hnR] : (4000:ℝ) ≤ (n:ℝ)/7)
  have hl8 := Kihel.Cheby.psi_lower_4000 (by linarith only [hnR] : (4000:ℝ) ≤ (n:ℝ)/8)
  have hl9 := Kihel.Cheby.psi_lower_4000 (by linarith only [hnR] : (4000:ℝ) ≤ (n:ℝ)/9)
  have hl10 := Kihel.Cheby.psi_lower_4000 (by linarith only [hnR] : (4000:ℝ) ≤ (n:ℝ)/10)
  unfold lowerW
  linarith only [hnR, hu, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10]

#print axioms G_large

#print axioms block_local
end KihelDivisors
