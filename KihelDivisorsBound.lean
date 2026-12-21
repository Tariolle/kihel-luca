module

public import KihelDivisorsMass
public import KihelDivisorsLog
public import KihelLcmEndpoint

@[expose] public section

namespace KihelDivisors

private theorem scale_L {n : ℕ} (hn : 0 < n) :
    lowerL (n:ℝ) * (n:ℝ) =
      0.069*((n:ℝ)*(Real.log (n:ℝ)-1)-Real.sqrt (n:ℝ)*Real.log (n:ℝ)) -
      (0.736*Real.log (2*(n:ℝ))+21) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hS : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hnR
  have hs : (Real.log (n:ℝ)/Real.sqrt (n:ℝ))*(n:ℝ) = Real.sqrt (n:ℝ)*Real.log (n:ℝ) := by
    field_simp [hS.ne']
    calc
      _ = Real.log (n:ℝ) * (Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ)) :=
        congrArg (Real.log (n:ℝ)*·) (Real.mul_self_sqrt hnR.le).symm
      _ = _ := by ring
  unfold lowerL
  rw [sub_mul, mul_assoc, sub_mul, hs, div_mul_cancel₀ _ hnR.ne']
  ring

theorem divisor_implies_mass_gap {n Q y : ℕ} (hn : 10 ≤ n) (hQ : 0 < Q)
    (hd : Q ∣ T n) (h : n.factorial/Q+1=y^2) :
    lowerL n * n < lowerW n := by
  have hn' : 0 < n := by omega
  obtain ⟨A,hA,hM,hu⟩ := spectral_quotient_upper hn hQ hd h
  have hl := quotient_log_lower hn' hQ hd
  have hs := upper_mass hn' hQ hd hA hM
  rw [scale_L hn']
  linarith only [hu,hl,hs]

theorem bound_40000 {n Q y : ℕ} (hQ : 0 < Q)
    (hd : Q ∣ T n) (h : n.factorial/Q+1=y^2) : n < 40000 := by
  by_contra! hn
  have hN : (40000:ℝ) ≤ n := by exact_mod_cast hn
  have h := divisor_implies_mass_gap (by omega) hQ hd h
  have hl := L_ge_40000 hN
  have hu := G_large hn
  have hl' := mul_lt_mul_of_pos_right hl (by linarith : (0:ℝ)<n)
  linarith only [h,hl',hu,hN]

/-- It remains to certify and assemble every medium-range row to obtain the 8k cutoff. -/
theorem bound_8000_of_rows
    (rows : ∀ a : ℕ, 8000 ≤ a → a < 40000 → 40 ∣ a →
      736*6932*((extend 1 0 (a+40)).log2+1) <
      5400000*a + 6931*(264*(extend 1 0 (a/2)).log2 + 72*(extend 1 0 (a/3)).log2
        + 72*(extend 1 0 (a/4)).log2 + 58*(extend 1 0 (a/5)).log2
        + 40*(extend 1 0 (a/6)).log2 + 31*(extend 1 0 (a/7)).log2
        + 26*(extend 1 0 (a/8)).log2 + 19*(extend 1 0 (a/9)).log2
        + 16*(extend 1 0 (a/10)).log2))
    {n Q y : ℕ} (hQ : 0 < Q) (hd : Q ∣ T n) (h : n.factorial/Q+1=y^2) : n < 8000 := by
  by_contra! hn
  have hN : (8000:ℝ) ≤ n := by exact_mod_cast hn
  let a := (n/40)*40
  have ha : a ≤ n := Nat.div_mul_le_self n 40
  have ha' : n < a+40 := by dsimp [a]; omega
  have h40 : 40 ∣ a := Nat.dvd_mul_left _ _
  have hrow := rows a (by dsimp [a]; omega)
    (ha.trans_lt (bound_40000 hQ hd h)) h40
  have hm := block_local ha ha' hrow
  have h := divisor_implies_mass_gap (by omega) hQ hd h
  have haR : (a:ℝ) ≤ n := by exact_mod_cast ha
  have hl := mul_lt_mul_of_pos_right (L_ge_8000 hN) (by linarith : (0:ℝ)<n)
  linarith only [h,hl,hm,haR,hN]

#print axioms bound_40000
#print axioms bound_8000_of_rows
end KihelDivisors
