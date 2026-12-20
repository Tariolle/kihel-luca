module

public import KihelFareyExact

@[expose] public section
namespace KihelFarey

private theorem square_root (k : Nat) : (k^2).sqrt = k := by
  let r := (k^2).sqrt
  have h₁ : r^2 ≤ k^2 := by simpa only [r, ← Nat.pow_two] using Nat.sqrt_le (k^2)
  have h₂ : k^2 < (r+1)^2 := by simpa only [r, ← Nat.pow_two] using Nat.lt_succ_sqrt (k^2)
  change r = k
  by_cases hk : r < k
  · exact False.elim (Nat.not_le_of_lt h₂ (Nat.pow_le_pow_left (by omega : r+1≤k) 2))
  · by_cases hr : k < r
    · exact False.elim (Nat.not_lt_of_ge h₁ (Nat.pow_lt_pow_left hr (by decide : 2≠0)))
    · omega

/-- The expected nine triples, in the same order as the original quotient interface. -/
def Solutions (n Q y : Nat) : Prop :=
    (n=4 ∧ Q=1 ∧ y=5) ∨ (n=4 ∧ Q=8 ∧ y=2) ∨
    (n=5 ∧ Q=1 ∧ y=11) ∨ (n=5 ∧ Q=5 ∧ y=5) ∨
    (n=6 ∧ Q=2 ∧ y=19) ∨ (n=6 ∧ Q=6 ∧ y=11) ∨ (n=6 ∧ Q=9 ∧ y=9) ∨
    (n=7 ∧ Q=1 ∧ y=71) ∨ (n=8 ∧ Q=8 ∧ y=71)

instance solDecidable (n Q y : Nat) : Decidable (Solutions n Q y) := by unfold Solutions; infer_instance

theorem candidates_sound {n Q y : Nat} (h : Solutions n Q y) : factorial n/Q+1=y^2 := by
  rcases h with h | h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl,rfl,rfl⟩ <;> decide +kernel

def checkSmall (n : Nat) : Bool :=
  let N := factorial n
  let T := divProd n
  (List.range T).all fun k =>
    let Q := k+1
    let X := N/Q+1
    !(T%Q == 0) || !(X.sqrt^2 == X) || decide (Solutions n Q X.sqrt)

theorem small_of_checked {n Q y : Nat} (hT : 0 < divProd n) (hc : checkSmall n = true)
    (hQ : 0 < Q) (hd : Q ∣ divProd n) (h : factorial n/Q+1=y^2) : Solutions n Q y := by
  have hL := Nat.le_of_dvd hT hd
  have he : Q-1+1=Q := by omega
  have hi : Q-1 ∈ List.range (divProd n) := List.mem_range.mpr (by omega)
  have hm := List.all_eq_true.mp hc (Q-1) hi
  have hqr := Nat.dvd_iff_mod_eq_zero.mp hd
  dsimp only at hm
  simpa [he,hqr,h,square_root] using hm

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem exclude_9 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 9) : factorial 9/Q+1 ≠ y^2 := by
  intro h
  have hh := small_of_checked (by decide +kernel) (by decide +kernel) hQ hd h
  simp [Solutions] at hh

theorem exclude_10 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 10) : factorial 10/Q+1 ≠ y^2 := by
  intro h
  have hh := small_of_checked (by decide +kernel) (by decide +kernel) hQ hd h
  simp [Solutions] at hh

theorem exclude_12 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 12) : factorial 12/Q+1 ≠ y^2 := by
  intro h
  have hh := small_of_checked (by decide +kernel) (by decide +kernel) hQ hd h
  simp [Solutions] at hh

private theorem small_select {n : Nat} (h1 : 0 < n) (h2 : n≤8) :
    checkSmall n = true ∧ 0 < divProd n := by
  have h : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rcases h with rfl <;> decide +kernel

theorem finite_small {n Q y : Nat} (hn : 0<n) (hb : n≤8) (hQ : 0<Q) (hd : Q ∣ divProd n)
    (h : factorial n/Q+1=y^2) : Solutions n Q y :=
  small_of_checked (small_select hn hb).2 (small_select hn hb).1 hQ hd h

#print axioms exclude_9
#print axioms exclude_10
#print axioms exclude_12
#print axioms finite_small
end KihelFarey
