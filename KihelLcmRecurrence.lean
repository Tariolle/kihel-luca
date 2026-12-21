module

public import Init

@[expose] public section
namespace KihelDivisors

/-- Most integers already divide the running LCM. Test the remainder first
so the checker only computes a GCD when the LCM actually grows. -/
def lcmStep (m d : Nat) : Nat :=
  match Nat.beq (Nat.mod m d) 0 with
  | true => m
  | false => Nat.lcm m d

theorem lcmStep_eq (m d : Nat) : lcmStep m d = Nat.lcm m d := by
  unfold lcmStep
  cases h : Nat.beq (Nat.mod m d) 0 with
  | false => rfl
  | true => exact (Nat.lcm_eq_left_iff_dvd.mpr (Nat.dvd_iff_mod_eq_zero.mpr
      (Nat.eq_of_beq_eq_true h))).symm

def extend (seed start : Nat) : Nat → Nat
  | 0 => seed
  | k+1 => lcmStep (extend seed start k) (start+k+1)

/-- The leading bit determines both bounds with one reduction of the LCM. -/
theorem log2_of_shift {m k : Nat} (h : m >>> k = 1) : m.log2 = k := by
  rw [Nat.shiftRight_eq_div_pow] at h
  have lo := Nat.div_mul_le_self m (2^k)
  have hi := Nat.lt_mul_div_succ m (Nat.two_pow_pos k)
  rw [h, Nat.one_mul] at lo
  rw [h] at hi
  exact (Nat.log2_eq_iff (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos k) lo))).mpr
    ⟨lo, by rw [Nat.pow_succ]; exact hi⟩

theorem extend_add (seed start a b : Nat) :
    extend seed start (a+b) = extend (extend seed start a) (start+a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, extend, extend, ih]
    simp only [Nat.add_assoc]

/-- Lower bounds only need the preceding grid point. -/
private theorem grid_le (n : Nat) :
    (extend 1 0 (n / 40 * 40)).log2 ≤ (extend 1 0 n).log2 := by
  have pos (i : Nat) : 0 < extend 1 0 i := by
    induction i with
    | zero => exact Nat.zero_lt_one
    | succ i ih =>
      rw [extend, lcmStep_eq]
      exact Nat.lcm_pos ih (Nat.succ_pos _)
  have mono {i j : Nat} (h : i ≤ j) : extend 1 0 i ≤ extend 1 0 j := by
    induction h with
    | refl => exact Nat.le_refl _
    | step h ih =>
      apply Nat.le_trans ih
      apply Nat.le_of_dvd (pos _)
      rw [extend, lcmStep_eq]
      exact Nat.dvd_lcm_left _ _
  apply (Nat.le_log2 (Nat.ne_of_gt (pos n))).mpr
  exact Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt (pos _))) (mono (Nat.div_mul_le_self n 40))

def Row (a : Nat) : Prop :=
  736*6932*((extend 1 0 (a+40)).log2+1) < 5400000*a +
    6931*(264*(extend 1 0 (a/2)).log2 + 72*(extend 1 0 (a/3)).log2 +
    72*(extend 1 0 (a/4)).log2 + 58*(extend 1 0 (a/5)).log2 + 40*(extend 1 0 (a/6)).log2 +
    31*(extend 1 0 (a/7)).log2 + 26*(extend 1 0 (a/8)).log2 + 19*(extend 1 0 (a/9)).log2 +
    16*(extend 1 0 (a/10)).log2)

theorem row_of_grid {a u b c d e f g h i j : Nat}
    (hu : (extend 1 0 (a+40)).log2 = u)
    (hb : (extend 1 0 (a/2/40*40)).log2 = b)
    (hc : (extend 1 0 (a/3/40*40)).log2 = c)
    (hd : (extend 1 0 (a/4/40*40)).log2 = d)
    (he : (extend 1 0 (a/5/40*40)).log2 = e)
    (hf : (extend 1 0 (a/6/40*40)).log2 = f)
    (hg : (extend 1 0 (a/7/40*40)).log2 = g)
    (hh : (extend 1 0 (a/8/40*40)).log2 = h)
    (hi : (extend 1 0 (a/9/40*40)).log2 = i)
    (hj : (extend 1 0 (a/10/40*40)).log2 = j)
    (ok : 736*6932*(u+1) < 5400000*a +
      6931*(264*b + 72*c + 72*d + 58*e + 40*f + 31*g + 26*h + 19*i + 16*j)) : Row a := by
  unfold Row
  have := grid_le (a/2)
  have := grid_le (a/3)
  have := grid_le (a/4)
  have := grid_le (a/5)
  have := grid_le (a/6)
  have := grid_le (a/7)
  have := grid_le (a/8)
  have := grid_le (a/9)
  have := grid_le (a/10)
  omega

#print axioms extend_add
end KihelDivisors
