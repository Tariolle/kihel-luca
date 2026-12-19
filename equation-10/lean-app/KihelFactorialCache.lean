module
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false
namespace Kihel.Certificate.Fac

def advance (M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k+1, n, x => advance M k (n+1) (x*(n+1)%M)

theorem advance_spec (M d n : ℕ) :
    advance M d n (n.factorial%M) = (n+d).factorial%M := by
  induction d generalizing n with
  | zero => simp [advance]
  | succ d ih =>
    rw [advance, Nat.mod_mul_mod, Nat.mul_comm, ← Nat.factorial_succ, ih, Nat.add_right_comm]
    rfl

def check (M stride : ℕ) (read : ℕ → ℕ) (i : ℕ) : Bool :=
  advance M stride (stride*i) (read i) == read (i+1)

def scan (M stride : ℕ) (read : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, i => check M stride read i && scan M stride read k (i+1)

inductive Good (M stride : ℕ) (read : ℕ → ℕ) : ℕ → ℕ → Prop
  | block (start len : ℕ) (ok : scan M stride read len start = true) :
    Good M stride read start (start+len)
  | join {start mid stop} :
    Good M stride read start mid → Good M stride read mid stop →
      Good M stride read start stop

private theorem scan_sound {M stride : ℕ} {read : ℕ → ℕ} {len start : ℕ}
    (h : scan M stride read len start = true) :
    ∀ i, start ≤ i → i < start+len → check M stride read i = true := by
  induction len generalizing start with
  | zero => intros; omega
  | succ len ih =>
    rw [scan,Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem Good.sound {M stride : ℕ} {read : ℕ → ℕ} {start stop : ℕ}
    (h : Good M stride read start stop) :
    ∀ i, start ≤ i → i < stop → check M stride read i = true := by
  induction h with
  | block start len h => exact scan_sound h
  | @join start mid stop l r ihn ihk =>
    intro i hi hk
    by_cases hj : i<mid
    · exact ihn i hi hj
    · exact ihk i (by omega) hk

theorem Good.read_spec {M stride b : ℕ} {read : ℕ → ℕ} (h : Good M stride read 0 b)
    (h0 : read 0 = 1%M) (i : ℕ) (hi : i≤b) :
    read i = (stride*i).factorial%M := by
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    have hh := beq_iff_eq.mp (h.sound i (Nat.zero_le _) (by omega))
    rw [← hh, ih (by omega), advance_spec, Nat.mul_succ]

def readAt (M stride : ℕ) (read : ℕ → ℕ) (i : ℕ) : ℕ :=
  advance M (i%stride) (stride*(i/stride)) (read (i/stride))

theorem Good.readAt_spec {M stride b : ℕ} {read : ℕ → ℕ} (h : Good M stride read 0 b)
    (h0 : read 0 = 1%M) (i : ℕ) (hi : i/stride≤b) :
    readAt M stride read i = i.factorial%M := by
  rw [readAt,h.read_spec h0 _ hi,advance_spec, Nat.div_add_mod]

end Kihel.Certificate.Fac
