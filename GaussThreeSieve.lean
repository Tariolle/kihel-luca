module

/- Independent finite band for the exceptional odd radical 3, with all
   transitions from k=0 checked: n=3k and 10^6≤n<6·10^6. -/
public import GaussDoubleSieve

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
namespace KihelGauss.ThreeSieve
open Finset Nat
open scoped BigOperators Nat
open KihelGauss.DoubleSieve (PrimeSet)

def prod3 (m : ℕ) : ℕ := ∏ i∈range m, (3*i+1)*(3*i+2)

lemma prod3_succ (m : ℕ) : prod3 (m+1)=prod3 m*((3*m+1)*(3*m+2)) := by
  rw [prod3,prod_range_succ]; rfl

theorem G_three (m : ℕ) : G (3*m) 3=prod3 m := by
  rw [Nat.mul_comm,G_eq,block_product m 3 (by decide),prod3]
  have he : idx 3 3={1,2} := by decide
  simp [he,show (1:ℕ)≠2 by decide,Nat.mul_comm _ 3]

def advance (M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,x => x
  | k+1,m,x => advance M k (m+1) (x*((3*m+1)*(3*m+2))%M)

theorem advance_spec (M d m : ℕ) :
    advance M d m (prod3 m%M)=prod3 (m+d)%M := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    rw [advance,Nat.mod_mul_mod,← prod3_succ,ih,Nat.add_right_comm]
    rfl

def check (M : ℕ) (read : ℕ→ℕ) (stride i : ℕ) : Bool :=
    (advance M stride (stride*i) (read i))==read (i+1)

def scanStarts (M : ℕ) (read : ℕ→ℕ) (stride : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | k+1,i => check M read stride i && scanStarts M read stride k (i+1)

inductive Good (M : ℕ) (read : ℕ→ℕ) (stride : ℕ) : ℕ → ℕ → Prop
  | chunk (i k : ℕ) (h : scanStarts M read stride k i=true) :
      Good M read stride i (i+k)
  | join {i j k : ℕ} : Good M read stride i j → Good M read stride j k → Good M read stride i k

private theorem scanStarts_sound {M : ℕ} {read : ℕ→ℕ} {stride k start : ℕ}
    (h : scanStarts M read stride k start=true) :
    ∀ m, start≤m → m<start+k → check M read stride m=true := by
  induction k generalizing start with
  | zero => intros; omega
  | succ k ih =>
    rw [scanStarts,Bool.and_eq_true] at h
    intro m hm hm'
    rcases Nat.eq_or_lt_of_le hm with rfl|hs
    · exact h.1
    · exact ih h.2 m (by omega) (by omega)

theorem Good.sound {M : ℕ} {read : ℕ→ℕ} {stride i k : ℕ} (h : Good M read stride i k) :
    ∀ m, i≤m → m<k → check M read stride m=true := by
  induction h with
  | chunk i k h => exact scanStarts_sound h
  | @join i j k l r ihl ihr =>
    intro m hm hm'
    by_cases hj : m<j
    · exact ihl m hm hj
    · exact ihr m (by omega) hm'

theorem Good.read_spec {M : ℕ} {read : ℕ→ℕ} {stride max : ℕ}
    (h : Good M read stride 0 max) (h0 : read 0=1%M) :
    ∀ i≤max, read i=prod3 (stride*i)%M := by
  intro i
  induction i with
  | zero => intro _; simpa [prod3] using h0
  | succ i ih =>
    intro hi
    have hh := beq_iff_eq.mp (h.sound i (Nat.zero_le _) (by omega))
    change advance M stride (stride*i) (read i)=read (i+1) at hh
    rw [← hh,ih (by omega),advance_spec,Nat.mul_succ]

def readAt (M : ℕ) (read : ℕ→ℕ) (stride i : ℕ) : ℕ :=
  advance M (i%stride) (stride*(i/stride)) (read (i/stride))

theorem Good.readAt_spec {M : ℕ} {read : ℕ→ℕ} {stride max i : ℕ}
    (h : Good M read stride 0 max) (h0 : read 0=1%M) (hi : i/stride≤max) :
    readAt M read stride i=prod3 i%M := by
  rw [readAt,h.read_spec h0 _ hi,advance_spec,Nat.div_add_mod]

def rows (M : PrimeSet) (endx : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,x,_ => x==endx
  | d+1,m,x,w =>
    decide (0<w%4294967296) && DoubleSieve.row M x (w%4294967296-1) &&
      rows M endx d (m+1) (x*((3*m+1)*(3*m+2))%M.modulus) (w/4294967296)

theorem rows_sound {M : PrimeSet} (hM : M.Valid) {endx k m w : ℕ}
    (h : rows M endx k m (prod3 m%M.modulus) w=true) :
    endx=prod3 (m+k)%M.modulus ∧
    (∀ i : ℕ, m ≤ i → i < m+k → ∀ y : ℕ, prod3 i+1 ≠ y^2) := by
  induction k generalizing m w with
  | zero => refine ⟨(beq_iff_eq.mp h).symm,?_⟩; intros; omega
  | succ k ih =>
    rw [rows,Bool.and_eq_true,Nat.mod_mul_mod,← prod3_succ] at h
    obtain ⟨he,hc⟩ := ih h.2
    have hrow := h.1
    rw [Bool.and_eq_true] at hrow
    refine ⟨by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he,?_⟩
    intro i hi hi' y
    rcases Nat.eq_or_lt_of_le hi with rfl|hg
    · exact DoubleSieve.row_residue_sound hM hrow.2 y
    · exact hc i (by omega) (by omega) y

structure Verified (M : PrimeSet) (i k x y : ℕ) : Prop where
  sound : x=prod3 i%M.modulus → y=prod3 k%M.modulus ∧
    ∀ j, i≤j → j<k → ∀ v, prod3 j+1≠v^2

theorem Verified.chunk {M : PrimeSet} (hM : M.Valid) {i k x y w : ℕ}
    (h : rows M y k i x w=true) : Verified M i (i+k) x y := by
  constructor
  intro hx
  subst x
  exact rows_sound hM h

theorem Verified.join {M : PrimeSet} {i j k x y z : ℕ}
    (hl : Verified M i j x y) (hr : Verified M j k y z) : Verified M i k x z := by
  constructor
  intro hx
  obtain ⟨hy,h1⟩ := hl.sound hx
  obtain ⟨hz,h2⟩ := hr.sound hy
  exact ⟨hz,fun t ht hk v ↦ by
    by_cases hj : t<j
    · exact h1 t ht hj v
    · exact h2 t (by omega) hk v⟩

#print axioms G_three
#print axioms Verified.chunk
end KihelGauss.ThreeSieve
