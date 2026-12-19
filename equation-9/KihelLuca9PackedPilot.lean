import Std
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
/-
Prime witness for a nonsquare. Adapts the proof pattern of BrocardKernel.negOne,
Florent Tariolle, brocard-ramanujan at 064826230832ae3fdbad50cc0b242df1a528839b,
Apache-2.0. The residue can be supplied by either product formula.
-/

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


namespace KihelLuca9
def fac : Nat → Nat
  | 0 => 1
  | k+1 => fac k * (k+1)

def prodDivPrefix (n k : Nat) : Nat :=
  (((List.range k).map Nat.succ).filter (fun d => n % d == 0)).prod

def prodNondivPrefix (n k : Nat) : Nat :=
  (((List.range k).map Nat.succ).filter (fun d => n % d != 0)).prod

theorem factorial_partition (n k : Nat) :
    fac k = prodNondivPrefix n k * prodDivPrefix n k := by
  induction k with
  | zero => rfl
  | succ k h =>
    simp only [fac, prodDivPrefix, prodNondivPrefix, List.range_succ, List.map_append,
      List.map_cons, List.map_nil, List.filter_append, List.filter_cons, List.filter_nil,
      List.prod_append] at h ⊢
    rw [h]
    by_cases hz : n % (k+1) = 0 <;> simp [hz, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem square_without_division {n y : Nat} (h : prodNondivPrefix n n + 1 = y*y) :
    (fac n + prodDivPrefix n n) * prodDivPrefix n n =
      (y * prodDivPrefix n n) * (y * prodDivPrefix n n) := by
  rw [factorial_partition n n, ← Nat.add_one_mul, h]
  ac_rfl


theorem prodNondivPrefix_succ (n k : Nat) :
    prodNondivPrefix n (k+1) =
      prodNondivPrefix n k * (if n%(k+1) = 0 then 1 else k+1) := by
  simp only [prodNondivPrefix, List.range_succ, List.map_append,
    List.map_cons, List.map_nil, List.filter_append, List.filter_cons, List.filter_nil,
    List.prod_append]
  by_cases h : n%(k+1)=0 <;> simp [h]

theorem prodNondivPrefix_dvd (n a b : Nat) (hab : a ≤ b) :
    prodNondivPrefix n a ∣ prodNondivPrefix n b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact Nat.dvd_refl _
  | succ b ih =>
    by_cases h : a = b+1
    · simp [h]
    · rw [prodNondivPrefix_succ]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

theorem multiple_block_dvd (n a r : Nat)
    (h : ∀ j, j < r → n % (6*(a+j+1)) ≠ 0) :
    6^r ∣ prodNondivPrefix n (6*(a+r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let k := 6*(a+r+1)
    have hk : k-1+1=k := by dsimp [k]; omega
    have hprefix : 6^r ∣ prodNondivPrefix n (k-1) :=
      Nat.dvd_trans (ih (fun j hj => h j (by omega)))
        (prodNondivPrefix_dvd n (6*(a+r)) (k-1) (by dsimp [k]; omega))
    have hlast : n%k ≠ 0 := h r (by omega)
    have h6 : 6 ∣ k := ⟨a+r+1,rfl⟩
    rw [show 6*(a+(r+1))=k from by dsimp [k]; omega, ← hk, prodNondivPrefix_succ]
    have hlast' : n%(k-1+1) ≠ 0 := by rw [hk]; exact hlast
    rw [ite_eq_right hlast']
    exact Nat.mul_dvd_mul hprefix (by rw [hk]; exact h6)

theorem near_end_nondiv {n d : Nat} (h₁ : d < n) (h₂ : n < 2*d) : n % d ≠ 0 := by
  intro h
  obtain ⟨c,hc⟩ := Nat.dvd_iff_mod_eq_zero.mpr h
  have hc' : c ≠ 0 ∧ c ≠ 1 := by
    constructor
    · intro he; simp [he] at hc; omega
    · intro he; simp [he] at hc; omega
  have htwo : 2 ≤ c := by omega
  have hle := Nat.mul_le_mul_left d htwo
  rw [← hc, Nat.mul_comm d 2] at hle
  omega

theorem six_pow_five_dvd (n : Nat) (hn : 1000000 ≤ n) :
    6^5 ∣ prodNondivPrefix n n := by
  let a := (n-1)/6-5
  have har : 6*(a+5) ≤ n := by dsimp [a]; omega
  apply Nat.dvd_trans (multiple_block_dvd n a 5 ?_) (prodNondivPrefix_dvd n _ _ har)
  intro j hj
  apply near_end_nondiv <;> dsimp [a] <;> omega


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

theorem prodNondivPrefix_pos (n k : Nat) : 0 < prodNondivPrefix n k := by
  induction k with
  | zero => change 0 < 1; decide
  | succ k h =>
    rw [prodNondivPrefix_succ]
    exact Nat.mul_pos h (by split <;> omega)

theorem prepare_large {n y : Nat} (hn : 1000000 ≤ n)
    (hy : prodNondivPrefix n n + 1 = y^2) :
    ∃ X : Nat, 0 < X ∧
      prodNondivPrefix n n = 4*(X*(X+1)) ∧
      8 ∣ X*(X+1) ∧ 243 ∣ X*(X+1) := by
  have hd := six_pow_five_dvd n hn
  have he := Nat.dvd_iff_mod_eq_zero.mp
    (Nat.dvd_trans (by decide : 2 ∣ 6^5) hd)
  have hy2 : 2 ≤ y := by
    have H := prodNondivPrefix_pos n n
    by_cases hz : y=0
    · simp [hz] at hy
    · by_cases ho : y=1
      · simp [ho] at hy
        omega
      · omega
  obtain ⟨X,hx,hX⟩ := split_square hy he hy2
  rw [hX] at hd
  have hs : 1944 ∣ X*(X+1) :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4)
      (show 4*1944 ∣ 4*(X*(X+1)) from hd)
  exact ⟨X,hx,hX,Nat.dvd_trans (by decide) hs,Nat.dvd_trans (by decide) hs⟩

def prodNondiv (n : Nat) : Nat :=
  prodNondivPrefix n n

theorem squareGap {b a m : Nat} (hlo : b*b < a) (hhi : a < (b+1)*(b+1)) :
    a ≠ m*m := by
  intro he
  subst a
  by_cases hm : m ≤ b
  · exact (Nat.not_lt_of_ge (Nat.mul_self_le_mul_self hm)) hlo
  · have hb : b+1 ≤ m := by omega
    exact (Nat.not_lt_of_ge (Nat.mul_self_le_mul_self hb)) hhi

theorem small {n y : Nat} (hn : n < 8) :
    prodNondiv n + 1 = y^2 ↔ (n=4 ∧ y=2) ∨ (n=5 ∧ y=5) := by
  have hn' : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rcases hn' with h|h|h|h|h|h|h|h <;> subst n
  · have H : prodNondiv 0 + 1 ≠ y*y := squareGap (b:=1) (by decide) (by decide)
    simp [H]
  · have H : prodNondiv 1 + 1 ≠ y*y := squareGap (b:=1) (by decide) (by decide)
    simp [H]
  · have H : prodNondiv 2 + 1 ≠ y*y := squareGap (b:=1) (by decide) (by decide)
    simp [H]
  · have H : prodNondiv 3 + 1 ≠ y*y := squareGap (b:=1) (by decide) (by decide)
    simp [H]
  · change 2*2 = y*y ↔ (_ ∧ _) ∨ (_ ∧ _)
    rw [Nat.mul_self_inj]
    simp [eq_comm]
  · change 5*5 = y*y ↔ (_ ∧ _) ∨ (_ ∧ _)
    rw [Nat.mul_self_inj]
    simp [eq_comm]
  · have H : prodNondiv 6 + 1 ≠ y*y := squareGap (b:=4) (by decide) (by decide)
    simp [H]
  · have H : prodNondiv 7 + 1 ≠ y*y := squareGap (b:=26) (by decide) (by decide)
    simp [H]

#print axioms square_without_division
#print axioms prepare_large
#print axioms small

def productMod (q : Nat) : List Nat → Nat
  | [] => 1%q
  | x :: xs => (x * productMod q xs)%q

theorem productMod_sound (q : Nat) (xs : List Nat) :
    productMod q xs = xs.prod % q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [productMod, ih, List.prod_cons]
    calc
      x * (xs.prod % q) % q =
          (x % q * (xs.prod % q) % q) := by
        rw [Nat.mul_mod x (xs.prod % q) q, Nat.mod_mod]
      _ = (x * xs.prod) % q := (Nat.mul_mod x xs.prod q).symm

def divisorMod (q n : Nat) : Nat :=
  productMod q (((List.range n).map Nat.succ).filter (fun d => n%d == 0))

theorem divisorMod_sound (q n : Nat) :
    divisorMod q n = prodDivPrefix n n % q := productMod_sound q _

def facMod (q : Nat) : Nat → Nat
  | 0 => 1%q
  | n+1 => (facMod q n * (n+1))%q

theorem facMod_sound (q n : Nat) : facMod q n = fac n % q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [facMod, ih, fac]
    calc
      (fac n % q * (n+1)) % q =
          (fac n % q * ((n+1)%q))%q := by
        rw [Nat.mul_mod (fac n % q) (n+1) q, Nat.mod_mod]
      _ = (fac n * (n+1)) % q := (Nat.mul_mod ..).symm

theorem square_without_division_mod {n y q : Nat} (h : prodNondiv n + 1 = y^2) :
    (divisorMod q n * (facMod q n + divisorMod q n)) % q =
      ((y * prodDivPrefix n n)^2) % q := by
  rw [facMod_sound, divisorMod_sound]
  calc
    (prodDivPrefix n n % q * (fac n % q + prodDivPrefix n n % q)) % q =
        (prodDivPrefix n n * (fac n + prodDivPrefix n n)) % q := by
      rw [Nat.mul_mod (prodDivPrefix n n % q), Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
    _ = ((y * prodDivPrefix n n)^2) % q := by
      rw [Nat.mul_comm (prodDivPrefix n n), Nat.pow_succ, Nat.pow_one,
        square_without_division (n:=n) (y:=y) (by rwa [Nat.pow_succ, Nat.pow_one] at h)]

#print axioms square_without_division_mod

end KihelLuca9

namespace KihelLuca9.FastDivisor

def divisorList (n : Nat) : List Nat :=
  ((List.range n).map Nat.succ).filter (fun d => n%d == 0)

def tauList (n : Nat) : Nat := (divisorList n).length

theorem mem_divisorList {n d : Nat} (hn : 0 < n) :
    d ∈ divisorList n ↔ d ∣ n := by
  simp only [divisorList, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · exact And.right
  · intro hd
    have hpos := Nat.pos_of_dvd_of_pos hd hn
    have hle := Nat.le_of_dvd hn hd
    exact ⟨⟨d-1, by omega, by omega⟩, hd⟩

theorem divisorList_nodup (n : Nat) : (divisorList n).Nodup := by
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun h hn => h (Nat.succ.inj hn)) List.nodup_range

theorem divisorList_div_perm {n : Nat} (hn : 0 < n) :
    ((divisorList n).map (fun d => n/d)).Perm (divisorList n) := by
  have hnd := divisorList_nodup n
  have hmap : ((divisorList n).map (fun d => n/d)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hnd
    intro a b ha hb hne he
    exact hne ((Nat.div_eq_iff_eq_of_dvd_dvd (by omega)
      ((mem_divisorList hn).mp ha) ((mem_divisorList hn).mp hb)).mp he)
  apply (List.perm_ext_iff_of_nodup hmap hnd).mpr
  intro d
  rw [List.mem_map, mem_divisorList hn]
  constructor
  · rintro ⟨d', hd', rfl⟩
    exact Nat.div_dvd_of_dvd ((mem_divisorList hn).mp hd')
  · intro hd
    exact ⟨n/d, (mem_divisorList hn).mpr (Nat.div_dvd_of_dvd hd),
      Nat.div_div_self hd (by omega)⟩

theorem product_perm {l l' : List Nat} (h : l.Perm l') : l.prod = l'.prod := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Nat.mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem pair_product (n : Nat) (l : List Nat) (h : ∀ d ∈ l, d∣n) :
    l.prod * (l.map fun d => n/d).prod = n^l.length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have hd := h d (by simp)
    have hl := ih (fun q hq => h q (by simp [hq]))
    simp only [List.prod_cons, List.map_cons, List.length_cons, Nat.pow_succ]
    calc
      d*l.prod*((n/d)*(l.map fun p => n/p).prod) =
          d*(n/d)*(l.prod*(l.map fun p => n/p).prod) := by ac_rfl
      _ = n^l.length*n := by rw [Nat.mul_div_cancel' hd, hl, Nat.mul_comm]

theorem divisor_product_squared {n : Nat} (hn : 0 < n) :
    (prodDivPrefix n n)^2 = n^(tauList n) := by
  have hp := product_perm (divisorList_div_perm hn)
  have he := pair_product n (divisorList n) (fun d hd => (mem_divisorList hn).mp hd)
  rw [hp] at he
  simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, tauList, divisorList, prodDivPrefix] using he

#print axioms divisor_product_squared
end KihelLuca9.FastDivisor

namespace KihelLuca9.FastDivisor

def candidate (n tau : Nat) : Nat :=
  n^(tau/2) * (if tau%2 == 0 then 1 else n.sqrt)

def validSquareRoot (n tau : Nat) : Bool :=
  tau%2 == 0 || n.sqrt*n.sqrt == n

theorem candidate_square {n tau : Nat} (h : validSquareRoot n tau = true) :
    (candidate n tau)^2 = n^tau := by
  have H : (if tau%2 == 0 then 1 else n.sqrt)^2 = n^(tau%2) := by
    by_cases hz : tau%2=0
    · simp [hz]
    · have h1 : tau%2=1 := by omega
      simp [validSquareRoot, h1] at h
      simpa [h1, Nat.pow_succ] using h
  calc
    (candidate n tau)^2 =
        n^(tau/2*2) * (if tau%2 == 0 then 1 else n.sqrt)^2 := by
      rw [candidate, Nat.mul_pow, ← Nat.pow_mul]
    _ = n^(tau/2*2) * n^(tau%2) := by rw [H]
    _ = n^tau := by rw [← Nat.pow_add]; congr 1; omega

theorem candidate_exact {n tau D : Nat} (hD : D^2 = n^tau)
    (h : validSquareRoot n tau = true) : candidate n tau = D := by
  apply Nat.mul_self_inj.mp
  have he := (candidate_square h).trans hD.symm
  simpa [Nat.pow_succ] using he

#print axioms candidate_exact
end KihelLuca9.FastDivisor

namespace KihelLuca9.FastDivisor
theorem candidate_eq_prod {n : Nat} (hn : 0 < n)
    (h : validSquareRoot n (tauList n) = true) :
    candidate n (tauList n) = prodDivPrefix n n :=
  candidate_exact (divisor_product_squared hn) h
end KihelLuca9.FastDivisor

namespace KihelLuca9.FastDivisor

def shortDivisorList (n : Nat) : List Nat :=
  ((List.range n.sqrt).map Nat.succ).filter (fun d => n%d == 0)

def fastTau (n : Nat) : Nat :=
  (shortDivisorList n).length + ((shortDivisorList n).filter (fun d => d*d != n)).length

theorem mem_shortDivisorList {n d : Nat} (hn : 0 < n) :
    d ∈ shortDivisorList n ↔ d ∣ n ∧ d ≤ n.sqrt := by
  simp only [shortDivisorList, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨⟨a,ha,he⟩,hd⟩
    exact ⟨hd,by omega⟩
  · rintro ⟨hd,hle⟩
    have hpos := Nat.pos_of_dvd_of_pos hd hn
    exact ⟨⟨d-1, by omega, by omega⟩, hd⟩

theorem shortDivisorList_nodup (n : Nat) : (shortDivisorList n).Nodup := by
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun h hn => h (Nat.succ.inj hn)) List.nodup_range

theorem le_sqrt_complement {n d : Nat} (hd : d ∣ n) (hbig : n.sqrt < d) :
    n/d ≤ n.sqrt := by
  by_cases H : n/d ≤ n.sqrt
  · exact H
  · have hh := Nat.mul_le_mul (by omega : n.sqrt+1 ≤ d)
      (by omega : n.sqrt+1 ≤ n/d)
    rw [Nat.mul_div_cancel' hd] at hh
    exact False.elim ((Nat.not_le_of_lt (Nat.lt_succ_sqrt n)) hh)

theorem gt_sqrt_complement_of_short_nonsquare {n d : Nat} (hn : 0 < n)
    (hd : d ∣ n) (hle : d ≤ n.sqrt) (hne : d*d ≠ n) : n.sqrt < n/d := by
  by_cases H : n/d ≤ n.sqrt
  · have eq : d*(n/d) = n := Nat.mul_div_cancel' hd
    have htop : n ≤ n.sqrt*n.sqrt := by
      have hmul := Nat.mul_le_mul hle H
      rwa [eq] at hmul
    have hs : n.sqrt*n.sqrt = n := Nat.le_antisymm (Nat.sqrt_le n) htop
    have hh : d = n.sqrt := by
      by_cases EQ : d=n.sqrt
      · exact EQ
      · have hlt : d < n.sqrt := by omega
        have hp := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) hn
        have hbad := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hp)
          (Nat.mul_le_mul_left n.sqrt H)
        rw [eq,hs] at hbad
        omega
    exact False.elim (hne (hh ▸ hs))
  · omega

theorem fastTau_eq {n : Nat} (hn : 0 < n) : fastTau n = tauList n := by
  let p := fun d : Nat => decide (d ≤ n.sqrt)
  let lo := (divisorList n).filter p
  let hi := (divisorList n).filter (fun d => !p d)
  let slo := shortDivisorList n
  let shi := slo.filter (fun d => d*d != n)
  have hlo : lo.Perm slo := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter p (divisorList_nodup n))
      (shortDivisorList_nodup n)).mpr
    intro d
    simp [p,mem_shortDivisorList hn,mem_divisorList hn]
  have hhi : (hi.map (fun d => n/d)).Perm shi := by
    have hnd : (hi.map (fun d => n/d)).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter (fun d => !p d) (divisorList_nodup n))
      intro a b ha hb hne he
      exact hne ((Nat.div_eq_iff_eq_of_dvd_dvd (by omega)
        ((mem_divisorList hn).mp (List.mem_filter.mp ha).1)
        ((mem_divisorList hn).mp (List.mem_filter.mp hb).1)).mp he)
    apply (List.perm_ext_iff_of_nodup hnd
      (List.Pairwise.filter _ (shortDivisorList_nodup n))).mpr
    intro d
    simp only [hi, List.mem_map, List.mem_filter, mem_divisorList hn,
      mem_shortDivisorList hn, p, Bool.not_eq_true', decide_eq_false_iff_not,
      bne_iff_ne, Nat.not_le]
    constructor
    · rintro ⟨e, ⟨he,hbig⟩, rfl⟩
      have hh := le_sqrt_complement he hbig
      have hndvd := Nat.div_dvd_of_dvd he
      have hpos := Nat.pos_of_dvd_of_pos hndvd hn
      have hex : n/e < e := by omega
      have hlt := Nat.mul_lt_mul_of_pos_right hex hpos
      rw [Nat.mul_div_cancel' he] at hlt
      exact ⟨⟨hndvd,hh⟩,Nat.ne_of_lt hlt⟩
    · rintro ⟨⟨hd,hle⟩,hne⟩
      exact ⟨n/d,⟨Nat.div_dvd_of_dvd hd,gt_sqrt_complement_of_short_nonsquare hn hd hle hne⟩,
        Nat.div_div_self hd (by omega)⟩
  have H := (List.filter_append_perm p (divisorList n)).length_eq
  have H1 := hlo.length_eq
  have H2 := hhi.length_eq
  simp only [List.length_map] at H2
  change lo.length = slo.length at H1
  change hi.length = shi.length at H2
  have H3 : lo.length+hi.length=tauList n := by simpa [lo,hi,tauList] using H
  change slo.length+shi.length=tauList n
  omega

#print axioms fastTau_eq
end KihelLuca9.FastDivisor

namespace KihelLuca9.FastDivisor

def countShort (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => countShort n k + (if n%(k+1)==0 then (if (k+1)*(k+1)==n then 1 else 2) else 0)

def shortPrefix (n k : Nat) : List Nat :=
    ((List.range k).map Nat.succ).filter (fun d => n%d == 0)

theorem countShort_sound (n k : Nat) :
    countShort n k = (shortPrefix n k).length +
        ((shortPrefix n k).filter (fun d => d*d != n)).length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [countShort, ih]
    simp only [shortPrefix, List.range_succ, List.map_append,
      List.map_cons, List.map_nil, List.filter_append, List.filter_cons, List.filter_nil,
      List.length_append]
    by_cases h : n%(k+1)=0 <;> by_cases he : (k+1)*(k+1)=n <;> simp [h,he] <;> omega

theorem countShort_correct {n : Nat} (hn : 0 < n) :
    countShort n n.sqrt = tauList n :=
  (countShort_sound n n.sqrt).trans (fastTau_eq hn)

theorem countCandidate_eq_prod {n : Nat} (hn : 0 < n)
    (h : validSquareRoot n (countShort n n.sqrt) = true) :
    candidate n (countShort n n.sqrt) = prodDivPrefix n n := by
  rw [countShort_correct hn] at h ⊢
  exact candidate_eq_prod hn h

#print axioms countShort_correct
#print axioms countCandidate_eq_prod
end KihelLuca9.FastDivisor


namespace KihelLuca9.FastDivisor

theorem product_injective_on_divisor_pairs {m n a b c d : Nat}
    (_hm : 0 < m) (hn : 0 < n) (hc : Nat.Coprime m n)
    (ha : a ∣ m) (hb : b ∣ n) (ha' : c ∣ m) (hb' : d ∣ n)
    (he : a*b = c*d) : a=c ∧ b=d := by
  have H1 := (hc.coprime_dvd_left ha).coprime_dvd_right hb'
  have H2 := (hc.coprime_dvd_left ha').coprime_dvd_right hb
  have hd_b : d ∣ b := H1.symm.dvd_of_dvd_mul_left (by rw [he]; exact Nat.dvd_mul_left d c)
  have hb_d : b ∣ d := H2.symm.dvd_of_dvd_mul_left (by rw [← he]; exact Nat.dvd_mul_left b a)
  have hh : b=d := Nat.dvd_antisymm hb_d hd_b
  have hp := Nat.pos_of_dvd_of_pos hb hn
  exact ⟨Nat.eq_of_mul_eq_mul_right hp (by simpa [← hh] using he),hh⟩

theorem length_divisor_products (as : List Nat) (bs : List Nat) :
    (as.flatMap fun a => bs.map fun b => a*b).length = as.length*bs.length := by
  induction as with
  | nil => simp
  | cons a as hi => simp [hi, Nat.add_mul, Nat.add_comm]

theorem tau_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n) (hc : Nat.Coprime m n) :
    tauList (m*n) = tauList m * tauList n := by
  let as := divisorList m
  let bs := divisorList n
  let ps := as.flatMap fun a => bs.map fun b => a*b
  have hnd : ps.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a ha
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp
        (fun h he => h (Nat.eq_of_mul_eq_mul_left
          (Nat.pos_of_dvd_of_pos ((mem_divisorList hm).mp ha) hm) he))
        (divisorList_nodup n)
    · apply List.Pairwise.imp_of_mem _ (divisorList_nodup m)
      intro a c ha hc' hne x hx y hy he
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
      exact hne (product_injective_on_divisor_pairs hm hn hc ((mem_divisorList hm).mp ha)
        ((mem_divisorList hn).mp hb) ((mem_divisorList hm).mp hc') ((mem_divisorList hn).mp hd) he).1
  have H : ps.Perm (divisorList (m*n)) := by
    apply (List.perm_ext_iff_of_nodup hnd (divisorList_nodup (m*n))).mpr
    intro k
    simp only [ps, as, bs, List.mem_flatMap, List.mem_map, mem_divisorList hm,
      mem_divisorList hn, mem_divisorList (Nat.mul_pos hm hn), Nat.dvd_mul]
    constructor
    · rintro ⟨a,ha,b,hb,he⟩; exact ⟨a,b,ha,hb,he⟩
    · rintro ⟨a,b,ha,hb,he⟩; exact ⟨a,ha,b,hb,he⟩
  exact H.length_eq.symm.trans (length_divisor_products as bs)

#print axioms tau_mul
end KihelLuca9.FastDivisor

namespace KihelLuca9.FastDivisor

def PrimeLike (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d=1 ∨ d=p

theorem divisor_small_or_complement_small {p d : Nat} (hd : d ∣ p) :
    d ≤ p.sqrt ∨ p/d ≤ p.sqrt := by
  by_cases H : d ≤ p.sqrt
  · exact Or.inl H
  · exact Or.inr (le_sqrt_complement hd (by omega))

def trialPrime (p : Nat) : Bool :=
  1<p && (List.range' 2 (p.sqrt-1)).all (fun d => p%d != 0)

theorem trialPrime_sound {p : Nat} (h : trialPrime p = true) : PrimeLike p := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    bne_iff_ne] at h
  obtain ⟨hp, hs⟩ := h
  refine ⟨hp,?_⟩
  intro d hd
  by_cases h1 : d=1
  · exact Or.inl h1
  · by_cases he : d=p
    · exact Or.inr he
    · have hpos := Nat.pos_of_dvd_of_pos hd (by omega : 0<p)
      have hd2 : 2 ≤ d := by omega
      have hdp := Nat.div_dvd_of_dvd hd
      have hdp0 := Nat.pos_of_dvd_of_pos hdp (by omega : 0<p)
      have hpdiv : p/d ≠ 1 := by
        intro heq
        have hprod := Nat.mul_div_cancel' hd
        rw [heq, Nat.mul_one] at hprod
        exact he hprod
      have hdp2 : 2 ≤ p/d := by omega
      obtain hsmall | hsmall := divisor_small_or_complement_small hd
      · have hm : d ∈ List.range' 2 (p.sqrt-1) := by
          apply List.mem_range'_1.mpr; omega
        exact False.elim (hs d hm (Nat.dvd_iff_mod_eq_zero.mp hd))
      · have hm : p/d ∈ List.range' 2 (p.sqrt-1) := by
          apply List.mem_range'_1.mpr; omega
        exact False.elim (hs (p/d) hm (Nat.dvd_iff_mod_eq_zero.mp hdp))

theorem dvd_primeLike_pow {p k d : Nat} (hp : PrimeLike p) :
    d ∣ p^k ↔ ∃ j, j ≤ k ∧ d = p^j := by
  constructor
  · intro hd
    induction k generalizing d with
    | zero =>
      rw [Nat.pow_zero] at hd
      exact ⟨0, by omega, by simpa using Nat.dvd_one.mp hd⟩
    | succ k ih =>
      rw [Nat.pow_succ, Nat.dvd_mul] at hd
      obtain ⟨d₁,d₂,h₁,h₂,rfl⟩ := hd
      obtain ⟨i,hi,rfl⟩ := ih h₁
      obtain rfl | rfl := hp.2 d₂ h₂
      · exact ⟨i,by omega,by simp⟩
      · exact ⟨i+1,by omega,by rw [Nat.pow_succ]⟩
  · rintro ⟨j,hj,rfl⟩
    exact Nat.pow_dvd_pow p hj

theorem tau_primeLike_pow {p k : Nat} (hp : PrimeLike p) :
    tauList (p^k) = k+1 := by
  let L := (List.range (k+1)).map (fun i => p^i)
  have hn : 0 < p^k := Nat.pow_pos (by have := hp.1; omega)
  have hL : L.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro a b hneq he
    by_cases hlt : a<b
    · exact Nat.ne_of_lt (Nat.pow_lt_pow_right hp.1 hlt) he
    · have hh : b<a := by omega
      exact Nat.ne_of_lt (Nat.pow_lt_pow_right hp.1 hh) he.symm
  have H : (divisorList (p^k)).Perm L := by
    apply (List.perm_ext_iff_of_nodup (divisorList_nodup _) hL).mpr
    intro d
    simp only [L, mem_divisorList hn, dvd_primeLike_pow hp, List.mem_map, List.mem_range]
    exact exists_congr (fun i => by omega)
  simpa [tauList,L] using H.length_eq

#print axioms trialPrime_sound
#print axioms tau_primeLike_pow
end KihelLuca9.FastDivisor

namespace KihelLuca9.FastDivisor

theorem sqrt_lt_self_of_one_lt {n : Nat} (hn : 1 < n) :
    n.sqrt < n := by
  by_cases h : n.sqrt < n
  · exact h
  · have hh : n ≤ n.sqrt := by omega
    have H := Nat.le_trans (Nat.mul_self_le_mul_self hh) (Nat.sqrt_le n)
    have hlt := Nat.mul_lt_mul_of_pos_left hn (by omega : 0<n)
    rw [Nat.mul_one] at hlt
    omega

theorem trialPrime_complete {p : Nat} (hp : PrimeLike p) : trialPrime p = true := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    bne_iff_ne, List.mem_range'_1]
  refine ⟨hp.1,?_⟩
  intro d hd he
  have H := hp.2 d (Nat.dvd_iff_mod_eq_zero.mpr he)
  have hs := sqrt_lt_self_of_one_lt hp.1
  omega

theorem exists_primeLike_dvd (n : Nat) (hn : 1 < n) : ∃ p, PrimeLike p ∧ p∣n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : PrimeLike n
    · exact ⟨n,h,Nat.dvd_refl _⟩
    · have hnot : ¬∀ d, d∣n → d=1 ∨ d=n := fun H => h ⟨hn,H⟩
      obtain ⟨d,hd⟩ := Classical.not_forall.mp hnot
      obtain ⟨hc,he⟩ := Classical.not_imp.mp hd
      have hpos := Nat.pos_of_dvd_of_pos hc (by omega : 0<n)
      have hle := Nat.le_of_dvd (by omega : 0<n) hc
      obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpd hc⟩

def smallPrimes : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem smallPrimes_checked :
    smallPrimes = (List.range' 2 999).filter trialPrime := by decide +kernel

theorem smallPrimes_covers {p : Nat} (hp : PrimeLike p) (h1000 : p ≤ 1000) :
    p ∈ smallPrimes := by
  rw [smallPrimes_checked]
  exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hp.1,by omega⟩,trialPrime_complete hp⟩

def checkedPrime (p : Nat) : Bool :=
  if p ≤ 1000 then smallPrimes.contains p
  else p < 1002001 && smallPrimes.all (fun d => p%d != 0)

theorem checkedPrime_sound {p : Nat} (h : checkedPrime p = true) : PrimeLike p := by
  unfold checkedPrime at h
  split at h
  · have hm : p ∈ smallPrimes := by simpa using h
    rw [smallPrimes_checked] at hm
    exact trialPrime_sound (List.mem_filter.mp hm).2
  · rename_i hbig
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,bne_iff_ne] at h
    obtain ⟨hlim, hn⟩ := h
    have hp : 1 < p := by omega
    refine ⟨hp,?_⟩
    intro d hd
    by_cases h1 : d=1
    · exact Or.inl h1
    · by_cases he : d=p
      · exact Or.inr he
      · have hd1 := Nat.pos_of_dvd_of_pos hd (by omega : 0<p)
        have hdp := Nat.div_dvd_of_dvd hd
        have hdp1 := Nat.pos_of_dvd_of_pos hdp (by omega : 0<p)
        have hpdiv : p/d ≠ 1 := by
          intro heq
          have hprod := Nat.mul_div_cancel' hd
          rw [heq, Nat.mul_one] at hprod
          exact he hprod
        have hsq : p.sqrt ≤ 1000 := by
          by_cases H : p.sqrt ≤ 1000
          · exact H
          · have hh := Nat.mul_self_le_mul_self (by omega : 1001 ≤ p.sqrt)
            have hh' := Nat.le_trans hh (Nat.sqrt_le p)
            omega
        have kill : ∀ a, 1 < a → a ≤ p.sqrt → a ∣ p → False := by
          intro a ha has had
          obtain ⟨r, hr, hra⟩ := exists_primeLike_dvd a ha
          have hrle := Nat.le_of_dvd (by omega : 0<a) hra
          exact hn r (smallPrimes_covers hr (by omega))
            (Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hra had))
        obtain hs | hs := divisor_small_or_complement_small hd
        · exact False.elim (kill d (by omega) hs hd)
        · exact False.elim (kill (p/d) (by omega) hs hdp)

#print axioms checkedPrime_sound
end KihelLuca9.FastDivisor

namespace KihelLuca9.FastDivisor

theorem dvd_list_prod_of_mem {a : Nat} {xs : List Nat} (h : a ∈ xs) :
    a ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hm) (Nat.dvd_mul_left _ _)

def smallPrimorial : Nat := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

theorem smallPrimorial_eq : smallPrimorial = smallPrimes.prod := by decide +kernel

def checkedPrimeGcd (p : Nat) : Bool :=
  if p ≤ 1000 then smallPrimes.contains p
  else p < 1002001 && p.gcd smallPrimorial == 1

theorem checkedPrimeGcd_sound {p : Nat} (h : checkedPrimeGcd p = true) : PrimeLike p := by
  apply checkedPrime_sound
  by_cases hp : p ≤ 1000
  · simpa [checkedPrime, checkedPrimeGcd, hp] using h
  · simp only [checkedPrimeGcd, hp, ite_false, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    simp only [checkedPrime, hp, ite_false, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, bne_iff_ne]
    refine ⟨h.1,?_⟩
    intro q hq he
    have H := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr he) (dvd_list_prod_of_mem hq)
    rw [← smallPrimorial_eq] at H
    rw [h.2] at H
    have H' := Nat.dvd_one.mp H
    rw [smallPrimes_checked] at hq
    have hq' := List.mem_range'_1.mp (List.mem_filter.mp hq).1
    omega

#print axioms checkedPrimeGcd_sound
end KihelLuca9.FastDivisor

namespace KihelLuca9.FastDivisor

def factorRadix : Nat := 33554432

def evalFactors : Nat → Nat → Option (Nat × Nat)
  | 0, w => if w=0 then some (1,1) else none
  | fuel+1, w => if w=0 then some (1,1) else
      let code := w%factorRadix
      let p := code/32
      let e := code%32
      match evalFactors fuel (w/factorRadix) with
      | none => none
      | some (m,t) =>
        if checkedPrimeGcd p && 0<e && Nat.gcd (p^e) m == 1
        then some (p^e*m,(e+1)*t) else none

theorem evalFactors_sound {fuel w n t : Nat}
    (h : evalFactors fuel w = some (n,t)) : 0 < n ∧ tauList n = t := by
  induction fuel generalizing w n t with
  | zero =>
    simp only [evalFactors] at h
    split at h <;> (try contradiction)
    obtain ⟨rfl,rfl⟩ := Option.some.inj h |> Prod.mk.inj
    decide
  | succ fuel ih =>
    simp only [evalFactors] at h
    split at h
    · obtain ⟨rfl,rfl⟩ := Option.some.inj h |> Prod.mk.inj
      decide
    · split at h
      · contradiction
      · rename_i m tm H
        split at h
        · rename_i Hcheck
          obtain ⟨rfl,rfl⟩ := Option.some.inj h |> Prod.mk.inj
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at Hcheck
          obtain ⟨⟨hc,_⟩,hg⟩ := Hcheck
          have hp := checkedPrimeGcd_sound hc
          have hx : 0 < (w%factorRadix/32)^(w%factorRadix%32) :=
            Nat.pow_pos (by have := hp.1; omega)
          obtain ⟨hm,ht⟩ := ih H
          refine ⟨Nat.mul_pos hx hm,?_⟩
          rw [tau_mul hx hm (Nat.coprime_iff_gcd_eq_one.mpr hg), tau_primeLike_pow hp,ht]
        · contradiction

theorem evalFactors_candidate {fuel word n t : Nat}
    (hF : evalFactors fuel word = some (n,t))
    (hR : validSquareRoot n t = true) :
    candidate n t = prodDivPrefix n n := by
  obtain ⟨hn,ht⟩ := evalFactors_sound hF
  rw [← ht] at hR ⊢
  exact candidate_eq_prod hn hR

#print axioms evalFactors_candidate
end KihelLuca9.FastDivisor
namespace Kihel.Certificate.StatefulWide

def radix : Nat := 2^256

def scan (test : Nat → Nat → Nat → Bool) (step : Nat → Nat → Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, x, _, y => x == y
  | k+1, n, x, w, y => test n x (w % radix) &&
      scan test step k (n+1) (step n x) (w / radix) y

def Safe (Inv : Nat → Nat → Prop) (P : Nat → Prop) (start stop x y : Nat) : Prop :=
  Inv start x → Inv stop y ∧ ∀ i, start ≤ i → i < stop → P i

inductive Cover (test : Nat → Nat → Nat → Bool) (step : Nat → Nat → Nat) :
    Nat → Nat → Nat → Nat → Prop
  | chunk (start len x w y : Nat) (ok : scan test step len start x w y = true) :
      Cover test step start (start+len) x y
  | join {start mid stop x y z : Nat} :
      Cover test step start mid x y → Cover test step mid stop y z →
      Cover test step start stop x z

theorem scan_sound
    {test : Nat → Nat → Nat → Bool} {step : Nat → Nat → Nat}
    {Inv : Nat → Nat → Prop} {P : Nat → Prop}
    (hstep : ∀ i x, Inv i x → Inv (i+1) (step i x))
    (htest : ∀ i x w, Inv i x → test i x w = true → P i)
    {k n x w y : Nat} (ok : scan test step k n x w y = true) :
    Safe Inv P n (n+k) x y := by
  induction k generalizing n x w with
  | zero =>
    simp only [scan, beq_iff_eq] at ok
    intro hx
    refine ⟨ok ▸ hx, ?_⟩
    intro i hi hj
    omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at ok
    intro hx
    obtain ⟨hy, htail⟩ := ih ok.2 (hstep n x hx)
    rw [show n+(k+1)=n+1+k by omega]
    refine ⟨hy, ?_⟩
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact htest n x (w % radix) hx ok.1
    · exact htail i (by omega) hj

theorem Cover.sound
    {test : Nat → Nat → Nat → Bool} {step : Nat → Nat → Nat}
    {Inv : Nat → Nat → Prop} {P : Nat → Prop}
    (hstep : ∀ i x, Inv i x → Inv (i+1) (step i x))
    (htest : ∀ i x w, Inv i x → test i x w = true → P i)
    {start stop x y : Nat} (h : Cover test step start stop x y) :
    Safe Inv P start stop x y := by
  induction h with
  | chunk start len x w y ok => exact scan_sound hstep htest ok
  | @join start mid stop x y z _ _ ih1 ih2 =>
    intro hx
    obtain ⟨hy, h1⟩ := ih1 hx
    obtain ⟨hz, h2⟩ := ih2 hy
    refine ⟨hz, ?_⟩
    intro i hi hj
    rcases Nat.lt_or_ge i mid with hm | hm
    · exact h1 i hi hm
    · exact h2 i hm hj

#print axioms Cover.sound
end Kihel.Certificate.StatefulWide
namespace KihelLuca9.Packed

open Kihel.Certificate.StatefulWide

def primes : List Nat :=
    [1000003,1000039,1000099,1000151,1000159,1000171,1000183,
      1000187,1000199,1000211,1000231,1000291,1000303,1000367,
      1000403,1000423,1000427,1000507,1000547,1000579,1000619,1000639]

def M : Nat := 1006759336133043655779547149156438935036978097107934369798609631967457694174354925505846639412049633527695358089507957498218666457689

theorem M_eq : M = primes.prod := by decide +kernel

def primeFor (w : Nat) : Nat := (primes[w%32]?).getD 0




def testFactors (n x w : Nat) : Bool :=
  let v := w % 4294967296
  let p := primeFor v
  let a := v / 32
  match KihelLuca9.FastDivisor.evalFactors 7 (w/4294967296) with
  | none => false
  | some (m,t) =>
    let d := KihelLuca9.FastDivisor.candidate n t % p
    n==m && KihelLuca9.FastDivisor.validSquareRoot n t &&
      2 < p && p%4 == 3 && 0<a && a<p && (a*a+d*(d+x%p))%p == 0

def step (n x : Nat) : Nat := (x*(n+1))%M

theorem fact_step (i x : Nat) (hx : x = facMod M i) :
    step i x = facMod M (i+1) := by
  rw [hx]; rfl


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem pilot : Cover testFactors step 999936 1000000 329585887143697935079831385114657378353677999474941494450176179230125088315969315536809693545662859283431266220535482979744220153931 279296719547049743101922236296477710842795499010912793642735883764089922609897179680791432073826529866207716285435630249984345444390 :=
  .chunk 999936 64 329585887143697935079831385114657378353677999474941494450176179230125088315969315536809693545662859283431266220535482979744220153931 0x4a10000d080005840001c200006300a3384000000000000000000000000000000000000000003f880007c20000410143aee000000000000000000000000000000000000000000000014a42005ea101954f800000000000000000000000000000000001f3080053840000c2000042012fc74300000000000000000000000000000000000000000000c34fc20000a101d21b83000000000000000000000000000000000000002a75840005c2000041013ccf61000000000000000000000000000000000000000000014584c20000610052aac00000000000000000000000000000000000000004fb840001c40000430181ee210000000000000000000000000000000000000001f284000ec2000221006a056000000000000000000000000000021e100029080002840000c4000041012be020000000000000000000000000000000000000000000003365c2000261008e9a60000000000000000000000000000000000000002c63840002c2000042019a6a81000000000000000000000000000000000000000288840040420000610060ee63000000000000000000000000000000000000004b1e8400034200004101e20a820000000000000000000000000000000000000037cd840001c20000a10051b6000000000000000000000000000000000000fb080029840000c20000440163bca000000000000000000000000000000000000000000000000001e845e10002f702000000000000000000000000000000000000000c5c840013c200004100cf48a0000000000000000000000000000000000000000000006c814200006201cacb820000000000000000000000000000000000000061a784000142000042013af30200000000000000000000000000000000000000000000000001e8456101d2fc8300000000000000000000000000066a10001d080003840000c200004101cf67a20000000000000000000000000000000000000000000058c6c200016101dbab2200000000000000000000000000000000000000010584003bc20000430059b2c10000000000000000000000000000000000c708002184000144000061006a4f60000000000000000000000000000000000000003971840004420000410028d1e000000000000000000000000000000000000000003084000f420001a2015c86600000000000000000000000000000000000c5080017840000c600004200e40062000000000000000000000000000000000000000c21840005c20000e100fce7a10000000000000000000000000000000001150800098800014200004100b37201000000000000000000000000000000000000000000014582c200006101ce84a0000000000000000000000000000000000000000000001e8442000045010b1fa3000000000000000000000000000000000000000000001f80420003e1000e73a000000000000000000000000000011610006d080005840000c200004101acf56200000000000000000000000000000000000000091584000ac20000a1017757c00000000000000000000000000000000001f7080023840001c2000042002781200000000000000000000000000000000000000001958400224200006201df3d41000000000000000000000000000000000000001a648400094200004101d063c000000000000000000000000000000000000000000000000001e84321000cb78000000000000000000000000000050210000d080002840000c200004301db2ce000000000000000000000000000000000000000000000000001e842e1001e3ac000000000000000000000000000000000000000000001e842c2000041007be4c0000000000000000000000000000000000af1080008840001c200006100ed8bc100000000000000000000000000000000000000000000f4214200004200334ac0000000000000000000000000000000000000002382840002c20000a101e451e00000000000000000000000000000000002f9080024840000c400004101717ce000000000000000000000000000000000000000000000000001e8422100c70143000000000000000000000000000000000000000000003d08420000440192832000000000000000000000000000000000014b08001a840004c200006101e2ad02000000000000000000000000000000000b29080003840001440000410152d9e200000000000000000000000000000000000000000000000a420003a300857bc0000000000000000000000000000000000e2708000b840000c20000420068ea82000000000000000000000000000000000000000000004b1dc20001a1016d144000000000000000000000000000000000000000000001e8414200004100a986a000000000000000000000000000000000000000019b8400014200006501d30240000000000000000000000000000000000000000204840002c400004301b6ca600000000000000000000000000000000000000000000013edc20000e201d297e0000000000000000000000000000000000000014580840000c200004101d48b000000000000000000000000000000000000000000000001b14200482101c0bd800000000000000000000000000000000000ad0800088800014200004201474e0100000000000000000000000000000000000000045e84002542000061005bd6a000000000000000000000000000000000000000000001e84042000041002f97600000000000000000000000000000000000000000000008a442000e2101b5972100000000000000000000000000000000001f080003840000c4000049012fb020 279296719547049743101922236296477710842795499010912793642735883764089922609897179680791432073826529866207716285435630249984345444390 (by decide +kernel)

#print axioms pilot

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem primes_checked : primes.all KihelLuca9.FastDivisor.checkedPrimeGcd = true := by
  decide +kernel

theorem mem_primeFor {w : Nat} (hp : 2 < primeFor w) : primeFor w ∈ primes := by
  unfold primeFor at ⊢ hp
  cases h : primes[w%32]? with
  | none => simp [h] at hp
  | some p =>
    simp only [Option.getD_some]
    exact List.mem_iff_getElem?.mpr ⟨_,h⟩

theorem testFactors_sound {n x w y : Nat} (hx : x = facMod M n)
    (ok : testFactors n x w = true) (hs : prodNondiv n + 1 = y^2) : False := by
  let v := w % 4294967296
  let p := primeFor v
  let a := v/32
  cases hF : KihelLuca9.FastDivisor.evalFactors 7 (w/4294967296) with
  | none => simp [testFactors,hF] at ok
  | some mt =>
    obtain ⟨m,t⟩ := mt
    let d := KihelLuca9.FastDivisor.candidate n t % p
    have H :
        (n==m && KihelLuca9.FastDivisor.validSquareRoot n t &&
          2<p && p%4 == 3 && 0<a && a<p && (a*a+d*(d+x%p))%p == 0) = true := by
      simpa only [testFactors,hF] using ok
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at H
    obtain ⟨⟨⟨⟨⟨⟨hN,hroot⟩,hp2⟩,hp3⟩,ha0⟩,hap⟩,hcheck⟩ := H
    have hd : d = divisorMod p n := by
      dsimp [d]
      have h := KihelLuca9.FastDivisor.evalFactors_candidate (hN.symm ▸ hF) hroot
      rw [h,divisorMod_sound]
    have hmem := mem_primeFor hp2
    have hprime := KihelLuca9.FastDivisor.checkedPrimeGcd_sound
        (List.all_eq_true.mp primes_checked p hmem)
    have hpr : p.Prime := Nat.prime_def.mpr ⟨hprime.1,hprime.2⟩
    have hpM : p ∣ M := by
      rw [M_eq]
      exact KihelLuca9.FastDivisor.dvd_list_prod_of_mem hmem
    have hfp : x%p = facMod p n := by
      rw [hx,facMod_sound,facMod_sound,Nat.mod_mod_of_dvd _ hpM]
    rw [hd,hfp,Nat.add_comm (divisorMod p n) (facMod p n)] at hcheck
    have hres := square_without_division_mod (q:=p) hs
    rw [Nat.add_mod (a*a),hres] at hcheck
    have hcert : (((y * prodDivPrefix n n)^2 + a^2) % p = 0) := by
      rw [Nat.add_comm,Nat.add_mod,Nat.pow_succ a,Nat.pow_one a]
      exact hcheck
    exact Kihel.Certificate.witness_square p _ _ a hpr hp3 hp2 ha0 hap rfl hcert _ rfl

theorem pilot_applied {n y : Nat} (hlo : 999936 ≤ n) (hhi : n < 1000000)
    (hstart : facMod M 999936 =
       329585887143697935079831385114657378353677999474941494450176179230125088315969315536809693545662859283431266220535482979744220153931) :
    prodNondiv n + 1 ≠ y^2 := by
  have H := Kihel.Certificate.StatefulWide.Cover.sound
    (Inv := fun i x => x = facMod M i)
    (P := fun i => ∀ y, prodNondiv i+1 ≠ y^2)
    fact_step (fun i x w hx h y hy => testFactors_sound hx h hy) pilot
  exact (H hstart.symm).2 n hlo hhi y

#print axioms testFactors_sound
#print axioms pilot_applied

/-- Soundness of a complete certificate, once every block has been checked and joined. -/
theorem finite_of_cover {last : Nat} (cov : Cover testFactors step 8 1000000 40320 last)
    {n y : Nat} (hlo : 8 ≤ n) (hhi : n < 1000000) :
    prodNondiv n + 1 ≠ y^2 := by
  have H := Kihel.Certificate.StatefulWide.Cover.sound
    (Inv := fun i x => x = facMod M i)
    (P := fun i => ∀ y, prodNondiv i+1 ≠ y^2)
    fact_step (fun i x w hx h y hy => testFactors_sound hx h hy) cov
  exact (H (by decide +kernel)).2 n hlo hhi y

#print axioms finite_of_cover
end KihelLuca9.Packed
