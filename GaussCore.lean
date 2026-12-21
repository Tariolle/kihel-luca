module

/- Elementary product and block lemmas for the Gauss factorial.
Uses the original Kihel--Luca (10) reduced factorial on the diagonal. -/
public import KihelBranches
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KihelGauss
open Finset Nat
open scoped BigOperators Nat

def G (n d : ℕ) : ℕ := ∏ k ∈ (Icc 1 n).filter (fun k ↦ Nat.Coprime k d), k
def idx (n d : ℕ) : Finset ℕ := (Ioc 0 n).filter (fun k ↦ d.Coprime k)

lemma mem_idx {n d k : ℕ} : k∈idx n d ↔ 0<k ∧ k≤n ∧ d.Coprime k := by
  simp [idx,and_assoc]
lemma G_eq (n d : ℕ) : G n d = ∏ k ∈ idx n d, k := by
  unfold G
  congr 1
  ext k
  rw [mem_idx,mem_filter,mem_Icc,Nat.coprime_comm]
  omega
lemma G_pos (n d : ℕ) : 0 < G n d := by
  rw [G_eq]
  exact prod_pos fun k hk ↦ (mem_idx.mp hk).1
lemma G_diag (n : ℕ) : G n n = Kihel.Reduced.R n := by rw [G_eq]; rfl

def rad (d : ℕ) : ℕ := ∏ p ∈ d.primeFactors, p

lemma rad_sqfree (d : ℕ) : Squarefree (rad d) := Nat.squarefree_prod_primeFactors _
lemma rad_dvd (d : ℕ) : rad d ∣ d := Nat.prod_primeFactors_dvd _
lemma rad_pos (d : ℕ) : 0 < rad d := Nat.pos_of_ne_zero (rad_sqfree d).ne_zero
lemma rad_primeFactors (d : ℕ) : (rad d).primeFactors = d.primeFactors :=
  Nat.primeFactors_prod_primeFactors _
lemma prime_dvd_rad_iff {d p : ℕ} (hd : 0<d) (hp : p.Prime) :
    p ∣ rad d ↔ p ∣ d := by
  have h1 : p ∈ (rad d).primeFactors ↔ p ∣ rad d := by
    simp [Nat.mem_primeFactors_of_ne_zero (rad_pos d).ne',hp]
  have h2 : p ∈ d.primeFactors ↔ p ∣ d := by
    simp [Nat.mem_primeFactors_of_ne_zero hd.ne',hp]
  rw [← h1, rad_primeFactors, h2]

lemma coprime_rad {d k : ℕ} (hd : 0<d) : (rad d).Coprime k ↔ d.Coprime k := by
  constructor
  · intro h
    by_contra ht
    obtain ⟨p,hp,hpd,hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp ht
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,(prime_dvd_rad_iff hd hp).mpr hpd,hpk⟩) h
  · exact fun h ↦ h.coprime_dvd_left (rad_dvd d)

lemma G_rad {n d : ℕ} (hd : 0<d) : G n d = G n (rad d) := by
  rw [G_eq,G_eq]
  congr 1
  ext k
  simp [mem_idx,coprime_rad hd]

lemma G_one (n : ℕ) : G n 1 = n.factorial := by
  rw [G_eq,← Finset.prod_Ico_id_eq_factorial]
  congr 1
  ext k
  rw [mem_idx,mem_Ico]
  constructor
  · intro h; exact ⟨by omega,by omega⟩
  · intro h; exact ⟨by omega,by omega,Nat.coprime_one_left _⟩

lemma idx_diag (d : ℕ) : idx d d = Kihel.Reduced.indices d := rfl
lemma card_diag {d : ℕ} (hd : 0<d) : (idx d d).card = d.totient := by
  rcases Nat.eq_or_lt_of_le hd with he | he
  · rw [← he]; decide
  · exact Kihel.Reduced.card_indices he

private def place (d : ℕ) (u : ℕ × ℕ) : ℕ := u.1*d+u.2
private def grid (t d : ℕ) : Finset (ℕ × ℕ) := (range t).product (idx d d)

private lemma place_mem {t d : ℕ} {u : ℕ × ℕ} (hu : u∈grid t d) :
    place d u ∈ idx (t*d) d := by
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  obtain ⟨hb0,hbd,hbc⟩ := mem_idx.mp hb
  have ha' := mem_range.mp ha
  have hl := Nat.mul_le_mul_right d (show u.1+1≤t by omega)
  rw [Nat.add_mul,one_mul] at hl
  refine mem_idx.mpr ⟨by unfold place; omega,by unfold place; omega,?_⟩
  exact (Nat.coprime_mul_right_add_right d u.2 u.1).mpr hbc

private lemma place_inj {t d : ℕ} (hd : 0<d) : Set.InjOn (place d) ↑(grid t d) := by
  intro u hu v hv he
  have hu' := mem_idx.mp (mem_product.mp (show u∈grid t d from hu)).2
  have hv' := mem_idx.mp (mem_product.mp (show v∈grid t d from hv)).2
  have fac (a b : ℕ) (hb : 0<b) (hb' : b≤d) :
      (a*d+b-1)/d=a := by
    rw [show a*d+b-1=(b-1)+d*a by rw [Nat.mul_comm d a]; omega,
      Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt (by omega : b-1<d),zero_add]
  have hfst : u.1=v.1 := by
    have hh := congrArg (fun z : ℕ ↦ (z-1)/d) he
    simpa [place,fac _ _ hu'.1 hu'.2.1,fac _ _ hv'.1 hv'.2.1] using hh
  have hsnd : u.2=v.2 := by unfold place at he; rw [hfst] at he; omega
  exact Prod.ext hfst hsnd

private lemma grid_image {t d : ℕ} (hd : 0<d) :
    (grid t d).image (place d) = idx (t*d) d := by
  ext k
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact place_mem hu
  · intro h
    obtain ⟨hk0,hkt,hkc⟩ := mem_idx.mp h
    let a := (k-1)/d
    let b := (k-1)%d+1
    have hb0 : 0<b := by unfold b; omega
    have hbd : b≤d := by unfold b; have := Nat.mod_lt (k-1) hd; omega
    have hab : a*d+b=k := by
      have hh := Nat.mod_add_div (k-1) d
      unfold a b
      rw [Nat.mul_comm]
      omega
    have hat : a<t := by
      rw [show a=(k-1)/d by rfl,Nat.div_lt_iff_lt_mul hd]
      omega
    have hbc : d.Coprime b :=
      (Nat.coprime_mul_right_add_right d b a).mp (hab ▸ hkc)
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_range.mpr hat,
      mem_idx.mpr ⟨hb0,hbd,hbc⟩⟩,hab⟩

lemma block_product {M : Type*} [CommMonoid M] (t d : ℕ) (hd : 0<d) (f : ℕ → M) :
    (∏ k ∈ idx (t*d) d, f k) =
      ∏ a ∈ range t, ∏ k ∈ idx d d, f (a*d+k) := by
  rw [← grid_image hd,prod_image (place_inj hd)]
  exact Finset.prod_product (range t) (idx d d) (fun u : ℕ×ℕ ↦ f (place d u))

lemma card_mul_idx (t d : ℕ) (hd : 0<d) :
    (idx (t*d) d).card = t * d.totient := by
  rw [← grid_image hd, Finset.card_image_of_injOn (place_inj hd),grid,Finset.product_eq_sprod,card_product,
    card_range,card_diag hd]

lemma card_idx {n d : ℕ} (hd : 0<d) (hdn : d∣n) :
    (idx n d).card = (n/d)*d.totient := by
  have hn := Nat.div_mul_cancel hdn
  conv_lhs => rw [← hn]
  exact card_mul_idx _ _ hd

lemma cast_blocks (t d : ℕ) (hd : 0<d) :
    (G (t*d) d : ZMod d) = (Kihel.Reduced.R d : ZMod d)^t := by
  rw [G_eq,Nat.cast_prod,block_product t d hd]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]
  rw [← Nat.cast_prod,idx_diag,← Kihel.Reduced.R,prod_const,card_range]

lemma odd_admissible {n r y : ℕ} (h3 : 2<r) (ho : Odd r) (hrn : r∣n)
    (hm : ¬IsPrimePow r) (hs : G n r+1 = y^2) :
    ∀ p∈r.primeFactors, p%8=1 ∨ p%8=7 := by
  intro p hp
  letI : Fact p.Prime := ⟨prime_of_mem_primeFactors hp⟩
  have hp2 : p≠2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (dvd_of_mem_primeFactors hp))
  have hz : (G n r : ZMod r) = 1 := by
    obtain ⟨t,rfl⟩ := hrn
    rw [Nat.mul_comm,cast_blocks t r (by omega),Kihel.Reduced.residue_one_of_not_primePow h3 ho hm,
      one_pow]
  have hR := congrArg (ZMod.castHom (dvd_of_mem_primeFactors hp) (ZMod p)) hz
  simp only [map_natCast,map_one] at hR
  apply (ZMod.exists_sq_eq_two_iff hp2).mp
  have hS := congrArg (fun x : ℕ ↦ (x : ZMod p)) hs
  push_cast at hS
  rw [hR,one_add_one_eq_two] at hS
  exact ⟨y,by simpa [pow_two] using hS⟩

lemma G_dvd_factorial (n d : ℕ) : G n d ∣ n.factorial := by
  rw [G_eq,← Finset.prod_Ico_id_eq_factorial]
  have he : Ico 1 (n+1)=Ioc 0 n := by ext i; simp; omega
  rw [he]
  exact prod_dvd_prod_of_subset _ _ id (filter_subset _ _)

lemma prime_in_G_not_dvd {p n d : ℕ} (hp : p.Prime) (hg : p∣G n d) : ¬p∣d := by
  rw [G_eq,hp.prime.dvd_finsetProd_iff _] at hg
  obtain ⟨k,hk,hpk⟩ := hg
  intro hd
  exact hp.not_dvd_one ((mem_idx.mp hk).2.2.gcd_eq_one ▸ Nat.dvd_gcd hd hpk)
lemma prime_in_G_le {p n d : ℕ} (hp : p.Prime) (hg : p∣G n d) : p≤n := by
  rw [G_eq,hp.prime.dvd_finsetProd_iff _] at hg
  obtain ⟨k,hk,hpk⟩ := hg
  exact (Nat.le_of_dvd (mem_idx.mp hk).1 hpk).trans (mem_idx.mp hk).2.1

theorem fact_card_le_G (n d : ℕ) : (idx n d).card.factorial ≤ G n d := by
  let s := idx n d
  let c := s.card
  have hcoord (i : ℕ) (hi : i<c) : i+1 ≤ s.orderEmbOfFin rfl ⟨i,hi⟩ := by
    induction i with
    | zero => exact (mem_idx.mp (s.orderEmbOfFin_mem rfl ⟨0,hi⟩)).1
    | succ i ih =>
      have ht : i<c := by omega
      have hh := (s.orderEmbOfFin rfl).strictMono (show (⟨i,ht⟩ : Fin c) <
        ⟨i+1,hi⟩ by exact Nat.lt_succ_self _)
      specialize ih ht
      omega
  change c.factorial ≤ G n d
  calc
    c.factorial = ∏ i : Fin c, (i.val+1) := by
      rw [← Finset.prod_range (fun i : ℕ ↦ i+1)]
      generalize c=k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.factorial_succ,Finset.prod_range_succ,← ih,mul_comm]
    _ ≤ ∏ i : Fin c, s.orderEmbOfFin rfl i := prod_le_prod (fun i _ ↦ hcoord i.val i.isLt)
    _ = ∏ k ∈ Finset.univ.map (s.orderEmbOfFin rfl).toEmbedding, k := by rw [prod_map]; rfl
    _ = G n d := by rw [Finset.map_orderEmbOfFin_univ,G_eq]

theorem factor_count {n d p j : ℕ} (hp : p.Prime) (hdp : ¬ p∣d) (hj : p*j≤n) :
    (idx n d ∩ Ioc 0 j).card ≤ (G n d).factorization p := by
  let s := idx n d ∩ Ioc 0 j
  let e : ℕ ↪ ℕ := ⟨fun k ↦ p*k,fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h⟩
  have hs : s.map e ⊆ idx n d := by
    intro k hk
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hk
    obtain ⟨htn,htj⟩ := mem_inter.mp ht
    have hco := (mem_idx.mp htn).2.2
    have hpc : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hdp).symm
    rw [mem_idx]
    change 0<p*t ∧ p*t≤n ∧ d.Coprime (p*t)
    exact ⟨Nat.mul_pos hp.pos (mem_idx.mp htn).1,
      (Nat.mul_le_mul_left p (mem_Ioc.mp htj).2).trans hj,hpc.mul_right hco⟩
  apply (hp.pow_dvd_iff_le_factorization (G_pos n d).ne').1
  have hd : p^s.card ∣ ∏ t ∈ s, p*t := by
    rw [prod_mul_distrib,prod_const]
    exact dvd_mul_right _ _
  rw [show (∏ t ∈ s, p*t) = ∏ t ∈ s.map e, t by rw [prod_map]; rfl] at hd
  exact hd.trans (by rw [G_eq]; exact prod_dvd_prod_of_subset _ _ id hs)

theorem twoPow_dvd {n d : ℕ} (hn : 32≤n) (hd : Odd d) : 2^15∣G n d := by
  let S : Finset ℕ := {2,4,8,16,32}
  have hh : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (not_even_iff_odd.mpr hd ∘
    even_iff_two_dvd.mpr)).symm
  have hS : S ⊆ idx n d := by
    intro i hi
    have he : i=2 ∨ i=4 ∨ i=8 ∨ i=16 ∨ i=32 := by simpa [S] using hi
    rcases he with rfl|rfl|rfl|rfl|rfl <;>
      exact mem_idx.mpr ⟨by decide,by omega,by
        first | exact hh | exact hh.pow_right 2 | exact hh.pow_right 3 |
          exact hh.pow_right 4 | exact hh.pow_right 5⟩
  have he : (∏ i ∈ S, i) = 2^15 := by decide
  rw [← he,G_eq]
  exact prod_dvd_prod_of_subset _ _ id hS

#print axioms rad_dvd
#print axioms G_rad
#print axioms card_idx
#print axioms cast_blocks
#print axioms factor_count
end KihelGauss
