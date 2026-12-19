module

/- Classify the elementary residue branches of (10). -/
public import KihelReduced
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Units

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Kihel.Reduced

open Finset Nat
open scoped Nat

lemma cast_R_units {n : ℕ} [NeZero n] (hn : 1 < n) :
    (R n : ZMod n) = ∏ u : (ZMod n)ˣ, (u : ZMod n) := by
  rw [R, Nat.cast_prod]
  symm
  refine prod_bij (fun u _ ↦ (u : ZMod n).val) ?_ ?_ ?_ ?_
  · intro u _
    have hl := ZMod.val_lt (u : ZMod n)
    exact (by rw [indices_eq hn, mem_filter, mem_range]
              exact ⟨hl, (ZMod.val_coe_unit_coprime u).symm⟩)
  · intro u v _ _ he
    exact Units.ext (ZMod.val_injective n he)
  · intro k hk
    have hc := (mem_indices.mp hk).2.2.symm
    rw [indices_eq hn, mem_filter, mem_range] at hk
    exact ⟨ZMod.unitOfCoprime k hc, mem_univ _, by
      simpa using ZMod.val_cast_of_lt hk.1⟩
  · intro u _
    simp

private lemma unitProduct_sq {G : Type*} [CommGroup G] [Fintype G] :
    (∏ x : G, x)^2 = 1 := by
  have he : (∏ x : G, x⁻¹) = ∏ x : G, x :=
    Fintype.prod_equiv (Equiv.inv G) (fun x ↦ x⁻¹) (fun x ↦ x) (by intro x; rfl)
  rw [Finset.prod_inv_distrib] at he
  rw [pow_two]
  calc
    _ = (∏ x : G, x)⁻¹ * (∏ x : G, x) := congrArg (fun z ↦ z * (∏ x : G, x)) he.symm
    _ = 1 := inv_mul_cancel _

private lemma unitProduct_prodGroup {G K : Type*} [CommGroup G] [CommGroup K]
    [Fintype G] [Fintype K] (hG : Even (Fintype.card G)) (hK : Even (Fintype.card K)) :
    (∏ x : G × K, x) = 1 := by
  have g : (∏ x : G, x)^Fintype.card K = 1 := by
    obtain ⟨k, hk⟩ := hK
    rw [hk, ← two_mul, pow_mul, unitProduct_sq, one_pow]
  have k : (∏ x : K, x)^Fintype.card G = 1 := by
    obtain ⟨j, hj⟩ := hG
    rw [hj, ← two_mul, pow_mul, unitProduct_sq, one_pow]
  have hg : (∏ x : G × K, x).1 = (∏ x : G, x)^Fintype.card K := by
    rw [Fintype.prod_prod_type]
    simp [Prod.fst_prod, ← Finset.prod_pow]
  have hk : (∏ x : G × K, x).2 = (∏ x : K, x)^Fintype.card G := by
    rw [Fintype.prod_prod_type_right]
    simp [Prod.snd_prod, ← Finset.prod_pow]
  exact Prod.ext (hg.trans g) (hk.trans k)

theorem residue_one_of_coprime_mul {a b : ℕ} (ha : 2 < a) (hb : 2 < b)
    (h : a.Coprime b) : (R (a*b) : ZMod (a*b)) = 1 := by
  letI : NeZero a := ⟨by omega⟩
  letI : NeZero b := ⟨by omega⟩
  letI : NeZero (a*b) := ⟨mul_ne_zero NeZero.out NeZero.out⟩
  have hn : 1 < a*b := (show 1<a by omega).trans_le (Nat.le_mul_of_pos_right _ (by omega))
  let e : (ZMod (a*b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
  have hu : (∏ u : (ZMod (a*b))ˣ, u) = 1 := by
    apply e.injective
    rw [map_prod, map_one]
    rw [Fintype.prod_equiv e.toEquiv (fun u ↦ e u) (fun v ↦ v) (by intro x; rfl)]
    apply unitProduct_prodGroup <;> rw [ZMod.card_units_eq_totient] <;> exact totient_even (by omega)
  rw [cast_R_units hn]
  simpa only [map_prod, Units.coeHom_apply, Units.val_one] using
    congrArg (Units.coeHom (ZMod (a*b))) hu

theorem residue_one_of_not_primePow {n : ℕ} (hn : 2 < n) (ho : Odd n)
    (h : ¬ IsPrimePow n) : (R n : ZMod n) = 1 := by
  have hnon := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn.le).mp h
  obtain ⟨p,hp,q,hq,hpq⟩ := hnon
  have hpn := dvd_of_mem_primeFactors hp
  have hqn := dvd_of_mem_primeFactors hq
  have pp := prime_of_mem_primeFactors hp
  have pq := prime_of_mem_primeFactors hq
  have hn0 : n ≠ 0 := by omega
  let a := p^n.factorization p
  let b := n / a
  have ha0 : a*b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : a.Coprime b :=
    (coprime_pow_left_iff (pp.factorization_pos_of_dvd hn0 hpn) p b).mpr
      (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl pp hn0))
  have hap : p ∣ a := dvd_pow_self p (pp.factorization_pos_of_dvd hn0 hpn).ne'
  have hqb : q ∣ b := by
    have hh := pq.dvd_mul.mp (ha0 ▸ hqn)
    apply hh.resolve_left
    intro ht
    have hb := pq.dvd_of_dvd_pow ht
    exact hpq ((Nat.prime_dvd_prime_iff_eq pq pp).mp hb).symm
  have hp2 : 2 < p := by
    have hh := pp.two_le
    by_contra! h2
    have he : p=2 := by omega
    rw [he] at hpn
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpn)
  have hq2 : 2 < q := by
    have hh := pq.two_le
    by_contra! h2
    have he : q=2 := by omega
    rw [he] at hqn
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hqn)
  have ha : 2 < a :=
    hp2.trans_le (Nat.le_of_dvd (pow_pos pp.pos _) hap)
  have hb : 2 < b :=
    hq2.trans_le (Nat.le_of_dvd (Nat.ordCompl_pos p hn0) hqb)
  exact ha0 ▸ residue_one_of_coprime_mul ha hb hcop

theorem admissible {n y : ℕ} (hn : 2<n) (ho : Odd n) (hm : ¬IsPrimePow n)
    (hs : R n + 1 = y^2) {p : ℕ} (hp : p ∈ n.primeFactors) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  letI : Fact p.Prime := ⟨prime_of_mem_primeFactors hp⟩
  have hp2 : p ≠ 2 := by
    intro e
    have hd := dvd_of_mem_primeFactors hp
    rw [e] at hd
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  have hR := congrArg (ZMod.castHom (dvd_of_mem_primeFactors hp) (ZMod p))
    (residue_one_of_not_primePow hn ho hm)
  simp only [map_natCast, map_one] at hR
  apply (ZMod.exists_sq_eq_two_iff hp2).mp
  have hS := congrArg (fun x : ℕ ↦ (x : ZMod p)) hs
  push_cast at hS
  rw [hR, one_add_one_eq_two] at hS
  exact ⟨y, by simpa [pow_two] using hS⟩

private lemma coprime_nonzero_mp {n k : ℕ} (h : k ∈ indices n) :
    0 < k ∧ k ≤ n ∧ n.Coprime k := mem_indices.mp h

private lemma pair_indices {n : ℕ} (hn : 4 < n) (he : Even n) (k : ℕ)
    (hk : k ∈ indices n) : n-k ∈ indices n := by
  have ⟨hk0,hkn,hco⟩ := mem_indices.mp hk
  have h1 : 1<n := by omega
  have hlt : k<n := (mem_range.mp ((mem_filter.mp (indices_eq h1 ▸ hk)).1))
  refine mem_indices.mpr ⟨by omega,by omega,?_⟩
  apply (Nat.coprime_sub_self_left (show n-k≤n by omega)).mp
  rw [Nat.sub_sub_self hkn]
  exact (Nat.coprime_sub_self_right hkn).mpr hco.symm

private lemma pair_product {n : ℕ} (hn : 4 < n) (he : Even n) :
    ∃ a : ℕ, n.totient = 2*a ∧ (R n : ZMod 4) = ((n:ZMod 4)-1)^a := by
  let L : Finset ℕ := (indices n).filter (fun k ↦ 2*k<n)
  let U : Finset ℕ := (indices n).filter (fun k ↦ n<2*k)
  have hmid (k : ℕ) (hk : k∈indices n) : 2*k ≠ n := by
    intro e
    have h := (mem_indices.mp hk).2.2
    rw [← e, show 2*k=k*2 by omega, Nat.coprime_mul_iff_left] at h
    have hh := h.1
    rw [Nat.coprime_self] at hh
    omega
  have hcover : L ∪ U = indices n := by
    ext k
    simp only [L,U,mem_union,mem_filter]
    constructor
    · aesop
    · intro hk
      have hh := hmid k hk
      rcases lt_or_gt_of_ne hh with hlt | hgt
      · exact Or.inl ⟨hk,hlt⟩
      · exact Or.inr ⟨hk,hgt⟩
  have hdis : Disjoint L U := by
    simp only [Finset.disjoint_left,L,U,mem_filter]
    omega
  have hu : U = L.image (n-·) := by
    ext k
    simp only [L,U,mem_filter,mem_image]
    constructor
    · intro ⟨hk, hkl⟩
      exact ⟨n-k, ⟨pair_indices hn he k hk, by have := (mem_indices.mp hk).2.1; omega⟩,
        Nat.sub_sub_self (mem_indices.mp hk).2.1⟩
    · rintro ⟨j,⟨hj,hjl⟩,rfl⟩
      exact ⟨pair_indices hn he j hj, by have := (mem_indices.mp hj).2.1; omega⟩
  have hinj : Set.InjOn (n-·) ↑L := by
    intro i hi j hj hij
    have hi0 := (mem_indices.mp (mem_filter.mp hi).1).2.1
    have hj0 := (mem_indices.mp (mem_filter.mp hj).1).2.1
    change n-i=n-j at hij
    omega
  refine ⟨L.card, ?_, ?_⟩
  · rw [← card_indices (by omega), ← hcover, card_union_of_disjoint hdis, hu,
      Finset.card_image_of_injOn hinj]
    omega
  · rw [R, Nat.cast_prod, ← hcover, prod_union hdis, hu, prod_image hinj,
      ← prod_mul_distrib, ← prod_const]
    refine prod_congr rfl fun k hk ↦ ?_
    have hkn := (mem_indices.mp (mem_filter.mp hk).1).2.1
    have hco := (mem_indices.mp (mem_filter.mp hk).1).2.2
    have hn2 : n%2=0 := Nat.even_iff.mp he
    have hk2 : k%2=1 := by
      by_contra! h
      have hk0 : k%2=0 := by omega
      exact (by decide : ¬ 2 ∣ 1) (hco.gcd_eq_one ▸ Nat.dvd_gcd
        (Nat.dvd_of_mod_eq_zero hn2) (Nat.dvd_of_mod_eq_zero hk0))
    have hcast : ∀ a : ℕ, (a : ZMod 4) = (a%4 : ℕ) := fun a ↦ (ZMod.natCast_mod a 4).symm
    rw [Nat.cast_sub hkn]
    rw [hcast n, hcast k]
    have hn4 : n%4<4 := Nat.mod_lt _ (by decide)
    have hk4 : k%4<4 := Nat.mod_lt _ (by decide)
    have hnm : n%4%2=0 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4) ▸ hn2
    have hkm : k%4%2=1 := Nat.mod_mod_of_dvd k (by decide : 2 ∣ 4) ▸ hk2
    generalize n%4=N at *
    generalize k%4=K at *
    interval_cases N <;> interval_cases K
    all_goals norm_num at hnm
    all_goals norm_num at hkm
    all_goals decide

private lemma four_dvd_totient_of_four_dvd {n : ℕ} (hn : 4<n) (h4 : 4∣n) :
    4∣n.totient := by
  let a := n.factorization 2
  let b := n / 2^a
  have hn0 : n ≠ 0 := by omega
  have ha : 2 ≤ a := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp (by norm_num; exact h4)
  have hprod : 2^a*b=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hbc : (2^a).Coprime b := (Nat.coprime_pow_left_iff (by omega) 2 b).mpr
    (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two hn0))
  rw [← hprod, Nat.totient_mul hbc, Nat.totient_prime_pow Nat.prime_two (show 0<a by omega)]
  simp only [show 2-1=1 by decide, mul_one]
  by_cases ha3 : 3≤a
  · exact dvd_mul_of_dvd_left (by
      change 2^2 ∣ 2^(a-1)
      exact pow_dvd_pow _ (by omega)) _
  · have hae : a = 2 := by omega
    have hb : 2<b := by
      have hbo := Nat.not_dvd_ordCompl Nat.prime_two hn0
      change ¬2∣b at hbo
      norm_num [hae] at hprod
      omega
    obtain ⟨k,hk⟩ := Nat.totient_even hb
    norm_num [hae,hk]
    exact ⟨k, by omega⟩

theorem even_impossible {n y : ℕ} (hn : 4<n) (he : Even n) (hy : R n + 1 = y^2) : False := by
  obtain ⟨a,ha,hR⟩ := pair_product hn he
  have hR1 : (R n : ZMod 4) = 1 := by
    rw [hR]
    by_cases h4 : 4∣n
    · have hcast := (ZMod.natCast_eq_zero_iff n 4).mpr h4
      rw [hcast,zero_sub]
      apply Even.neg_one_pow
      obtain ⟨k,hk⟩ := four_dvd_totient_of_four_dvd hn h4
      exact ⟨k,by omega⟩
    · have hn4 : n%4=2 := by
        have hn2 := Nat.even_iff.mp he
        rw [Nat.dvd_iff_mod_eq_zero] at h4
        omega
      rw [← ZMod.natCast_mod n 4, hn4]
      norm_num
  have hh := congrArg (fun x:ℕ ↦ (x:ZMod 4)) hy
  push_cast at hh
  rw [hR1,one_add_one_eq_two,← ZMod.natCast_mod y 4] at hh
  have hm := Nat.mod_lt y (by decide : 0<4)
  generalize y%4=x at *
  interval_cases x <;> revert hh <;> decide

theorem twoPow_dvd_reduced {n : ℕ} (hn : 32≤n) (ho : Odd n) :
    2^15 ∣ R n := by
  let S : Finset ℕ := {2,4,8,16,32}
  have hs : S ⊆ indices n := by
    intro i hi
    have hc : n.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd))).symm
    have cop (k : ℕ) : n.Coprime (2^k) := hc.pow_right _
    simp only [S,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> apply mem_indices.mpr <;> refine ⟨by decide,by omega,?_⟩
    exacts [cop 1,cop 2,cop 3,cop 4,cop 5]
  have h := prod_dvd_prod_of_subset _ _ (fun k:ℕ ↦ k) hs
  have hval : (∏ k ∈ S, k) = 2^15 := by decide
  rwa [hval] at h

end Kihel.Reduced
