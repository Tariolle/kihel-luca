module
public import KihelReduced
public import KihelNonResidue
public import Mathlib.Data.Nat.Factors
public import Init.Data.Nat.PowMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.LinearCombination

/-! The finite verifier uses a division-free inclusion/exclusion certificate.
    The second coefficient is explicitly checked nonzero mod the test prime. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Kihel.Certificate

open Finset Nat
open Kihel.Reduced

def baseProduct (S : List ℕ) (n d : ℕ) : ℕ :=
  ∏ k ∈ (Ioc 0 n).filter (fun k ↦ d∣k ∧ S.all (fun r ↦ k%r≠0)), k

lemma baseProduct_nil (n d : ℕ) (hd : 0<d) :
    baseProduct [] n d = d^(n/d)*(n/d).factorial := by
  let T := Ioc 0 (n/d)
  have he : T.image (d*·) = (Ioc 0 n).filter (fun k ↦ d∣k ∧ ([]:List ℕ).all (fun r ↦ k%r≠0)) := by
    ext k
    simp only [mem_image,mem_filter,mem_Ioc,List.all_nil,Bool.true_eq, and_true,T]
    constructor
    · rintro ⟨i,⟨hi0,hin⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hd hi0,by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hin⟩,dvd_mul_right _ _⟩
    · rintro ⟨⟨hk0,hkn⟩,i,rfl⟩
      exact ⟨i,⟨Nat.pos_of_ne_zero (fun h ↦ by subst i; simp at hk0),(Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩,rfl⟩
  rw [baseProduct, ← he, prod_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h),
    prod_mul_distrib, prod_const]
  have hcard : T.card = n/d := by simp [T]
  have hfact : (∏ k ∈ T, k) = (n/d).factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    congr 1
  rw [hcard,hfact]

lemma baseProduct_insert (r : ℕ) (S : List ℕ) (n d : ℕ) (hrd : d.Coprime r) :
    baseProduct (r::S) n d * baseProduct S n (d*r) = baseProduct S n d := by
  let T := (Ioc 0 n).filter (fun k ↦ d∣k ∧ S.all (fun r ↦ k%r≠0))
  have h0 : (Ioc 0 n).filter (fun k ↦ d∣k ∧ (r::S).all (fun r ↦ k%r≠0))
      = T.filter (fun k ↦ ¬ r∣k) := by
    ext k
    simp [T,List.all_cons,Nat.dvd_iff_mod_eq_zero,and_assoc,and_left_comm,and_comm]
  have h1 : (Ioc 0 n).filter (fun k ↦ d*r∣k ∧ S.all (fun r ↦ k%r≠0))
      = T.filter (fun k ↦ r∣k) := by
    ext k
    simp [T, and_assoc, and_left_comm, and_comm,
      show d*r∣k ↔ d∣k ∧ r∣k from ⟨fun h ↦ ⟨(dvd_mul_right d r).trans h,
      (dvd_mul_left r d).trans h⟩,fun h ↦ hrd.mul_dvd_of_dvd_of_dvd h.1 h.2⟩]
  unfold baseProduct
  rw [h0,h1]
  exact prod_filter_not_mul_prod_filter T (fun k ↦ r∣k) id

lemma reduced_as_baseProduct {n : ℕ} (hn : n ≠ 0) :
    R n = baseProduct n.primeFactorsList.dedup n 1 := by
  unfold baseProduct R indices
  congr 1
  ext k
  suffices hh : n.Coprime k ↔ ∀ p∈n.primeFactorsList, ¬p∣k by
    simpa [List.all_eq_true, Nat.dvd_iff_mod_eq_zero] using fun hk0 hkn ↦ hh
  constructor
  · intro h p hp hpk
    have hpn := (Nat.mem_primeFactorsList_iff_dvd hn (Nat.prime_of_mem_primeFactorsList hp)).mp hp
    exact (Nat.prime_of_mem_primeFactorsList hp).not_dvd_one
      (h.gcd_eq_one ▸ Nat.dvd_gcd hpn hpk)
  · intro h
    by_contra hc
    obtain ⟨p,hp,hpn,hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact h p ((Nat.mem_primeFactorsList_iff_dvd hn hp).mpr hpn) hpk

def productWord (m : ℕ) (fac : ℕ → ℕ) (n : ℕ) (d : ℕ) : List ℕ → ℕ × ℕ
  | [] => ((fac (n/d) * Nat.powMod d (n/d) m) % m, 1)
  | r::S =>
      let (a,b) := productWord m fac n d S
      let (c,e) := productWord m fac n (d*r) S
      ((a*e)%m,(b*c)%m)

theorem productWord_spec {m n d : ℕ} {fac : ℕ → ℕ} (hfac : ∀ i≤n, fac i % m = i.factorial % m)
    (hd : 0<d) {S : List ℕ} (hs : S.Nodup)
    (hp : ∀ p∈S, p.Prime) (hc : ∀ p∈S, d.Coprime p) :
    (baseProduct S n d : ZMod m) * ((productWord m fac n d S).2 : ZMod m)
      = ((productWord m fac n d S).1 : ZMod m) := by
  induction S generalizing d with
  | nil =>
    have hh := (ZMod.natCast_eq_natCast_iff' (fac (n/d)) (n/d).factorial m).mpr
      (hfac (n/d) (Nat.div_le_self _ _))
    simp [baseProduct_nil _ _ hd, productWord, Nat.powMod_def, hh, mul_comm]
  | cons r S ih =>
    have hnod := List.nodup_cons.mp hs
    have hr := hp r (by simp)
    have hcd := hc r (by simp)
    have hc' (p : ℕ) (hm : p∈S) : (d*r).Coprime p := by
      apply (hc p (by simp [hm])).mul_left
      have hpr : p.Prime := hp p (by simp [hm])
      have hne : r ≠ p := by intro e; exact hnod.1 (e ▸ hm)
      exact hr.coprime_iff_not_dvd.mpr (fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hr hpr).mp h))
    have h0 := ih hd hnod.2 (fun p h ↦ hp p (by simp [h])) (fun p h ↦ hc p (by simp [h]))
    have h1 := ih (Nat.mul_pos hd hr.pos) hnod.2 (fun p h ↦ hp p (by simp [h])) hc'
    have hS := congrArg (fun x : ℕ ↦ (x:ZMod m)) (baseProduct_insert r S n d hcd)
    simp only [Nat.cast_mul] at hS
    simp only [productWord, Prod.mk.eta, ZMod.natCast_mod, Nat.cast_mul]
    rw [← h0, ← h1, ← hS]
    ring

def reducedWord (m : ℕ) (fac : ℕ → ℕ) (n : ℕ) : ℕ × ℕ :=
  productWord m fac n 1 n.primeFactorsList.dedup

theorem reducedWord_spec {m n : ℕ} {fac : ℕ → ℕ} (hn : 0<n)
    (hfac : ∀ i≤n, fac i % m = i.factorial % m) :
    (R n : ZMod m) * ((reducedWord m fac n).2 : ZMod m)
      = ((reducedWord m fac n).1 : ZMod m) := by
  rw [reduced_as_baseProduct hn.ne',reducedWord]
  apply productWord_spec hfac (by decide)
  · exact List.nodup_dedup _
  · simpa using fun p h ↦ Nat.prime_of_mem_primeFactorsList (n:=n) (p:=p) h
  · intro p h; exact Nat.coprime_one_left p

theorem witness_fraction (p n y a : ℕ) (fac : ℕ → ℕ) (hn : 0<n)
    (hp : p.Prime) (hp3 : p%4=3) (hp2 : 2<p) (ha : 0<a) (hap : a<p)
    (hf : ∀ i≤n, fac i % p = i.factorial % p)
    (hb : (reducedWord p fac n).2 %p ≠ 0)
    (hw : ((reducedWord p fac n).1 + (reducedWord p fac n).2 * (1+a^2))%p=0) :
    R n + 1 ≠ y^2 := by
  intro he
  let _ : Fact p.Prime := ⟨hp⟩
  have ha0 : (a:ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ (not_le_of_gt hap) (Nat.le_of_dvd ha hd)
  have hb0 : ((reducedWord p fac n).2 : ZMod p) ≠ 0 := by
    rwa [ne_eq,ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have hR := reducedWord_spec hn hf
  have hh := congrArg (fun k : ℕ ↦ (k:ZMod p)) he
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hw)
  push_cast at hh hz
  rw [← hR] at hz
  have hza : (y:ZMod p)^2 + (a:ZMod p)^2 = 0 := by
    apply (_root_.mul_eq_zero.mp ?_).resolve_left hb0
    rw [← hh]
    linear_combination hz
  apply negOne hp hp3 hp2 (x := (y:ZMod p)/(a:ZMod p))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 ha0), neg_one_mul]
  exact eq_neg_of_add_eq_zero_left hza

end Kihel.Certificate
