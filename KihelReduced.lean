module

/- Elementary definitions and factor/valuation bounds for the reduced factorial. -/
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Kihel.Reduced

open Finset Nat

def indices (n : ℕ) : Finset ℕ := (Ioc 0 n).filter (fun k ↦ n.Coprime k)
def R (n : ℕ) : ℕ := ∏ k ∈ indices n, k

lemma mem_indices {n k : ℕ} : k ∈ indices n ↔ 0 < k ∧ k ≤ n ∧ n.Coprime k := by
  simp [indices, and_assoc]

lemma R_pos (n : ℕ) : 0 < R n := by
  unfold R
  apply prod_pos
  intro k hk
  exact (mem_indices.mp hk).1

lemma R_ne_zero (n : ℕ) : R n ≠ 0 := (R_pos n).ne'

lemma indices_eq {n : ℕ} (hn : 1 < n) :
    indices n = (range n).filter (fun k ↦ n.Coprime k) := by
  ext k
  rw [mem_indices, mem_filter, mem_range]
  constructor
  · intro ⟨hpos,hle,hco⟩
    refine ⟨lt_of_le_of_ne hle ?_,hco⟩
    intro e
    subst k
    simp [Coprime, show n ≠ 1 by omega] at hco
  · intro ⟨hlt,hco⟩
    refine ⟨?_,hlt.le,hco⟩
    by_contra! h
    have e : k=0 := by omega
    subst k
    simp [Coprime, show n ≠ 1 by omega] at hco

lemma card_indices {n : ℕ} (hn : 1 < n) : (indices n).card = n.totient := by
  rw [indices_eq hn, Nat.totient_eq_card_coprime]

lemma R_dvd_factorial (n : ℕ) : R n ∣ n.factorial := by
  unfold R
  rw [← Finset.prod_Ico_id_eq_factorial]
  have he : Ico 1 (n+1) = Ioc 0 n := by ext i; simp; omega
  rw [he]
  exact prod_dvd_prod_of_subset _ _ id (filter_subset _ _)

lemma prime_in_R_not_dvd {p n : ℕ} (hp : p.Prime) (hd : p ∣ R n) : ¬ p ∣ n := by
  rw [R, hp.prime.dvd_finsetProd_iff _] at hd
  obtain ⟨k,hk,hpk⟩ := hd
  intro hn
  have hc := (mem_indices.mp hk).2.2
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hn hpk)

lemma prime_in_R_le {p n : ℕ} (hp : p.Prime) (hd : p ∣ R n) : p ≤ n := by
  rw [R, hp.prime.dvd_finsetProd_iff _] at hd
  obtain ⟨k,hk,hpk⟩ := hd
  exact (Nat.le_of_dvd (mem_indices.mp hk).1 hpk).trans (mem_indices.mp hk).2.1

theorem fact_totient_le_R {n : ℕ} (hn : 1 < n) : n.totient.factorial ≤ R n := by
  let s := indices n
  have hs : s.card = n.totient := card_indices hn
  have hcoord (i : ℕ) (hi : i < n.totient) : i + 1 ≤ s.orderEmbOfFin hs ⟨i,hi⟩ := by
    induction i with
    | zero =>
      exact (mem_indices.mp (s.orderEmbOfFin_mem hs ⟨0,hi⟩)).1
    | succ i ih =>
      have ht : i < n.totient := by omega
      have hh := (s.orderEmbOfFin hs).strictMono (show (⟨i,ht⟩ : Fin n.totient) <
        ⟨i+1,hi⟩ by exact Nat.lt_succ_self _)
      specialize ih ht
      omega
  calc
    n.totient.factorial = ∏ i : Fin n.totient, (i.val+1) := by
      rw [← Finset.prod_range (fun i : ℕ ↦ i+1)]
      generalize (n.totient) = k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ← ih, mul_comm]
    _ ≤ ∏ i : Fin n.totient, s.orderEmbOfFin hs i := prod_le_prod (fun i _ ↦ hcoord i.val i.isLt)
    _ = ∏ k ∈ Finset.univ.map (s.orderEmbOfFin hs).toEmbedding, k := by
      rw [Finset.prod_map]
      rfl
    _ = R n := by rw [Finset.map_orderEmbOfFin_univ]; rfl

theorem factor_count {n p j : ℕ} (hp : p.Prime) (hnp : ¬ p ∣ n) (hj : p*j ≤ n) :
    (indices n ∩ (Ioc 0 j)).card ≤ (R n).factorization p := by
  let s := indices n ∩ Ioc 0 j
  let e : ℕ ↪ ℕ := ⟨fun k ↦ p*k, fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h⟩
  have hs : s.map e ⊆ indices n := by
    intro k hk
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨htn,htj⟩ := Finset.mem_inter.mp ht
    have hco := (mem_indices.mp htn).2.2
    have hpc : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hnp).symm
    rw [mem_indices]
    change 0<p*t ∧ p*t≤n ∧ n.Coprime (p*t)
    exact ⟨Nat.mul_pos hp.pos (mem_indices.mp htn).1,
      (Nat.mul_le_mul_left p (Finset.mem_Ioc.mp htj).2).trans hj, hpc.mul_right hco⟩
  apply (hp.pow_dvd_iff_le_factorization (R_ne_zero n)).1
  have hd : p^s.card ∣ ∏ t ∈ s, p*t := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    exact dvd_mul_right _ _
  rw [show (∏ t ∈ s, p*t) = ∏ t ∈ s.map e, t by rw [Finset.prod_map]; rfl] at hd
  exact hd.trans (by unfold R; exact prod_dvd_prod_of_subset _ _ id hs)

end Kihel.Reduced

