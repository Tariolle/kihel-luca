module

/- Tighter weighted prime mass bound when small forbidden multiples are of b≥5. -/
public import GaussFactorialSums
public import KihelWeights
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace KihelGauss.OddProfile

open Matveev.PackedCheck Matveev.RS12 Real Finset
open OAI.NumberTheory.Beal.Cyclic.Kihel
open scoped Chebyshev ArithmeticFunction Nat

private def negW : List (ℕ×ℕ) := [(2,1000000), (3,808000), (5,736000), (7,776000), (12,905000), (18,724000), (20,192000),
    (30,1755000), (40,441000), (42,608000), (45,451000), (70,553000), (72,1061000), (105,1131000),
    (168,933000), (180,1727000), (252,1742000), (280,1271000), (420,581500), (630,1442000), (1260,841000),
    (2520,2344000)]
private def posW : List (ℕ×ℕ) := [(1,736000), (4,192000), (6,1014000), (8,41000), (9,46000), (10,1000000), (14,330000),
    (15,813000), (21,376000), (24,284000), (28,518000), (35,407000), (36,1449000), (56,189000),
    (60,905000), (63,43000), (84,209000), (90,2023000), (120,33000), (126,93000), (140,1382000),
    (210,1762000), (315,1048000), (360,528000), (504,1301500), (840,41500)]
private def L : List (ℕ×ℤ) := weights negW posW

/-- Every nonzero residue in the period has at least the tail weight. -/
private theorem checked : check 29 2520 2520 138000 negW posW=true := by
  decide +kernel

private theorem spec : (∀ t∈L, 0<t.1 ∧ t.1∣2520) ∧
    ((L.map fun t ↦ t.2*((2520/t.1:ℕ):ℤ)).sum)=0 :=
  ⟨(checkAt_sound checked).1,(checkAt_sound checked).2.1⟩

private def targetNat (j : ℕ) : ℕ :=
  [0,736000,472000,400000,328000,328000,270000,230000,199000,173000,173000,154000][j]?.getD 138000
private lemma exact_small (j : ℕ) (hj : j<12) :
    (targetNat j : ℤ) ≤ E L j := by
  interval_cases j <;> decide +kernel

private lemma err_tail {j : ℕ} (hj : 10≤j) : err j=0.138 := by
  obtain ⟨k,rfl⟩ : ∃ k, j=k+10 := ⟨j-10,by omega⟩
  rfl

private lemma err_exact (j : ℕ) :
    1000000 * err (j-j/5) = (targetNat j:ℝ) := by
  by_cases hj : j<12
  · interval_cases j <;> norm_num [err,targetNat]
  · have hJ : 10 ≤ j-j/5 := by omega
    rw [err_tail hJ]
    have hG : ([0,736000,472000,400000,328000,328000,270000,230000,199000,173000,173000,154000] :
      List ℕ)[j]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)
    norm_num [targetNat,hG]

private lemma err_major (j : ℕ) :
    1000000 * err (j-j/5) ≤ (E L j:ℝ) + (if 2520≤j then 138000 else 0) := by
  by_cases h0 : 2520≤j
  · rw [if_pos h0, err_tail (by omega)]
    have he : 0 ≤ E L j := check_nonneg checked j
    have hh : (0:ℝ) ≤ (E L j:ℤ) := by exact_mod_cast he
    linarith
  rw [if_neg h0,add_zero]
  by_cases hj : j<12
  · rw [err_exact]
    exact_mod_cast exact_small j hj
  · have he := check_sound checked (by omega : j<2520)
    rw [if_pos (show 1≤j ∧ j<2520 by omega)] at he
    rw [err_tail (by omega)]
    norm_num at he ⊢
    exact_mod_cast he

private lemma nonneg (j : ℕ) :
    0 ≤ (E L j:ℝ) + (if 2520≤j then 138000 else 0) := by
  have hh : (0:ℝ) ≤ (E L j:ℤ) := by exact_mod_cast check_nonneg checked j
  split_ifs <;> linarith

private lemma specWide : ∀ t∈L, 0<t.1 ∧ t.1∣360360 :=
  fun t ht ↦ ⟨(spec.1 t ht).1,(spec.1 t ht).2.trans (by decide : 2520∣360360)⟩

private lemma balancedWide :
    ((L.map fun t ↦ t.2*((360360/t.1:ℕ):ℤ)).sum)=0 := by decide +kernel

private lemma smooth_all : ∀ t∈L, smooth t.1=t.1 := by decide +kernel
private lemma coeff :
    coef 2 L= -98813429000 ∧
    coef 3 L= -62590456500 ∧
    coef 5 L= -17172512500 ∧
    coef 7 L= -22764742000 ∧
    coef 11 L= 0 ∧
    coef 13 L= 0 := by
  decide +kernel

private lemma slope :
    -((L.map fun t ↦ (t.2:ℝ)*log t.1/t.1).sum) ≤ 580507 := by
  have hh := sum_log_eq L specWide smooth_all
  obtain ⟨c2,c3,c5,c7,c11,c13⟩ := coeff
  rw [c2,c3,c5,c7,c11,c13] at hh
  push_cast at hh
  have ht : (0:ℝ) + 98813429000*log 2 +
      62590456500*log 3 +
      17172512500*log 5 +
      22764742000*log 7 ≤ 580507*360360 := by beal_num
  linarith

private lemma balanced :
    (L.map fun t ↦ (t.2 : ℝ)/t.1).sum=0 := by
  have hh := sum_inv_eq L specWide
  rw [balancedWide,Int.cast_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

private lemma abs_bound : (L.map fun t ↦ |t.2|).sum ≤ 38786500 := by decide +kernel

private lemma log_cut (N : ℕ) (hN : 80000≤N) : log N+1 ≤ 13*(N:ℝ)/80000 := by
  have hn : (80000:ℝ)≤N := by exact_mod_cast hN
  have h := log_le_sub_one_of_pos (show (0:ℝ)<N/80000 by positivity)
  rw [log_div (by positivity) (by norm_num)] at h
  have hl : log (80000:ℝ)<12 := by beal_num
  linarith

private lemma factorial_upper (N : ℕ) (hN : 80000≤N) :
    ((L.map fun t ↦ (t.2:ℝ)*T (N/t.1)).sum) ≤
      580507*(N:ℝ) + 38786500*(log N+1) := by
  have hh := sum_T_le L (N:=N) fun t ht ↦
    ⟨(spec.1 t ht).1,
      (Nat.le_of_dvd (by decide : 0<2520) (spec.1 t ht).2).trans (by omega)⟩
  rw [sum_main L (fun t ht ↦ (spec.1 t ht).1) (show 0<N by omega),balanced,mul_zero,
    zero_sub] at hh
  have h0 := mul_le_mul_of_nonneg_left slope (Nat.cast_nonneg N)
  have he := mul_le_mul_of_nonneg_right
    (show (((L.map fun t ↦ |t.2|).sum:ℤ):ℝ)≤38786500 by exact_mod_cast abs_bound)
    (show (0:ℝ)≤log N+1 by linarith [Real.log_natCast_nonneg N])
  linarith

private lemma tail_eq (N : ℕ) :
    (∑ p ∈ Ioc 0 N, Λ p * (if 2520≤N/p then (138000:ℝ) else 0)) =
      138000 * ψ (N/2520:ℕ) := by
  have hfilter : (Ioc 0 N).filter (fun p ↦ 2520≤N/p)=Ioc 0 (N/2520) := by
    ext p
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨hp0,_⟩,hp⟩
      exact ⟨hp0,(Nat.le_div_iff_mul_le (by decide)).mpr
        (by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp0).mp hp)⟩
    · rintro ⟨hp0,hp⟩
      have hh := (Nat.le_div_iff_mul_le (by decide : 0<2520)).mp hp
      have hpN := hp.trans (Nat.div_le_self _ _)
      exact ⟨⟨hp0,hpN⟩,(Nat.le_div_iff_mul_le hp0).mpr (by simpa [Nat.mul_comm] using hh)⟩
  simp_rw [mul_ite,mul_zero,← Finset.sum_filter,hfilter,psi_nat,mul_comm _ (138000:ℝ),
    Finset.mul_sum]

private lemma tail_bound (N : ℕ) :
    ψ (N/2520:ℕ) ≤ 5.4*(N:ℝ)/2520 := by
  have he := Chebyshev.psi_le_const_mul_self (show (0:ℝ)≤((N/2520:ℕ):ℝ) by positivity)
  have hh : (log 4:ℝ)+4<5.4 := by beal_num
  have hd : (((N/2520:ℕ):ℝ)) ≤ (N:ℝ)/2520 := by simpa using
    (Nat.cast_div_le (α:=ℝ) (m:=N) (n:=2520))
  calc
    _ ≤ (log 4+4) * ((N/2520:ℕ):ℝ) := he
    _ ≤ 5.4 * ((N/2520:ℕ):ℝ) := mul_le_mul_of_nonneg_right hh.le (by positivity)
    _ ≤ _ := by linarith

theorem upper (N : ℕ) (hN : 80000≤N) :
    (∑ p ∈ Ioc 0 N, err (N/p-(N/p)/5) * Λ p) < (0.588:ℝ)*N := by
  have hh : 1000000 * (∑ p ∈ Ioc 0 N, err (N/p-(N/p)/5)*Λ p) ≤
      (∑ p ∈ Ioc 0 N, Λ p*(E L (N/p):ℝ)) +
        (∑ p ∈ Ioc 0 N, Λ p*(if 2520≤N/p then (138000:ℝ) else 0)) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro p _
    rw [← mul_add,← mul_assoc,mul_comm _ (Λ p)]
    exact mul_le_mul_of_nonneg_left (err_major _) ArithmeticFunction.vonMangoldt_nonneg
  rw [← sum_T L (fun t ht ↦ (spec.1 t ht).1),tail_eq] at hh
  have hu := factorial_upper N hN
  have ht := tail_bound N
  have hl := log_cut N hN
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  linarith

#print axioms upper
end KihelGauss.OddProfile
