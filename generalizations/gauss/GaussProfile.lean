module

/- Direct weighted prime mass bound for odd double factorials; the optimizer is not trusted. -/
public import GaussFactorialSums
public import KihelWeights
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace KihelGauss.Profile

open Matveev.PackedCheck Matveev.RS12 Real Finset
open OAI.NumberTheory.Beal.Cyclic.Kihel
open scoped Chebyshev ArithmeticFunction Nat

private def negW : List (ℕ×ℕ) := [(2,736000), (3,1000000), (5,808000), (7,808000), (11,776000), (13,767000), (18,961000),
    (20,752000), (24,664000), (30,1782000), (42,1808000), (44,472000), (45,180000), (52,39000),
    (63,942000), (66,304000), (70,1352000), (72,72000), (78,852206), (84,115070), (104,19000),
    (105,2590000), (110,2056000), (130,1369000), (132,192000), (154,782691), (165,1086000), (180,228276),
    (182,2519724), (195,1167930), (198,735000), (231,2410276), (252,1992930), (273,2329930), (286,1714215),
    (312,401345), (360,1532709), (364,108291), (385,1501276), (420,1305859), (429,1167930), (440,2037846),
    (455,2027225), (468,885621), (616,942000), (630,5366930), (660,4997930), (780,1327476), (792,37145),
    (840,2111491), (990,1208070), (1001,3100346), (1092,5799227), (1144,2073641), (1170,377870), (1386,2174145),
    (1540,5457556), (1560,1358444), (1638,4932373), (1848,1372327), (2145,3072204), (2310,9059061), (2730,9005789),
    (2860,2137627), (3465,5552097), (3640,7629294), (3960,920412), (4004,4411420), (4095,3569578), (5148,6722420),
    (5544,1240504), (6006,15021273), (6552,7825115), (9009,9553812), (9240,5220573), (10010,4667334), (12870,6554593),
    (13860,6272435), (15015,3940041), (16380,5126860), (24024,9346013), (25740,2918580), (27720,1435456), (32760,11849990),
    (36036,11337347), (60060,2797120), (90090,13154786), (120120,5482896), (360360,19319878)]
private def posW : List (ℕ×ℕ) := [(1,736001), (6,1000000), (9,206000), (10,808000), (14,808000), (15,1046000), (21,1072000),
    (22,776000), (26,825000), (33,304000), (35,880000), (36,755000), (39,521930), (40,525070),
    (55,848000), (56,264000), (60,752000), (65,839000), (77,410276), (88,472000), (90,935000),
    (91,1839000), (99,546000), (117,259070), (120,438930), (126,2433000), (140,16000), (143,1615000),
    (156,659621), (168,604070), (210,5202930), (220,2463000), (234,368206), (260,657000), (264,456000),
    (280,658145), (308,372415), (315,1652000), (330,3580930), (390,2118061), (396,222075), (462,2782691),
    (495,91141), (504,466859), (520,854930), (546,4793714), (572,1280215), (585,430000), (693,2836930),
    (715,248985), (728,1520015), (770,3172691), (819,1228930), (858,1086196), (910,2349814), (924,416136),
    (936,679275), (1155,4527436), (1260,3752789), (1287,1584799), (1320,1686906), (1365,3113084), (1430,1184356),
    (1716,1555428), (1820,2619201), (1980,3644131), (2002,5185701), (2184,3806077), (2340,289004), (2520,4073487),
    (2574,375706), (2772,166370), (3003,7572977), (3080,3831771), (3276,9874484), (3432,174364), (4290,1591406),
    (4620,9640419), (4680,2583370), (5005,918516), (5460,4392086), (5720,4194994), (6435,1628353), (6930,12125917),
    (8008,2214868), (8190,7855362), (8580,1021389), (10296,4934610), (10920,5913905), (12012,10550229), (17160,1574927),
    (18018,13738194), (20020,943157), (30030,16555965), (40040,762739), (45045,7516584), (51480,46130), (72072,4785781),
    (180180,1121111)]
private def L : List (ℕ×ℤ) := weights negW posW

/-- Every nonzero residue in the period has at least the tail weight. -/
private theorem checked : check 29 360360 360360 138000 negW posW=true := by
  decide +kernel

private theorem spec : (∀ t∈L, 0<t.1 ∧ t.1∣360360) ∧
    ((L.map fun t ↦ t.2*((360360/t.1:ℕ):ℤ)).sum)=0 :=
  ⟨(checkAt_sound checked).1,(checkAt_sound checked).2.1⟩

private def targetNat (j : ℕ) : ℕ :=
  [0,736000,736000,472000,472000,400000,400000,328000,328000,
    270000,270000,230000,230000,199000,199000,173000,173000,154000,154000][j]?.getD 138000
private lemma exact_small (j : ℕ) (hj : j<19) :
    (targetNat j : ℤ) ≤ E L j := by
  interval_cases j <;> decide +kernel

private lemma err_tail {j : ℕ} (hj : 10≤j) : err j=0.138 := by
  obtain ⟨k,rfl⟩ : ∃ k, j=k+10 := ⟨j-10,by omega⟩
  rfl

private lemma err_exact (j : ℕ) :
    1000000 * err ((j+1)/2) = (targetNat j:ℝ) := by
  by_cases hj : j<19
  · interval_cases j <;> norm_num [err,targetNat]
  · have hJ : 10 ≤ (j+1)/2 := by omega
    rw [err_tail hJ]
    have hG : ([0,736000,736000,472000,472000,400000,400000,328000,328000,
      270000,270000,230000,230000,199000,199000,173000,173000,154000,154000] :
      List ℕ)[j]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)
    norm_num [targetNat,hG]

private lemma err_major (j : ℕ) :
    1000000 * err ((j+1)/2) ≤ (E L j:ℝ) + (if 360360≤j then 138000 else 0) := by
  by_cases h0 : 360360≤j
  · rw [if_pos h0, err_tail (by omega)]
    have he : 0 ≤ E L j := check_nonneg checked j
    have hh : (0:ℝ) ≤ (E L j:ℤ) := by exact_mod_cast he
    linarith
  rw [if_neg h0,add_zero]
  by_cases hj : j<19
  · rw [err_exact]
    exact_mod_cast exact_small j hj
  · have he := check_sound checked (by omega : j<360360)
    rw [if_pos (show 1≤j ∧ j<360360 by omega)] at he
    rw [err_tail (by omega)]
    norm_num at he ⊢
    exact_mod_cast he

private lemma nonneg (j : ℕ) :
    0 ≤ (E L j:ℝ) + (if 360360≤j then 138000 else 0) := by
  have hh : (0:ℝ) ≤ (E L j:ℤ) := by exact_mod_cast check_nonneg checked j
  split_ifs <;> linarith

private lemma smooth_all : ∀ t∈L, smooth t.1=t.1 := by decide +kernel
private lemma coeff :
    coef 2 L= -76878610510 ∧ coef 3 L= -61574235288 ∧ coef 5 L= -25676328975 ∧
    coef 7 L= -15745734228 ∧ coef 11 L= -11037548731 ∧ coef 13 L= -3250592449 := by
  decide +kernel

private lemma slope :
    -((L.map fun t ↦ (t.2:ℝ)*log t.1/t.1).sum) ≤ 631880 := by
  have hh := sum_log_eq L spec.1 smooth_all
  obtain ⟨c2,c3,c5,c7,c11,c13⟩ := coeff
  rw [c2,c3,c5,c7,c11,c13] at hh
  push_cast at hh
  have ht : (76878610510:ℝ)*log 2 + 61574235288*log 3 + 25676328975*log 5 +
      15745734228*log 7 + 11037548731*log 11 + 3250592449*log 13 ≤ 631880*360360 := by beal_num
  linarith

private lemma balanced :
    (L.map fun t ↦ (t.2 : ℝ)/t.1).sum=0 := by
  have hh := sum_inv_eq L spec.1
  rw [spec.2,Int.cast_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

private lemma abs_bound : (L.map fun t ↦ |t.2|).sum ≤ 526000000 := by decide +kernel

private lemma log_cut (N : ℕ) (hN : 250000000≤N) : log N+1 ≤ 21*(N:ℝ)/250000000 := by
  have hn : (250000000:ℝ)≤N := by exact_mod_cast hN
  have h := log_le_sub_one_of_pos (show (0:ℝ)<N/250000000 by positivity)
  rw [log_div (by positivity) (by norm_num)] at h
  have hl : log (250000000:ℝ)<20 := by beal_num
  linarith

private lemma factorial_upper (N : ℕ) (hN : 250000000≤N) :
    ((L.map fun t ↦ (t.2:ℝ)*T (N/t.1)).sum) ≤
      631880*(N:ℝ) + 526000000*(log N+1) := by
  have hh := sum_T_le L (N:=N) fun t ht ↦
    ⟨(spec.1 t ht).1,
      (Nat.le_of_dvd (by decide : 0<360360) (spec.1 t ht).2).trans (by omega)⟩
  rw [sum_main L (fun t ht ↦ (spec.1 t ht).1) (show 0<N by omega),balanced,mul_zero,
    zero_sub] at hh
  have h0 := mul_le_mul_of_nonneg_left slope (Nat.cast_nonneg N)
  have he := mul_le_mul_of_nonneg_right
    (show (((L.map fun t ↦ |t.2|).sum:ℤ):ℝ)≤526000000 by exact_mod_cast abs_bound)
    (show (0:ℝ)≤log N+1 by linarith [Real.log_natCast_nonneg N])
  linarith

private lemma tail_eq (N : ℕ) :
    (∑ p ∈ Ioc 0 N, Λ p * (if 360360≤N/p then (138000:ℝ) else 0)) =
      138000 * ψ (N/360360:ℕ) := by
  have hfilter : (Ioc 0 N).filter (fun p ↦ 360360≤N/p)=Ioc 0 (N/360360) := by
    ext p
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨hp0,_⟩,hp⟩
      exact ⟨hp0,(Nat.le_div_iff_mul_le (by decide)).mpr
        (by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp0).mp hp)⟩
    · rintro ⟨hp0,hp⟩
      have hh := (Nat.le_div_iff_mul_le (by decide : 0<360360)).mp hp
      have hpN := hp.trans (Nat.div_le_self _ _)
      exact ⟨⟨hp0,hpN⟩,(Nat.le_div_iff_mul_le hp0).mpr (by simpa [Nat.mul_comm] using hh)⟩
  simp_rw [mul_ite,mul_zero,← Finset.sum_filter,hfilter,psi_nat,mul_comm _ (138000:ℝ),
    Finset.mul_sum]

private lemma tail_bound (N : ℕ) :
    ψ (N/360360:ℕ) ≤ 5.4*(N:ℝ)/360360 := by
  have he := Chebyshev.psi_le_const_mul_self (show (0:ℝ)≤((N/360360:ℕ):ℝ) by positivity)
  have hh : (log 4:ℝ)+4<5.4 := by beal_num
  have hd : (((N/360360:ℕ):ℝ)) ≤ (N:ℝ)/360360 := by simpa using
    (Nat.cast_div_le (α:=ℝ) (m:=N) (n:=360360))
  calc
    _ ≤ (log 4+4) * ((N/360360:ℕ):ℝ) := he
    _ ≤ 5.4 * ((N/360360:ℕ):ℝ) := mul_le_mul_of_nonneg_right hh.le (by positivity)
    _ ≤ _ := by linarith

theorem upper (N : ℕ) (hN : 250000000≤N) :
    (∑ p ∈ Ioc 0 N, err ((N/p+1)/2) * Λ p) < (0.632:ℝ)*N := by
  have hh : 1000000 * (∑ p ∈ Ioc 0 N, err ((N/p+1)/2)*Λ p) ≤
      (∑ p ∈ Ioc 0 N, Λ p*(E L (N/p):ℝ)) +
        (∑ p ∈ Ioc 0 N, Λ p*(if 360360≤N/p then (138000:ℝ) else 0)) := by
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
end KihelGauss.Profile
