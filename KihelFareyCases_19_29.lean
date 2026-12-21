module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F19 : Nat := 0x16beecca730000
private def T19 : Nat := 19
private def S19 : Nat := 4
private def exps19 : List (Nat × Nat) := [(19, 1)]
private def certs19 : List (Nat × Gap) := [(1,⟨rootFrom (F19*1) (80014835 <<< 0) 16, 1, 4, 1, 3⟩), (19,⟨rootFrom (F19*19) (348776577 <<< 0) 16, 1, 2, 2, 3⟩)]
private theorem check19 : (certs19.all fun (r,w) => w.check (F19*r) S19) = true := by decide +kernel
private theorem sBound19 : T19 < (S19+1)^2 := by decide +kernel
private theorem matches19 : (certs19.map Prod.fst) = cores (exps19.map Prod.fst) := by decide +kernel
private theorem T_eq_19 : divProd 19 = T19 := by decide +kernel
private theorem fact_19_checked : F19*T19 = factorial 19 := by
  change F19*T19 = factFrom 1 0 (0+19)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_19 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 19) : factorial 19/Q+1 ≠ y^2 := by
  rw [T_eq_19] at hd
  exact exclude exps19 certs19 fact_19_checked (by decide +kernel) (by decide +kernel)
    sBound19 matches19 check19 hQ hd
#print axioms exclude_19
private def F20 : Nat := 0x11496c47f1000
private def T20 : Nat := 8000
private def S20 : Nat := 89
private def exps20 : List (Nat × Nat) := [(2, 6), (5, 3)]
private def certs20 : List (Nat × Gap) := [(1,⟨rootFrom (F20*1) (17438829 <<< 0) 16, 74, 89, 5, 6⟩), (5,⟨rootFrom (F20*5) (38994407 <<< 0) 16, 5, 7, 63, 88⟩), (2,⟨rootFrom (F20*2) (24662229 <<< 0) 16, 14, 57, 15, 61⟩), (10,⟨rootFrom (F20*10) (55146419 <<< 0) 16, 5, 6, 71, 85⟩)]
private theorem check20 : (certs20.all fun (r,w) => w.check (F20*r) S20) = true := by decide +kernel
private theorem sBound20 : T20 < (S20+1)^2 := by decide +kernel
private theorem matches20 : (certs20.map Prod.fst) = cores (exps20.map Prod.fst) := by decide +kernel
private theorem T_eq_20 : divProd 20 = T20 := by decide +kernel
private theorem fact_20_checked : F20*T20 = factorial 20 := by
  change F20*T20 = factFrom 1 0 (0+20)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_20 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 20) : factorial 20/Q+1 ≠ y^2 := by
  rw [T_eq_20] at hd
  exact exclude exps20 certs20 fact_20_checked (by decide +kernel) (by decide +kernel)
    sBound20 matches20 check20 hQ hd
#print axioms exclude_20
private def F21 : Nat := 0x19b9736b0e40000
private def T21 : Nat := 441
private def S21 : Nat := 21
private def exps21 : List (Nat × Nat) := [(3, 2), (7, 2)]
private def certs21 : List (Nat × Gap) := [(1,⟨rootFrom (F21*1) (340371087 <<< 0) 16, 11, 19, 7, 12⟩), (7,⟨rootFrom (F21*7) (900537249 <<< 0) 16, 9, 16, 4, 7⟩), (3,⟨rootFrom (F21*3) (589540016 <<< 0) 16, 8, 21, 5, 13⟩), (21,⟨rootFrom (F21*21) (1559776269 <<< 0) 16, 5, 8, 12, 19⟩)]
private theorem check21 : (certs21.all fun (r,w) => w.check (F21*r) S21) = true := by decide +kernel
private theorem sBound21 : T21 < (S21+1)^2 := by decide +kernel
private theorem matches21 : (certs21.map Prod.fst) = cores (exps21.map Prod.fst) := by decide +kernel
private theorem T_eq_21 : divProd 21 = T21 := by decide +kernel
private theorem fact_21_checked : F21*T21 = factorial 21 := by
  change F21*T21 = factFrom 1 0 (0+21)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_21 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 21) : factorial 21/Q+1 ≠ y^2 := by
  rw [T_eq_21] at hd
  exact exclude exps21 certs21 fact_21_checked (by decide +kernel) (by decide +kernel)
    sBound21 matches21 check21 hQ hd
#print axioms exclude_21
private def F22 : Nat := 0x203a85b108660000
private def T22 : Nat := 484
private def S22 : Nat := 22
private def exps22 : List (Nat × Nat) := [(2, 2), (11, 2)]
private def certs22 : List (Nat × Gap) := [(1,⟨rootFrom (F22*1) (1523914550 <<< 0) 16, 4, 21, 1, 5⟩), (11,⟨rootFrom (F22*11) (2527126387 <<< 1) 16, 1, 4, 5, 19⟩), (2,⟨rootFrom (F22*2) (2155140624 <<< 0) 16, 7, 19, 3, 8⟩), (22,⟨rootFrom (F22*22) (3573896410 <<< 1) 16, 2, 11, 3, 16⟩)]
private theorem check22 : (certs22.all fun (r,w) => w.check (F22*r) S22) = true := by decide +kernel
private theorem sBound22 : T22 < (S22+1)^2 := by decide +kernel
private theorem matches22 : (certs22.map Prod.fst) = cores (exps22.map Prod.fst) := by decide +kernel
private theorem T_eq_22 : divProd 22 = T22 := by decide +kernel
private theorem fact_22_checked : F22*T22 = factorial 22 := by
  change F22*T22 = factFrom 1 0 (0+22)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_22 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 22) : factorial 22/Q+1 ≠ y^2 := by
  rw [T_eq_22] at hd
  exact exclude exps22 certs22 fact_22_checked (by decide +kernel) (by decide +kernel)
    sBound22 matches22 check22 hQ hd
#print axioms exclude_22
private def F23 : Nat := 0x3ceea4c2b3e0d80000
private def T23 : Nat := 23
private def S23 : Nat := 4
private def exps23 : List (Nat × Nat) := [(23, 1)]
private def certs23 : List (Nat × Gap) := [(1,⟨rootFrom (F23*1) (4190765011 <<< 3) 16, 1, 3, 1, 2⟩), (23,⟨rootFrom (F23*23) (2512275368 <<< 6) 16, 1, 3, 1, 2⟩)]
private theorem check23 : (certs23.all fun (r,w) => w.check (F23*r) S23) = true := by decide +kernel
private theorem sBound23 : T23 < (S23+1)^2 := by decide +kernel
private theorem matches23 : (certs23.map Prod.fst) = cores (exps23.map Prod.fst) := by decide +kernel
private theorem T_eq_23 : divProd 23 = T23 := by decide +kernel
private theorem fact_23_checked : F23*T23 = factorial 23 := by
  change F23*T23 = factFrom 1 0 (0+23)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_23 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 23) : factorial 23/Q+1 ≠ y^2 := by
  rw [T_eq_23] at hd
  exact exclude exps23 certs23 fact_23_checked (by decide +kernel) (by decide +kernel)
    sBound23 matches23 check23 hQ hd
#print axioms exclude_23
private def F24 : Nat := 0x19f3dde126b05c00
private def T24 : Nat := 331776
private def S24 : Nat := 576
private def exps24 : List (Nat × Nat) := [(2, 12), (3, 4)]
private def certs24 : List (Nat × Gap) := [(1,⟨rootFrom (F24*1) (1367509499 <<< 0) 16, 437, 530, 47, 57⟩), (3,⟨rootFrom (F24*3) (2368595932 <<< 0) 16, 393, 493, 169, 212⟩), (2,⟨rootFrom (F24*2) (1933950480 <<< 0) 16, 444, 487, 475, 521⟩), (6,⟨rootFrom (F24*6) (3349700491 <<< 0) 16, 253, 478, 262, 495⟩)]
private theorem check24 : (certs24.all fun (r,w) => w.check (F24*r) S24) = true := by decide +kernel
private theorem sBound24 : T24 < (S24+1)^2 := by decide +kernel
private theorem matches24 : (certs24.map Prod.fst) = cores (exps24.map Prod.fst) := by decide +kernel
private theorem T_eq_24 : divProd 24 = T24 := by decide +kernel
private theorem fact_24_checked : F24*T24 = factorial 24 := by
  change F24*T24 = factFrom 1 0 (0+24)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_24 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 24) : factorial 24/Q+1 ≠ y^2 := by
  rw [T_eq_24] at hd
  exact exclude exps24 certs24 fact_24_checked (by decide +kernel) (by decide +kernel)
    sBound24 matches24 check24 hQ hd
#print axioms exclude_24
private def F25 : Nat := 0x1a46ea40c3f8f6c00000
private def T25 : Nat := 125
private def S25 : Nat := 11
private def exps25 : List (Nat × Nat) := [(5, 3)]
private def certs25 : List (Nat × Gap) := [(1,⟨rootFrom (F25*1) (2752059780 <<< 7) 16, 2, 5, 3, 7⟩), (5,⟨rootFrom (F25*5) (3076896373 <<< 8) 16, 10, 11, 1, 1⟩)]
private theorem check25 : (certs25.all fun (r,w) => w.check (F25*r) S25) = true := by decide +kernel
private theorem sBound25 : T25 < (S25+1)^2 := by decide +kernel
private theorem matches25 : (certs25.map Prod.fst) = cores (exps25.map Prod.fst) := by decide +kernel
private theorem T_eq_25 : divProd 25 = T25 := by decide +kernel
private theorem fact_25_checked : F25*T25 = factorial 25 := by
  change F25*T25 = factFrom 1 0 (0+25)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_25 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 25) : factorial 25/Q+1 ≠ y^2 := by
  rw [T_eq_25] at hd
  exact exclude exps25 certs25 fact_25_checked (by decide +kernel) (by decide +kernel)
    sBound25 matches25 check25 hQ hd
#print axioms exclude_25
private def F26 : Nat := 0x7e54f00ffcf1dd600000
private def T26 : Nat := 676
private def S26 : Nat := 26
private def exps26 : List (Nat × Nat) := [(2, 2), (13, 2)]
private def certs26 : List (Nat × Gap) := [(1,⟨rootFrom (F26*1) (3017145124 <<< 8) 16, 13, 17, 10, 13⟩), (13,⟨rootFrom (F26*13) (2719617863 <<< 10) 16, 6, 7, 19, 22⟩), (2,⟨rootFrom (F26*2) (4266887554 <<< 8) 16, 12, 25, 1, 2⟩), (26,⟨rootFrom (F26*26) (3846120466 <<< 10) 16, 11, 16, 9, 13⟩)]
private theorem check26 : (certs26.all fun (r,w) => w.check (F26*r) S26) = true := by decide +kernel
private theorem sBound26 : T26 < (S26+1)^2 := by decide +kernel
private theorem matches26 : (certs26.map Prod.fst) = cores (exps26.map Prod.fst) := by decide +kernel
private theorem T_eq_26 : divProd 26 = T26 := by decide +kernel
private theorem fact_26_checked : F26*T26 = factorial 26 := by
  change F26*T26 = factFrom 1 0 (0+26)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_26 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 26) : factorial 26/Q+1 ≠ y^2 := by
  rw [T_eq_26] at hd
  exact exclude exps26 certs26 fact_26_checked (by decide +kernel) (by decide +kernel)
    sBound26 matches26 check26 hQ hd
#print axioms exclude_26
private def F27 : Nat := 0xc5af941904b35cc800000
private def T27 : Nat := 729
private def S27 : Nat := 27
private def exps27 : List (Nat × Nat) := [(3, 6)]
private def certs27 : List (Nat × Gap) := [(1,⟨rootFrom (F27*1) (3774224024 <<< 10) 16, 1, 14, 2, 27⟩), (3,⟨rootFrom (F27*3) (3268573885 <<< 11) 16, 15, 23, 17, 26⟩)]
private theorem check27 : (certs27.all fun (r,w) => w.check (F27*r) S27) = true := by decide +kernel
private theorem sBound27 : T27 < (S27+1)^2 := by decide +kernel
private theorem matches27 : (certs27.map Prod.fst) = cores (exps27.map Prod.fst) := by decide +kernel
private theorem T_eq_27 : divProd 27 = T27 := by decide +kernel
private theorem fact_27_checked : F27*T27 = factorial 27 := by
  change F27*T27 = factFrom 1 0 (0+27)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_27 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 27) : factorial 27/Q+1 ≠ y^2 := by
  rw [T_eq_27] at hd
  exact exclude exps27 certs27 fact_27_checked (by decide +kernel) (by decide +kernel)
    sBound27 matches27 check27 hQ hd
#print axioms exclude_27
private def F28 : Nat := 0xb7d14d4cd073d74080000
private def T28 : Nat := 21952
private def S28 : Nat := 148
private def exps28 : List (Nat × Nat) := [(2, 6), (7, 3)]
private def certs28 : List (Nat × Gap) := [(1,⟨rootFrom (F28*1) (3639430309 <<< 10) 16, 31, 87, 36, 101⟩), (7,⟨rootFrom (F28*7) (2407256878 <<< 12) 16, 49, 134, 15, 41⟩), (2,⟨rootFrom (F28*2) (2573465851 <<< 11) 16, 48, 77, 53, 85⟩), (14,⟨rootFrom (F28*14) (3404375325 <<< 12) 16, 47, 103, 21, 46⟩)]
private theorem check28 : (certs28.all fun (r,w) => w.check (F28*r) S28) = true := by decide +kernel
private theorem sBound28 : T28 < (S28+1)^2 := by decide +kernel
private theorem matches28 : (certs28.map Prod.fst) = cores (exps28.map Prod.fst) := by decide +kernel
private theorem T_eq_28 : divProd 28 = T28 := by decide +kernel
private theorem fact_28_checked : F28*T28 = factorial 28 := by
  change F28*T28 = factFrom 1 0 (0+28)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_28 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 28) : factorial 28/Q+1 ≠ y^2 := by
  rw [T_eq_28] at hd
  exact exclude exps28 certs28 fact_28_checked (by decide +kernel) (by decide +kernel)
    sBound28 matches28 check28 hQ hd
#print axioms exclude_28
theorem band_19_29 {n Q y : Nat} (lo : 19 ≤ n) (hi : n < 29) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn19 : n=19
  · subst n; exact exclude_19 hQ hd
  by_cases hn20 : n=20
  · subst n; exact exclude_20 hQ hd
  by_cases hn21 : n=21
  · subst n; exact exclude_21 hQ hd
  by_cases hn22 : n=22
  · subst n; exact exclude_22 hQ hd
  by_cases hn23 : n=23
  · subst n; exact exclude_23 hQ hd
  by_cases hn24 : n=24
  · subst n; exact exclude_24 hQ hd
  by_cases hn25 : n=25
  · subst n; exact exclude_25 hQ hd
  by_cases hn26 : n=26
  · subst n; exact exclude_26 hQ hd
  by_cases hn27 : n=27
  · subst n; exact exclude_27 hQ hd
  by_cases hn28 : n=28
  · subst n; exact exclude_28 hQ hd
  omega
end KihelFarey
