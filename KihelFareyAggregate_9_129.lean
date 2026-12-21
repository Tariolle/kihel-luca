module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private noncomputable def F11 : Nat := 0x375f00
private noncomputable def T11 : Nat := 11
private noncomputable def S11 : Nat := 3
private noncomputable def exps11 : List (Nat × Nat) := [(11, 1)]
private noncomputable def certs11 : List (Nat × Gap) := [(1,⟨0x770, 2, 3, 1, 1⟩), (11,⟨0x18ad, 2, 3, 1, 1⟩)]
private theorem check11 : (certs11.all fun (r,w) => w.check (F11*r) S11) = true := by decide +kernel
private theorem sBound11 : T11 < (S11+1)^2 := by decide +kernel
private theorem matches11 : (certs11.map Prod.fst) = cores (exps11.map Prod.fst) := by decide +kernel
private theorem T_eq_11 : divProd 11 = T11 := by decide +kernel
private theorem fact_11_checked : F11*T11 = factorial 11 := by
  change F11*T11 = factFrom 1 0 (0+11)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_11 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 11) : factorial 11/Q+1 ≠ y^2 := by
  rw [T_eq_11] at hd
  exact exclude exps11 certs11 fact_11_checked (by decide +kernel) (by decide +kernel)
    sBound11 matches11 check11 hQ hd
private noncomputable def F13 : Nat := 0x1c8cfc00
private noncomputable def T13 : Nat := 13
private noncomputable def S13 : Nat := 3
private noncomputable def exps13 : List (Nat × Nat) := [(13, 1)]
private noncomputable def certs13 : List (Nat × Gap) := [(1,⟨0x557e, 0, 1, 1, 3⟩), (13,⟨0x1343f, 1, 3, 1, 2⟩)]
private theorem check13 : (certs13.all fun (r,w) => w.check (F13*r) S13) = true := by decide +kernel
private theorem sBound13 : T13 < (S13+1)^2 := by decide +kernel
private theorem matches13 : (certs13.map Prod.fst) = cores (exps13.map Prod.fst) := by decide +kernel
private theorem T_eq_13 : divProd 13 = T13 := by decide +kernel
private theorem fact_13_checked : F13*T13 = factorial 13 := by
  change F13*T13 = factFrom 1 0 (0+13)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_13 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 13) : factorial 13/Q+1 ≠ y^2 := by
  rw [T_eq_13] at hd
  exact exclude exps13 certs13 fact_13_checked (by decide +kernel) (by decide +kernel)
    sBound13 matches13 check13 hQ hd
private noncomputable def F14 : Nat := 0x1a82ea00
private noncomputable def T14 : Nat := 196
private noncomputable def S14 : Nat := 14
private noncomputable def exps14 : List (Nat × Nat) := [(2, 2), (7, 2)]
private noncomputable def certs14 : List (Nat × Gap) := [(1,⟨0x5261, 13, 14, 1, 1⟩), (7,⟨0xd9f6, 5, 6, 11, 13⟩), (2,⟨0x7481, 8, 11, 3, 4⟩), (14,⟨0x1343f, 6, 13, 1, 2⟩)]
private theorem check14 : (certs14.all fun (r,w) => w.check (F14*r) S14) = true := by decide +kernel
private theorem sBound14 : T14 < (S14+1)^2 := by decide +kernel
private theorem matches14 : (certs14.map Prod.fst) = cores (exps14.map Prod.fst) := by decide +kernel
private theorem T_eq_14 : divProd 14 = T14 := by decide +kernel
private theorem fact_14_checked : F14*T14 = factorial 14 := by
  change F14*T14 = factFrom 1 0 (0+14)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_14 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 14) : factorial 14/Q+1 ≠ y^2 := by
  rw [T_eq_14] at hd
  exact exclude exps14 certs14 fact_14_checked (by decide +kernel) (by decide +kernel)
    sBound14 matches14 check14 hQ hd
private noncomputable def F15 : Nat := 0x15a6a5800
private noncomputable def T15 : Nat := 225
private noncomputable def S15 : Nat := 15
private noncomputable def exps15 : List (Nat × Nat) := [(3, 2), (5, 2)]
private noncomputable def certs15 : List (Nat × Gap) := [(1,⟨0x129cb, 5, 7, 8, 11⟩), (5,⟨0x299e4, 4, 15, 3, 11⟩), (3,⟨0x203cc, 1, 7, 2, 13⟩), (15,⟨0x4815b, 7, 10, 5, 7⟩)]
private theorem check15 : (certs15.all fun (r,w) => w.check (F15*r) S15) = true := by decide +kernel
private theorem sBound15 : T15 < (S15+1)^2 := by decide +kernel
private theorem matches15 : (certs15.map Prod.fst) = cores (exps15.map Prod.fst) := by decide +kernel
private theorem T_eq_15 : divProd 15 = T15 := by decide +kernel
private theorem fact_15_checked : F15*T15 = factorial 15 := by
  change F15*T15 = factFrom 1 0 (0+15)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_15 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 15) : factorial 15/Q+1 ≠ y^2 := by
  rw [T_eq_15] at hd
  exact exclude exps15 certs15 fact_15_checked (by decide +kernel) (by decide +kernel)
    sBound15 matches15 check15 hQ hd
private noncomputable def F16 : Nat := 0x4c1dddd60
private noncomputable def T16 : Nat := 1024
private noncomputable def S16 : Nat := 32
private noncomputable def exps16 : List (Nat × Nat) := [(2, 10)]
private noncomputable def certs16 : List (Nat × Gap) := [(1,⟨0x22e5d, 31, 32, 1, 1⟩), (2,⟨0x315a6, 15, 31, 1, 2⟩)]
private theorem check16 : (certs16.all fun (r,w) => w.check (F16*r) S16) = true := by decide +kernel
private theorem sBound16 : T16 < (S16+1)^2 := by decide +kernel
private theorem matches16 : (certs16.map Prod.fst) = cores (exps16.map Prod.fst) := by decide +kernel
private theorem T_eq_16 : divProd 16 = T16 := by decide +kernel
private theorem fact_16_checked : F16*T16 = factorial 16 := by
  change F16*T16 = factFrom 1 0 (0+16)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_16 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 16) : factorial 16/Q+1 ≠ y^2 := by
  rw [T_eq_16] at hd
  exact exclude exps16 certs16 fact_16_checked (by decide +kernel) (by decide +kernel)
    sBound16 matches16 check16 hQ hd
private noncomputable def F17 : Nat := 0x130777758000
private noncomputable def T17 : Nat := 17
private noncomputable def S17 : Nat := 4
private noncomputable def exps17 : List (Nat × Nat) := [(17, 1)]
private noncomputable def certs17 : List (Nat × Gap) := [(1,⟨0x45cbbf, 1, 2, 2, 3⟩), (17,⟨0x11fc69d, 1, 4, 1, 3⟩)]
private theorem check17 : (certs17.all fun (r,w) => w.check (F17*r) S17) = true := by decide +kernel
private theorem sBound17 : T17 < (S17+1)^2 := by decide +kernel
private theorem matches17 : (certs17.map Prod.fst) = cores (exps17.map Prod.fst) := by decide +kernel
private theorem T_eq_17 : divProd 17 = T17 := by decide +kernel
private theorem fact_17_checked : F17*T17 = factorial 17 := by
  change F17*T17 = factFrom 1 0 (0+17)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_17 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 17) : factorial 17/Q+1 ≠ y^2 := by
  rw [T_eq_17] at hd
  exact exclude exps17 certs17 fact_17_checked (by decide +kernel) (by decide +kernel)
    sBound17 matches17 check17 hQ hd
private noncomputable def F18 : Nat := 0xff9a056000
private noncomputable def T18 : Nat := 5832
private noncomputable def S18 : Nat := 76
private noncomputable def exps18 : List (Nat × Nat) := [(2, 3), (3, 6)]
private noncomputable def certs18 : List (Nat × Gap) := [(1,⟨0xffccf, 17, 20, 57, 67⟩), (3,⟨0x1bb0f5, 5, 17, 18, 61⟩), (2,⟨0x169c1c, 11, 58, 4, 21⟩), (6,⟨0x27294d, 0, 1, 1, 76⟩)]
private theorem check18 : (certs18.all fun (r,w) => w.check (F18*r) S18) = true := by decide +kernel
private theorem sBound18 : T18 < (S18+1)^2 := by decide +kernel
private theorem matches18 : (certs18.map Prod.fst) = cores (exps18.map Prod.fst) := by decide +kernel
private theorem T_eq_18 : divProd 18 = T18 := by decide +kernel
private theorem fact_18_checked : F18*T18 = factorial 18 := by
  change F18*T18 = factFrom 1 0 (0+18)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_18 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 18) : factorial 18/Q+1 ≠ y^2 := by
  rw [T_eq_18] at hd
  exact exclude exps18 certs18 fact_18_checked (by decide +kernel) (by decide +kernel)
    sBound18 matches18 check18 hQ hd
theorem band_9_19 {n Q y : Nat} (lo : 9 ≤ n) (hi : n < 19) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn9 : n=9
  · subst n; exact exclude_9 hQ hd
  by_cases hn10 : n=10
  · subst n; exact exclude_10 hQ hd
  by_cases hn11 : n=11
  · subst n; exact exclude_11 hQ hd
  by_cases hn12 : n=12
  · subst n; exact exclude_12 hQ hd
  by_cases hn13 : n=13
  · subst n; exact exclude_13 hQ hd
  by_cases hn14 : n=14
  · subst n; exact exclude_14 hQ hd
  by_cases hn15 : n=15
  · subst n; exact exclude_15 hQ hd
  by_cases hn16 : n=16
  · subst n; exact exclude_16 hQ hd
  by_cases hn17 : n=17
  · subst n; exact exclude_17 hQ hd
  by_cases hn18 : n=18
  · subst n; exact exclude_18 hQ hd
  omega

private noncomputable def F19 : Nat := 0x16beecca730000
private noncomputable def T19 : Nat := 19
private noncomputable def S19 : Nat := 4
private noncomputable def exps19 : List (Nat × Nat) := [(19, 1)]
private noncomputable def certs19 : List (Nat × Gap) := [(1,⟨0x4c4edf2, 1, 4, 1, 3⟩), (19,⟨0x14c9e880, 1, 2, 2, 3⟩)]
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
private noncomputable def F20 : Nat := 0x11496c47f1000
private noncomputable def T20 : Nat := 8000
private noncomputable def S20 : Nat := 89
private noncomputable def exps20 : List (Nat × Nat) := [(2, 6), (5, 3)]
private noncomputable def certs20 : List (Nat × Gap) := [(1,⟨0x10a186c, 74, 89, 5, 6⟩), (5,⟨0x25301e6, 5, 7, 63, 88⟩), (2,⟨0x17850d4, 14, 57, 15, 61⟩), (10,⟨0x34977b2, 5, 6, 71, 85⟩)]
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
private noncomputable def F21 : Nat := 0x19b9736b0e40000
private noncomputable def T21 : Nat := 441
private noncomputable def S21 : Nat := 21
private noncomputable def exps21 : List (Nat × Nat) := [(3, 2), (7, 2)]
private noncomputable def certs21 : List (Nat × Gap) := [(1,⟨0x1449a68e, 11, 19, 7, 12⟩), (7,⟨0x35ad1ba0, 9, 16, 4, 7⟩), (3,⟨0x2323aaaf, 8, 21, 5, 13⟩), (21,⟨0x5cf84c0c, 5, 8, 12, 19⟩)]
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
private noncomputable def F22 : Nat := 0x203a85b108660000
private noncomputable def T22 : Nat := 484
private noncomputable def S22 : Nat := 22
private noncomputable def exps22 : List (Nat × Nat) := [(2, 2), (11, 2)]
private noncomputable def certs22 : List (Nat × Gap) := [(1,⟨0x5ad51735, 4, 21, 1, 5⟩), (11,⟨0x12d41c6e4, 1, 4, 5, 19⟩), (2,⟨0x8074d60f, 7, 19, 3, 8⟩), (22,⟨0x1aa0aa9b2, 2, 11, 3, 16⟩)]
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
private noncomputable def F23 : Nat := 0x3ceea4c2b3e0d80000
private noncomputable def T23 : Nat := 23
private noncomputable def S23 : Nat := 4
private noncomputable def exps23 : List (Nat × Nat) := [(23, 1)]
private noncomputable def certs23 : List (Nat × Gap) := [(1,⟨0x7ce4ffe92, 1, 3, 1, 2⟩), (23,⟨0x256f91e9f9, 1, 3, 1, 2⟩)]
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
private noncomputable def F24 : Nat := 0x19f3dde126b05c00
private noncomputable def T24 : Nat := 331776
private noncomputable def S24 : Nat := 576
private noncomputable def exps24 : List (Nat × Nat) := [(2, 12), (3, 4)]
private noncomputable def certs24 : List (Nat × Gap) := [(1,⟨0x518289fa, 437, 530, 47, 57⟩), (3,⟨0x8d2de7db, 393, 493, 169, 212⟩), (2,⟨0x7345be0f, 444, 487, 475, 521⟩), (6,⟨0xc7a85f8a, 253, 478, 262, 495⟩)]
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
private noncomputable def F25 : Nat := 0x1a46ea40c3f8f6c00000
private noncomputable def T25 : Nat := 125
private noncomputable def S25 : Nat := 11
private noncomputable def exps25 : List (Nat × Nat) := [(5, 3)]
private noncomputable def certs25 : List (Nat × Gap) := [(1,⟨0x52048cc1a9, 2, 5, 3, 7⟩), (5,⟨0xb765b6745a, 10, 11, 1, 1⟩)]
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
private noncomputable def F26 : Nat := 0x7e54f00ffcf1dd600000
private noncomputable def T26 : Nat := 676
private noncomputable def S26 : Nat := 26
private noncomputable def exps26 : List (Nat × Nat) := [(2, 2), (13, 2)]
private noncomputable def certs26 : List (Nat × Gap) := [(1,⟨0xb3d5fb23d5, 13, 17, 10, 13⟩), (13,⟨0x288684d1980, 6, 7, 19, 22⟩), (2,⟨0xfe538981c6, 12, 25, 1, 2⟩), (26,⟨0x394fc9045c6, 11, 16, 9, 13⟩)]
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
private noncomputable def F27 : Nat := 0xc5af941904b35cc800000
private noncomputable def T27 : Nat := 729
private noncomputable def S27 : Nat := 27
private noncomputable def exps27 : List (Nat × Nat) := [(3, 6)]
private noncomputable def certs27 : List (Nat × Gap) := [(1,⟨0x383d85a5f10, 1, 14, 2, 27⟩), (3,⟨0x61693d5e13c, 15, 23, 17, 26⟩)]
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
private noncomputable def F28 : Nat := 0xb7d14d4cd073d74080000
private noncomputable def T28 : Nat := 21952
private noncomputable def S28 : Nat := 148
private noncomputable def exps28 : List (Nat × Nat) := [(2, 6), (7, 3)]
private noncomputable def certs28 : List (Nat × Gap) := [(1,⟨0x363b5329286, 31, 87, 36, 101⟩), (7,⟨0x8f7bd32da5b, 49, 134, 15, 41⟩), (2,⟨0x4cb1fc7d71c, 48, 77, 53, 85⟩), (14,⟨0xcaeaa51c7c1, 47, 103, 21, 46⟩)]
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

private noncomputable def F29 : Nat := 0x3d925ba47ad2cd59dae000000
private noncomputable def T29 : Nat := 29
private noncomputable def S29 : Nat := 5
private noncomputable def exps29 : List (Nat × Nat) := [(29, 1)]
private noncomputable def certs29 : List (Nat × Gap) := [(1,⟨0x1f631631fc3fc, 2, 5, 1, 2⟩), (29,⟨0xa9064420755ee, 3, 5, 2, 3⟩)]
private theorem check29 : (certs29.all fun (r,w) => w.check (F29*r) S29) = true := by decide +kernel
private theorem sBound29 : T29 < (S29+1)^2 := by decide +kernel
private theorem matches29 : (certs29.map Prod.fst) = cores (exps29.map Prod.fst) := by decide +kernel
private theorem T_eq_29 : divProd 29 = T29 := by decide +kernel
private theorem fact_29_checked : F29*T29 = factorial 29 := by
  change F29*T29 = factFrom 1 0 (0+29)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_29 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 29) : factorial 29/Q+1 ≠ y^2 := by
  rw [T_eq_29] at hd
  exact exclude exps29 certs29 fact_29_checked (by decide +kernel) (by decide +kernel)
    sBound29 matches29 check29 hQ hd
private noncomputable def F30 : Nat := 0x10ee108d1a43377a5400000
private noncomputable def T30 : Nat := 810000
private noncomputable def S30 : Nat := 900
private noncomputable def exps30 : List (Nat × Nat) := [(2, 4), (3, 4), (5, 4)]
private noncomputable def certs30 : List (Nat × Gap) := [(1,⟨0x107559ec029e, 755, 899, 194, 231⟩), (5,⟨0x24cd56fec23f, 37, 324, 78, 683⟩), (3,⟨0x1c81bd0aef1d, 357, 605, 488, 827⟩), (15,⟨0x3fbe3d3f9d89, 203, 276, 495, 673⟩), (2,⟨0x1746941802ad, 201, 446, 233, 517⟩), (10,⟨0x340bc95bbb73, 9, 598, 7, 465⟩), (6,⟨0x28508f893eb1, 237, 778, 46, 151⟩), (30,⟨0x5a2579aae943, 333, 484, 580, 843⟩)]
private theorem check30 : (certs30.all fun (r,w) => w.check (F30*r) S30) = true := by decide +kernel
private theorem sBound30 : T30 < (S30+1)^2 := by decide +kernel
private theorem matches30 : (certs30.map Prod.fst) = cores (exps30.map Prod.fst) := by decide +kernel
private theorem T_eq_30 : divProd 30 = T30 := by decide +kernel
private theorem fact_30_checked : F30*T30 = factorial 30 := by
  change F30*T30 = factFrom 1 0 (0+30)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_30 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 30) : factorial 30/Q+1 ≠ y^2 := by
  rw [T_eq_30] at hd
  exact exclude exps30 certs30 fact_30_checked (by decide +kernel) (by decide +kernel)
    sBound30 matches30 check30 hQ hd
private noncomputable def F31 : Nat := 0xd13f6370f96865df5dd54000000
private noncomputable def T31 : Nat := 31
private noncomputable def S31 : Nat := 5
private noncomputable def exps31 : List (Nat × Nat) := [(31, 1)]
private noncomputable def certs31 : List (Nat × Gap) := [(1,⟨0x39dc9021b9366b, 4, 5, 1, 1⟩), (31,⟨0x14228dc4812befd, 1, 4, 1, 3⟩)]
private theorem check31 : (certs31.all fun (r,w) => w.check (F31*r) S31) = true := by decide +kernel
private theorem sBound31 : T31 < (S31+1)^2 := by decide +kernel
private theorem matches31 : (certs31.map Prod.fst) = cores (exps31.map Prod.fst) := by decide +kernel
private theorem T_eq_31 : divProd 31 = T31 := by decide +kernel
private theorem fact_31_checked : F31*T31 = factorial 31 := by
  change F31*T31 = factFrom 1 0 (0+31)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_31 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 31) : factorial 31/Q+1 ≠ y^2 := by
  rw [T_eq_31] at hd
  exact exclude exps31 certs31 fact_31_checked (by decide +kernel) (by decide +kernel)
    sBound31 matches31 check31 hQ hd
private noncomputable def F32 : Nat := 0x655ab42ab8ce915831734b0000
private noncomputable def T32 : Nat := 32768
private noncomputable def S32 : Nat := 181
private noncomputable def exps32 : List (Nat × Nat) := [(2, 15)]
private noncomputable def certs32 : List (Nat × Gap) := [(1,⟨0xa1146e24095f7, 54, 59, 119, 130⟩), (2,⟨0xe3cd1e70980f3, 107, 138, 38, 49⟩)]
private theorem check32 : (certs32.all fun (r,w) => w.check (F32*r) S32) = true := by decide +kernel
private theorem sBound32 : T32 < (S32+1)^2 := by decide +kernel
private theorem matches32 : (certs32.map Prod.fst) = cores (exps32.map Prod.fst) := by decide +kernel
private theorem T_eq_32 : divProd 32 = T32 := by decide +kernel
private theorem fact_32_checked : F32*T32 = factorial 32 := by
  change F32*T32 = factFrom 1 0 (0+32)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_32 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 32) : factorial 32/Q+1 ≠ y^2 := by
  rw [T_eq_32] at hd
  exact exclude exps32 certs32 fact_32_checked (by decide +kernel) (by decide +kernel)
    sBound32 matches32 check32 hQ hd
private noncomputable def F33 : Nat := 0x18921c29631acde6d5af580000000
private noncomputable def T33 : Nat := 1089
private noncomputable def S33 : Nat := 33
private noncomputable def exps33 : List (Nat × Nat) := [(3, 2), (11, 2)]
private noncomputable def certs33 : List (Nat × Gap) := [(1,⟨0x13d3da8acf8c630, 20, 29, 9, 13⟩), (11,⟨0x41c2b3c00d79d4a, 6, 19, 7, 22⟩), (3,⟨0x2257a2ef78e542d, 22, 27, 9, 11⟩), (33,⟨0x71e68f384c079e3, 1, 4, 8, 31⟩)]
private theorem check33 : (certs33.all fun (r,w) => w.check (F33*r) S33) = true := by decide +kernel
private theorem sBound33 : T33 < (S33+1)^2 := by decide +kernel
private theorem matches33 : (certs33.map Prod.fst) = cores (exps33.map Prod.fst) := by decide +kernel
private theorem T_eq_33 : divProd 33 = T33 := by decide +kernel
private theorem fact_33_checked : F33*T33 = factorial 33 := by
  change F33*T33 = factFrom 1 0 (0+33)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_33 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 33) : factorial 33/Q+1 ≠ y^2 := by
  rw [T_eq_33] at hd
  exact exclude exps33 certs33 fact_33_checked (by decide +kernel) (by decide +kernel)
    sBound33 matches33 check33 hQ hd
private noncomputable def F34 : Nat := 0x312fc86006dcb779dbc33ec0000000
private noncomputable def T34 : Nat := 1156
private noncomputable def S34 : Nat := 34
private noncomputable def exps34 : List (Nat × Nat) := [(2, 2), (17, 2)]
private noncomputable def certs34 : List (Nat × Gap) := [(1,⟨0x70368e91cb60f90, 21, 32, 2, 3⟩), (17,⟨0x1ceaaa0df6b2cd46, 6, 23, 5, 19⟩), (2,⟨0x9eb17c83c198297, 5, 11, 11, 24⟩), (34,⟨0x28e4f2be4c118c46, 26, 31, 21, 25⟩)]
private theorem check34 : (certs34.all fun (r,w) => w.check (F34*r) S34) = true := by decide +kernel
private theorem sBound34 : T34 < (S34+1)^2 := by decide +kernel
private theorem matches34 : (certs34.map Prod.fst) = cores (exps34.map Prod.fst) := by decide +kernel
private theorem T_eq_34 : divProd 34 = T34 := by decide +kernel
private theorem fact_34_checked : F34*T34 = factorial 34 := by
  change F34*T34 = factFrom 1 0 (0+34)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_34 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 34) : factorial 34/Q+1 ≠ y^2 := by
  rw [T_eq_34] at hd
  exact exclude exps34 certs34 fact_34_checked (by decide +kernel) (by decide +kernel)
    sBound34 matches34 check34 hQ hd
private noncomputable def F35 : Nat := 0x6589098465efd9d5269136900000000
private noncomputable def T35 : Nat := 1225
private noncomputable def S35 : Nat := 35
private noncomputable def exps35 : List (Nat × Nat) := [(5, 2), (7, 2)]
private noncomputable def certs35 : List (Nat × Gap) := [(1,⟨0x284e4eda03f00a79, 6, 13, 13, 28⟩), (7,⟨0x6aa3ad4d03df2eb8, 17, 35, 1, 2⟩), (5,⟨0x5a20702972473df3, 5, 29, 4, 23⟩), (35,⟨0xee73eef5d02e1136, 11, 34, 1, 3⟩)]
private theorem check35 : (certs35.all fun (r,w) => w.check (F35*r) S35) = true := by decide +kernel
private theorem sBound35 : T35 < (S35+1)^2 := by decide +kernel
private theorem matches35 : (certs35.map Prod.fst) = cores (exps35.map Prod.fst) := by decide +kernel
private theorem T_eq_35 : divProd 35 = T35 := by decide +kernel
private theorem fact_35_checked : F35*T35 = factorial 35 := by
  change F35*T35 = factFrom 1 0 (0+35)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_35 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 35) : factorial 35/Q+1 ≠ y^2 := by
  rw [T_eq_35] at hd
  exact exclude exps35 certs35 fact_35_checked (by decide +kernel) (by decide +kernel)
    sBound35 matches35 check35 hQ hd
private noncomputable def F36 : Nat := 0x71bedb7d069f21721e902e6000000
private noncomputable def T36 : Nat := 10077696
private noncomputable def S36 : Nat := 3174
private noncomputable def exps36 : List (Nat × Nat) := [(2, 9), (3, 9)]
private noncomputable def certs36 : List (Nat × Gap) := [(1,⟨0x2aa91e7596f66bb, 1129, 2854, 233, 589⟩), (3,⟨0x49e3eed5f03de24, 296, 2927, 287, 2838⟩), (2,⟨0x3c54cb699da1a78, 1310, 3009, 229, 526⟩), (6,⟨0x687f2b3eb4e01b2, 1561, 3144, 71, 143⟩)]
private theorem check36 : (certs36.all fun (r,w) => w.check (F36*r) S36) = true := by decide +kernel
private theorem sBound36 : T36 < (S36+1)^2 := by decide +kernel
private theorem matches36 : (certs36.map Prod.fst) = cores (exps36.map Prod.fst) := by decide +kernel
private theorem T_eq_36 : divProd 36 = T36 := by decide +kernel
private theorem fact_36_checked : F36*T36 = factorial 36 := by
  change F36*T36 = factFrom 1 0 (0+36)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_36 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 36) : factorial 36/Q+1 ≠ y^2 := by
  rw [T_eq_36] at hd
  exact exclude exps36 certs36 fact_36_checked (by decide +kernel) (by decide +kernel)
    sBound36 matches36 check36 hQ hd
private noncomputable def F37 : Nat := 0x44530acb7ba83a111287cf3b3e400000000
private noncomputable def T37 : Nat := 37
private noncomputable def S37 : Nat := 6
private noncomputable def exps37 : List (Nat × Nat) := [(37, 1)]
private noncomputable def certs37 : List (Nat × Gap) := [(1,⟨0x21103caed73ae897a3, 2, 5, 1, 2⟩), (37,⟨0xc91df1a584afb358fa, 2, 3, 3, 4⟩)]
private theorem check37 : (certs37.all fun (r,w) => w.check (F37*r) S37) = true := by decide +kernel
private theorem sBound37 : T37 < (S37+1)^2 := by decide +kernel
private theorem matches37 : (certs37.map Prod.fst) = cores (exps37.map Prod.fst) := by decide +kernel
private theorem T_eq_37 : divProd 37 = T37 := by decide +kernel
private theorem fact_37_checked : F37*T37 = factorial 37 := by
  change F37*T37 = factFrom 1 0 (0+37)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_37 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 37) : factorial 37/Q+1 ≠ y^2 := by
  rw [T_eq_37] at hd
  exact exclude exps37 certs37 fact_37_checked (by decide +kernel) (by decide +kernel)
    sBound37 matches37 check37 hQ hd
private noncomputable def F38 : Nat := 0x4286c067cffb60f5acfd7fac35e00000000
private noncomputable def T38 : Nat := 1444
private noncomputable def S38 : Nat := 38
private noncomputable def exps38 : List (Nat × Nat) := [(2, 2), (19, 2)]
private noncomputable def certs38 : List (Nat × Gap) := [(1,⟨0x20a01f7c763257f9e7, 5, 37, 3, 22⟩), (19,⟨0x8e360f620f0a647224, 13, 20, 15, 23⟩), (2,⟨0x2e23af843649e28a5a, 2, 37, 1, 18⟩), (38,⟨0xc91df1a584afb358fa, 26, 35, 3, 4⟩)]
private theorem check38 : (certs38.all fun (r,w) => w.check (F38*r) S38) = true := by decide +kernel
private theorem sBound38 : T38 < (S38+1)^2 := by decide +kernel
private theorem matches38 : (certs38.map Prod.fst) = cores (exps38.map Prod.fst) := by decide +kernel
private theorem T_eq_38 : divProd 38 = T38 := by decide +kernel
private theorem fact_38_checked : F38*T38 = factorial 38 := by
  change F38*T38 = factFrom 1 0 (0+38)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_38 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 38) : factorial 38/Q+1 ≠ y^2 := by
  rw [T_eq_38] at hd
  exact exclude exps38 certs38 fact_38_checked (by decide +kernel) (by decide +kernel)
    sBound38 matches38 check38 hQ hd
theorem band_29_39 {n Q y : Nat} (lo : 29 ≤ n) (hi : n < 39) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn29 : n=29
  · subst n; exact exclude_29 hQ hd
  by_cases hn30 : n=30
  · subst n; exact exclude_30 hQ hd
  by_cases hn31 : n=31
  · subst n; exact exclude_31 hQ hd
  by_cases hn32 : n=32
  · subst n; exact exclude_32 hQ hd
  by_cases hn33 : n=33
  · subst n; exact exclude_33 hQ hd
  by_cases hn34 : n=34
  · subst n; exact exclude_34 hQ hd
  by_cases hn35 : n=35
  · subst n; exact exclude_35 hQ hd
  by_cases hn36 : n=36
  · subst n; exact exclude_36 hQ hd
  by_cases hn37 : n=37
  · subst n; exact exclude_37 hQ hd
  by_cases hn38 : n=38
  · subst n; exact exclude_38 hQ hd
  omega

private noncomputable def F39 : Nat := 0x99f2e7e9ab234131f46b714b3b0800000000
private noncomputable def T39 : Nat := 1521
private noncomputable def S39 : Nat := 39
private noncomputable def exps39 : List (Nat × Nat) := [(3, 2), (13, 2)]
private noncomputable def certs39 : List (Nat × Gap) := [(1,⟨0xc68594d28cd48e6fbb, 4, 37, 1, 9⟩), (13,⟨0x2cbc7d14200eae24175, 38, 39, 1, 1⟩), (3,⟨0x157d98f9d8ff1f0ef4b, 24, 37, 13, 20⟩), (39,⟨0x4d7c4ac798b790f184f, 7, 39, 2, 11⟩)]
private theorem check39 : (certs39.all fun (r,w) => w.check (F39*r) S39) = true := by decide +kernel
private theorem sBound39 : T39 < (S39+1)^2 := by decide +kernel
private theorem matches39 : (certs39.map Prod.fst) = cores (exps39.map Prod.fst) := by decide +kernel
private theorem T_eq_39 : divProd 39 = T39 := by decide +kernel
private theorem fact_39_checked : F39*T39 = factorial 39 := by
  change F39*T39 = factFrom 1 0 (0+39)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_39 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 39) : factorial 39/Q+1 ≠ y^2 := by
  rw [T_eq_39] at hd
  exact exclude exps39 certs39 fact_39_checked (by decide +kernel) (by decide +kernel)
    sBound39 matches39 check39 hQ hd
private noncomputable def F40 : Nat := 0x3a89ff398e737c4f79ad34ffff994000000
private noncomputable def T40 : Nat := 2560000
private noncomputable def S40 : Nat := 1600
private noncomputable def exps40 : List (Nat × Nat) := [(2, 12), (5, 4)]
private noncomputable def certs40 : List (Nat × Gap) := [(1,⟨0x1e9ab527077febfb35, 383, 1494, 131, 511⟩), (5,⟨0x446ef057a4cf129508, 36, 1529, 17, 722⟩), (2,⟨0x2b47f324fb1d863b0e, 925, 1066, 761, 877⟩), (10,⟨0x60c78559d7dad23cde, 523, 1259, 248, 597⟩)]
private theorem check40 : (certs40.all fun (r,w) => w.check (F40*r) S40) = true := by decide +kernel
private theorem sBound40 : T40 < (S40+1)^2 := by decide +kernel
private theorem matches40 : (certs40.map Prod.fst) = cores (exps40.map Prod.fst) := by decide +kernel
private theorem T_eq_40 : divProd 40 = T40 := by decide +kernel
private theorem fact_40_checked : F40*T40 = factorial 40 := by
  change F40*T40 = factFrom 1 0 (0+40)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_40 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 40) : factorial 40/Q+1 ≠ y^2 := by
  rw [T_eq_40] at hd
  exact exclude exps40 certs40 fact_40_checked (by decide +kernel) (by decide +kernel)
    sBound40 matches40 check40 hQ hd
private noncomputable def F41 : Nat := 0x8eeae81b84c7f27e080fde64ff05254000000000
private noncomputable def T41 : Nat := 41
private noncomputable def S41 : Nat := 6
private noncomputable def exps41 : List (Nat × Nat) := [(41, 1)]
private noncomputable def certs41 : List (Nat × Gap) := [(1,⟨0xbf46ec33eedf82e20cda, 1, 6, 1, 5⟩), (41,⟨0x4c8c54a13c86176ac3ab9, 1, 3, 2, 5⟩)]
private theorem check41 : (certs41.all fun (r,w) => w.check (F41*r) S41) = true := by decide +kernel
private theorem sBound41 : T41 < (S41+1)^2 := by decide +kernel
private theorem matches41 : (certs41.map Prod.fst) = cores (exps41.map Prod.fst) := by decide +kernel
private theorem T_eq_41 : divProd 41 = T41 := by decide +kernel
private theorem fact_41_checked : F41*T41 = factorial 41 := by
  change F41*T41 = factFrom 1 0 (0+41)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_41 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 41) : factorial 41/Q+1 ≠ y^2 := by
  rw [T_eq_41] at hd
  exact exclude exps41 certs41 fact_41_checked (by decide +kernel) (by decide +kernel)
    sBound41 matches41 check41 hQ hd
private noncomputable def F42 : Nat := 0x143f3e6ec4005a14e54023ede9238800000000
private noncomputable def T42 : Nat := 3111696
private noncomputable def S42 : Nat := 1764
private noncomputable def exps42 : List (Nat × Nat) := [(2, 4), (3, 4), (7, 4)]
private noncomputable def certs42 : List (Nat × Gap) := [(1,⟨0x47fea7de260986cf40c, 218, 929, 371, 1581⟩), (7,⟨0xbe7aee7b693e48c698f, 267, 1760, 218, 1437⟩), (3,⟨0x7cb2d50798f24ae8e1a, 1076, 1469, 397, 542⟩), (21,⟨0x149ebe000698a140af8d, 74, 1735, 9, 211⟩), (2,⟨0x65d0e2200f6bc069352, 610, 1103, 537, 971⟩), (14,⟨0x10d6132fcb03cc289f67, 217, 249, 1458, 1673⟩), (6,⟨0xb059b3c1899d3d6177e, 27, 617, 74, 1691⟩), (42,⟨0x1d2944cfb5886a71d0a2, 751, 844, 1179, 1325⟩)]
private theorem check42 : (certs42.all fun (r,w) => w.check (F42*r) S42) = true := by decide +kernel
private theorem sBound42 : T42 < (S42+1)^2 := by decide +kernel
private theorem matches42 : (certs42.map Prod.fst) = cores (exps42.map Prod.fst) := by decide +kernel
private theorem T_eq_42 : divProd 42 = T42 := by decide +kernel
private theorem fact_42_checked : F42*T42 = factorial 42 := by
  change F42*T42 = factFrom 1 0 (0+42)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_42 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 42) : factorial 42/Q+1 ≠ y^2 := by
  rw [T_eq_42] at hd
  exact exclude exps42 certs42 fact_42_checked (by decide +kernel) (by decide +kernel)
    sBound42 matches42 check42 hQ hd
private noncomputable def F43 : Nat := 0x3c1581d491b28f523c23abdf35b689c908000000000
private noncomputable def T43 : Nat := 43
private noncomputable def S43 : Nat := 6
private noncomputable def exps43 : List (Nat × Nat) := [(43, 1)]
private noncomputable def certs43 : List (Nat × Gap) := [(1,⟨0x1f016bcb6be19a4ec1a44d, 5, 6, 1, 1⟩), (43,⟨0xcb512695f7b4805abe9d0e, 2, 3, 3, 4⟩)]
private theorem check43 : (certs43.all fun (r,w) => w.check (F43*r) S43) = true := by decide +kernel
private theorem sBound43 : T43 < (S43+1)^2 := by decide +kernel
private theorem matches43 : (certs43.map Prod.fst) = cores (exps43.map Prod.fst) := by decide +kernel
private theorem T_eq_43 : divProd 43 = T43 := by decide +kernel
private theorem fact_43_checked : F43*T43 = factorial 43 := by
  change F43*T43 = factFrom 1 0 (0+43)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_43 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 43) : factorial 43/Q+1 ≠ y^2 := by
  rw [T_eq_43] at hd
  exact exclude exps43 certs43 fact_43_checked (by decide +kernel) (by decide +kernel)
    sBound43 matches43 check43 hQ hd
private noncomputable def F44 : Nat := 0x155a27ca7bb5ef3ad80436bb392bb6411800000000
private noncomputable def T44 : Nat := 85184
private noncomputable def S44 : Nat := 291
private noncomputable def exps44 : List (Nat × Nat) := [(2, 6), (11, 3)]
private noncomputable def certs44 : List (Nat × Gap) := [(1,⟨0x49eef6c22b87747e16c4b, 100, 103, 267, 275⟩), (11,⟨0xf535a33edbca463e63613, 10, 267, 3, 80⟩), (2,⟨0x688ec4dff59d277f439a8, 144, 215, 71, 106⟩), (22,⟨0x15ac7546b62b7a71ad94ae, 85, 274, 9, 29⟩)]
private theorem check44 : (certs44.all fun (r,w) => w.check (F44*r) S44) = true := by decide +kernel
private theorem sBound44 : T44 < (S44+1)^2 := by decide +kernel
private theorem matches44 : (certs44.map Prod.fst) = cores (exps44.map Prod.fst) := by decide +kernel
private theorem T_eq_44 : divProd 44 = T44 := by decide +kernel
private theorem fact_44_checked : F44*T44 = factorial 44 := by
  change F44*T44 = factFrom 1 0 (0+44)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_44 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 44) : factorial 44/Q+1 ≠ y^2 := by
  rw [T_eq_44] at hd
  exact exclude exps44 certs44 fact_44_checked (by decide +kernel) (by decide +kernel)
    sBound44 matches44 check44 hQ hd
private noncomputable def F45 : Nat := 0x382343d3e1c284a4d26bea8a01e4937220000000000
private noncomputable def T45 : Nat := 91125
private noncomputable def S45 : Nat := 301
private noncomputable def exps45 : List (Nat × Nat) := [(3, 6), (5, 3)]
private noncomputable def certs45 : List (Nat × Gap) := [(1,⟨0x1df8555fdc4913f68efda8, 20, 273, 17, 232⟩), (5,⟨0x4303dbf70ed1c81f206703, 2, 107, 5, 267⟩), (3,⟨0x33e8df15a75b5f0686b6a2, 29, 236, 22, 179⟩), (15,⟨0x7412d1e19a5239609f601d, 5, 8, 187, 299⟩)]
private theorem check45 : (certs45.all fun (r,w) => w.check (F45*r) S45) = true := by decide +kernel
private theorem sBound45 : T45 < (S45+1)^2 := by decide +kernel
private theorem matches45 : (certs45.map Prod.fst) = cores (exps45.map Prod.fst) := by decide +kernel
private theorem T_eq_45 : divProd 45 = T45 := by decide +kernel
private theorem fact_45_checked : F45*T45 = factorial 45 := by
  change F45*T45 = factFrom 1 0 (0+45)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_45 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 45) : factorial 45/Q+1 ≠ y^2 := by
  rw [T_eq_45] at hd
  exact exclude exps45 certs45 fact_45_checked (by decide +kernel) (by decide +kernel)
    sBound45 matches45 check45 hQ hd
private noncomputable def F46 : Nat := 0x1b267ab73634cce77af8029d8254cb34ff830000000000
private noncomputable def T46 : Nat := 2116
private noncomputable def S46 : Nat := 46
private noncomputable def exps46 : List (Nat × Nat) := [(2, 2), (23, 2)]
private noncomputable def certs46 : List (Nat × Gap) := [(1,⟨0x535e99d7b4f74beb6f10ad7, 45, 46, 1, 1⟩), (23,⟨0x18fd384b6cd81cd6df07ec64, 5, 28, 7, 39⟩), (2,⟨0x75e6fee7472307656b41e7f, 5, 8, 27, 43⟩), (46,⟨0x235708ff48d0a0886a165297, 21, 40, 10, 19⟩)]
private theorem check46 : (certs46.all fun (r,w) => w.check (F46*r) S46) = true := by decide +kernel
private theorem sBound46 : T46 < (S46+1)^2 := by decide +kernel
private theorem matches46 : (certs46.map Prod.fst) = cores (exps46.map Prod.fst) := by decide +kernel
private theorem T_eq_46 : divProd 46 = T46 := by decide +kernel
private theorem fact_46_checked : F46*T46 = factorial 46 := by
  change F46*T46 = factFrom 1 0 (0+46)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_46 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 46) : factorial 46/Q+1 ≠ y^2 := by
  rw [T_eq_46] at hd
  exact exclude exps46 certs46 fact_46_checked (by decide +kernel) (by decide +kernel)
    sBound46 matches46 check46 hQ hd
private noncomputable def F47 : Nat := 0xe06a0e525c0c6da95469f59de944dfa20ff6cc0000000000
private noncomputable def T47 : Nat := 47
private noncomputable def S47 : Nat := 6
private noncomputable def exps47 : List (Nat × Nat) := [(47, 1)]
private noncomputable def certs47 : List (Nat × Gap) := [(1,⟨0xefaffa4c2846fa44df4ff2cf, 2, 3, 3, 4⟩), (47,⟨0x66b36d045fd244494a90314a9, 1, 2, 3, 5⟩)]
private theorem check47 : (certs47.all fun (r,w) => w.check (F47*r) S47) = true := by decide +kernel
private theorem sBound47 : T47 < (S47+1)^2 := by decide +kernel
private theorem matches47 : (certs47.map Prod.fst) = cores (exps47.map Prod.fst) := by decide +kernel
private theorem T_eq_47 : divProd 47 = T47 := by decide +kernel
private theorem fact_47_checked : F47*T47 = factorial 47 := by
  change F47*T47 = factFrom 1 0 (0+47)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_47 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 47) : factorial 47/Q+1 ≠ y^2 := by
  rw [T_eq_47] at hd
  exact exclude exps47 certs47 fact_47_checked (by decide +kernel) (by decide +kernel)
    sBound47 matches47 check47 hQ hd
private noncomputable def F48 : Nat := 0x823737b7b0ab8ea49f99230fc690428d718f34000000
private noncomputable def T48 : Nat := 254803968
private noncomputable def S48 : Nat := 15962
private noncomputable def exps48 : List (Nat × Nat) := [(2, 20), (3, 5)]
private noncomputable def certs48 : List (Nat × Gap) := [(1,⟨0xb6945007c6cb2410848e90, 2099, 4052, 7404, 14293⟩), (3,⟨0x13c3c98a1b04a61dc89d26a, 1529, 2311, 9043, 13668⟩), (2,⟨0x10234c8b532c9da21ecb037, 11421, 15214, 3535, 4709⟩), (6,⟨0x1bf39ea94db91c827f165fa, 2889, 10630, 1900, 6991⟩)]
private theorem check48 : (certs48.all fun (r,w) => w.check (F48*r) S48) = true := by decide +kernel
private theorem sBound48 : T48 < (S48+1)^2 := by decide +kernel
private theorem matches48 : (certs48.map Prod.fst) = cores (exps48.map Prod.fst) := by decide +kernel
private theorem T_eq_48 : divProd 48 = T48 := by decide +kernel
private theorem fact_48_checked : F48*T48 = factorial 48 := by
  change F48*T48 = factFrom 1 0 (0+48)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_48 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 48) : factorial 48/Q+1 ≠ y^2 := by
  rw [T_eq_48] at hd
  exact exclude exps48 certs48 fact_48_checked (by decide +kernel) (by decide +kernel)
    sBound48 matches48 check48 hQ hd
theorem band_39_49 {n Q y : Nat} (lo : 39 ≤ n) (hi : n < 49) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn39 : n=39
  · subst n; exact exclude_39 hQ hd
  by_cases hn40 : n=40
  · subst n; exact exclude_40 hQ hd
  by_cases hn41 : n=41
  · subst n; exact exclude_41 hQ hd
  by_cases hn42 : n=42
  · subst n; exact exclude_42 hQ hd
  by_cases hn43 : n=43
  · subst n; exact exclude_43 hQ hd
  by_cases hn44 : n=44
  · subst n; exact exclude_44 hQ hd
  by_cases hn45 : n=45
  · subst n; exact exclude_45 hQ hd
  by_cases hn46 : n=46
  · subst n; exact exclude_46 hQ hd
  by_cases hn47 : n=47
  · subst n; exact exclude_47 hQ hd
  by_cases hn48 : n=48
  · subst n; exact exclude_48 hQ hd
  omega

private noncomputable def F49 : Nat := 0x11a858450d3e1eea09a456536cc86b4f77418fc400000000000
private noncomputable def T49 : Nat := 343
private noncomputable def S49 : Nat := 18
private noncomputable def exps49 : List (Nat × Nat) := [(7, 3)]
private noncomputable def certs49 : List (Nat × Gap) := [(1,⟨0x10cef1d1f410e80799ac6627d5, 3, 10, 4, 13⟩), (7,⟨0x2c788576bcca75c3036196ffd1, 8, 17, 1, 2⟩)]
private theorem check49 : (certs49.all fun (r,w) => w.check (F49*r) S49) = true := by decide +kernel
private theorem sBound49 : T49 < (S49+1)^2 := by decide +kernel
private theorem matches49 : (certs49.map Prod.fst) = cores (exps49.map Prod.fst) := by decide +kernel
private theorem T_eq_49 : divProd 49 = T49 := by decide +kernel
private theorem fact_49_checked : F49*T49 = factorial 49 := by
  change F49*T49 = factFrom 1 0 (0+49)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_49 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 49) : factorial 49/Q+1 ≠ y^2 := by
  rw [T_eq_49] at hd
  exact exclude exps49 certs49 fact_49_checked (by decide +kernel) (by decide +kernel)
    sBound49 matches49 check49 hQ hd
private noncomputable def F50 : Nat := 0x26c30f97fdf0d0c3e8eddf7fd6a2405ae290bd700000000000
private noncomputable def T50 : Nat := 125000
private noncomputable def S50 : Nat := 353
private noncomputable def exps50 : List (Nat × Nat) := [(2, 3), (5, 6)]
private noncomputable def certs50 : List (Nat × Gap) := [(1,⟨0x639d53eb407dd4961c0dcd1e5, 1, 155, 2, 309⟩), (5,⟨0xdebeb3d6c8f69ad454b2833ba, 141, 353, 2, 5⟩), (2,⟨0x8ce052da69011f0c95001f79c, 17, 172, 26, 263⟩), (10,⟨0x13b02477bd31a63405af072d7f, 30, 193, 37, 238⟩)]
private theorem check50 : (certs50.all fun (r,w) => w.check (F50*r) S50) = true := by decide +kernel
private theorem sBound50 : T50 < (S50+1)^2 := by decide +kernel
private theorem matches50 : (certs50.map Prod.fst) = cores (exps50.map Prod.fst) := by decide +kernel
private theorem T_eq_50 : divProd 50 = T50 := by decide +kernel
private theorem fact_50_checked : F50*T50 = factorial 50 := by
  change F50*T50 = factFrom 1 0 (0+50)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_50 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 50) : factorial 50/Q+1 ≠ y^2 := by
  rw [T_eq_50] at hd
  exact exclude exps50 certs50 fact_50_checked (by decide +kernel) (by decide +kernel)
    sBound50 matches50 check50 hQ hd
private noncomputable def F51 : Nat := 0x1731ccbba5470d14219b47d39fb7bc55211537c9a800000000000
private noncomputable def T51 : Nat := 2601
private noncomputable def S51 : Nat := 51
private noncomputable def exps51 : List (Nat × Nat) := [(3, 2), (17, 2)]
private noncomputable def certs51 : List (Nat × Gap) := [(1,⟨0x1343a7da85fc74beae61dc7fb58, 2, 5, 19, 47⟩), (17,⟨0x4f6dbcbdbd5f97d9ef8f35265de, 8, 13, 29, 47⟩), (3,⟨0x215de0d1b702a4b6d96a6b08d48, 4, 33, 5, 41⟩), (51,⟨0x899310e94a8b185249821ebce70, 27, 38, 32, 45⟩)]
private theorem check51 : (certs51.all fun (r,w) => w.check (F51*r) S51) = true := by decide +kernel
private theorem sBound51 : T51 < (S51+1)^2 := by decide +kernel
private theorem matches51 : (certs51.map Prod.fst) = cores (exps51.map Prod.fst) := by decide +kernel
private theorem T_eq_51 : divProd 51 = T51 := by decide +kernel
private theorem fact_51_checked : F51*T51 = factorial 51 := by
  change F51*T51 = factFrom 1 0 (0+51)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_51 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 51) : factorial 51/Q+1 ≠ y^2 := by
  rw [T_eq_51] at hd
  exact exclude exps51 certs51 fact_51_checked (by decide +kernel) (by decide +kernel)
    sBound51 matches51 check51 hQ hd
private noncomputable def F52 : Nat := 0x164f9e66dd5f53ae58c0a1c6ec795a2d271cd5f25a80000000000
private noncomputable def T52 : Nat := 140608
private noncomputable def S52 : Nat := 374
private noncomputable def exps52 : List (Nat × Nat) := [(2, 6), (13, 3)]
private noncomputable def certs52 : List (Nat × Gap) := [(1,⟨0x12e4d0eeefb799e2661b0e698f9, 53, 328, 16, 99⟩), (13,⟨0x441f637cdc2a04f494b17a8c7b4, 18, 155, 41, 353⟩), (2,⟨0x1ab84a7e7723e9c27de33fcb4a3, 289, 307, 273, 290⟩), (26,⟨0x60570518eb966581e69e46f7fc8, 83, 251, 42, 127⟩)]
private theorem check52 : (certs52.all fun (r,w) => w.check (F52*r) S52) = true := by decide +kernel
private theorem sBound52 : T52 < (S52+1)^2 := by decide +kernel
private theorem matches52 : (certs52.map Prod.fst) = cores (exps52.map Prod.fst) := by decide +kernel
private theorem T_eq_52 : divProd 52 = T52 := by decide +kernel
private theorem fact_52_checked : F52*T52 = factorial 52 := by
  change F52*T52 = factFrom 1 0 (0+52)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_52 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 52) : factorial 52/Q+1 ≠ y^2 := by
  rw [T_eq_52] at hd
  exact exclude exps52 certs52 fact_52_checked (by decide +kernel) (by decide +kernel)
    sBound52 matches52 check52 hQ hd
private noncomputable def F53 : Nat := 0x2fde529a3274c649cfeb4b180adb5cb9602a9e0638ab2000000000000
private noncomputable def T53 : Nat := 53
private noncomputable def S53 : Nat := 7
private noncomputable def exps53 : List (Nat × Nat) := [(53, 1)]
private noncomputable def certs53 : List (Nat × Gap) := [(1,⟨0x1bacc06ab97112035c6819c91212c, 0, 1, 1, 7⟩), (53,⟨0xc979c53884500d6631bb9af006cb1, 1, 2, 4, 7⟩)]
private theorem check53 : (certs53.all fun (r,w) => w.check (F53*r) S53) = true := by decide +kernel
private theorem sBound53 : T53 < (S53+1)^2 := by decide +kernel
private theorem matches53 : (certs53.map Prod.fst) = cores (exps53.map Prod.fst) := by decide +kernel
private theorem T_eq_53 : divProd 53 = T53 := by decide +kernel
private theorem fact_53_checked : F53*T53 = factorial 53 := by
  change F53*T53 = factFrom 1 0 (0+53)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_53 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 53) : factorial 53/Q+1 ≠ y^2 := by
  rw [T_eq_53] at hd
  exact exclude exps53 certs53 fact_53_checked (by decide +kernel) (by decide +kernel)
    sBound53 matches53 check53 hQ hd
private noncomputable def F54 : Nat := 0x41fe71201fb003778a6abe1f8f320a2e3f5c815ddbc00000000000
private noncomputable def T54 : Nat := 8503056
private noncomputable def S54 : Nat := 2916
private noncomputable def exps54 : List (Nat × Nat) := [(2, 4), (3, 12)]
private noncomputable def certs54 : List (Nat × Gap) := [(1,⟨0x81fa86e691241148574126953b7, 304, 1985, 321, 2096⟩), (3,⟨0xe1212bd95632ae00d91bd025e3b, 953, 2739, 135, 388⟩), (2,⟨0xb7d1498ca4182ff9bfade2afa9b, 1164, 1169, 2561, 2572⟩), (6,⟨0x13e619ccb169e1b7eba0c04a4633, 630, 949, 1339, 2017⟩)]
private theorem check54 : (certs54.all fun (r,w) => w.check (F54*r) S54) = true := by decide +kernel
private theorem sBound54 : T54 < (S54+1)^2 := by decide +kernel
private theorem matches54 : (certs54.map Prod.fst) = cores (exps54.map Prod.fst) := by decide +kernel
private theorem T_eq_54 : divProd 54 = T54 := by decide +kernel
private theorem fact_54_checked : F54*T54 = factorial 54 := by
  change F54*T54 = factFrom 1 0 (0+54)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_54 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 54) : factorial 54/Q+1 ≠ y^2 := by
  rw [T_eq_54] at hd
  exact exclude exps54 certs54 fact_54_checked (by decide +kernel) (by decide +kernel)
    sBound54 matches54 check54 hQ hd
private noncomputable def F55 : Nat := 0x9bae663eccd30e326276d68d9c53e60020e7b1a5b027e4000000000000
private noncomputable def T55 : Nat := 3025
private noncomputable def S55 : Nat := 55
private noncomputable def exps55 : List (Nat × Nat) := [(5, 2), (11, 2)]
private noncomputable def certs55 : List (Nat × Gap) := [(1,⟨0xc7a2bb0c903e7b59808be1f757e49, 5, 28, 7, 39⟩), (11,⟨0x2961dd9909650a68dfbaa7166adb19, 13, 53, 1, 4⟩), (5,⟨0x1be661fb5963d702b02d253a64a304, 23, 24, 47, 49⟩), (55,⟨0x5c889a89a4d3ed4dc01e21b7bd923a, 25, 43, 32, 55⟩)]
private theorem check55 : (certs55.all fun (r,w) => w.check (F55*r) S55) = true := by decide +kernel
private theorem sBound55 : T55 < (S55+1)^2 := by decide +kernel
private theorem matches55 : (certs55.map Prod.fst) = cores (exps55.map Prod.fst) := by decide +kernel
private theorem T_eq_55 : divProd 55 = T55 := by decide +kernel
private theorem fact_55_checked : F55*T55 = factorial 55 := by
  change F55*T55 = factFrom 1 0 (0+55)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_55 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 55) : factorial 55/Q+1 ≠ y^2 := by
  rw [T_eq_55] at hd
  exact exclude exps55 certs55 fact_55_checked (by decide +kernel) (by decide +kernel)
    sBound55 matches55 check55 hQ hd
private noncomputable def F56 : Nat := 0x2ae7ecbd1c0aae26d7a3692c04f3344358edc18afb4d0be0000000000
private noncomputable def T56 : Nat := 9834496
private noncomputable def S56 : Nat := 3136
private noncomputable def exps56 : List (Nat × Nat) := [(2, 12), (7, 4)]
private noncomputable def certs56 : List (Nat × Gap) := [(1,⟨0x1a33785bc7dcdb9e5fa93f6e23ef6, 1076, 1087, 2739, 2767⟩), (7,⟨0x45524c461772f0218ba14b76bed3b, 561, 1787, 944, 3007⟩), (2,⟨0x250dcb95e5a2656e528e10e5f79f1, 389, 2877, 48, 355⟩), (14,⟨0x62090e23e24341251844b1405204d, 76, 961, 197, 2491⟩)]
private theorem check56 : (certs56.all fun (r,w) => w.check (F56*r) S56) = true := by decide +kernel
private theorem sBound56 : T56 < (S56+1)^2 := by decide +kernel
private theorem matches56 : (certs56.map Prod.fst) = cores (exps56.map Prod.fst) := by decide +kernel
private theorem T_eq_56 : divProd 56 = T56 := by decide +kernel
private theorem fact_56_checked : F56*T56 = factorial 56 := by
  change F56*T56 = factFrom 1 0 (0+56)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_56 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 56) : factorial 56/Q+1 ≠ y^2 := by
  rw [T_eq_56] at hd
  exact exclude exps56 certs56 fact_56_checked (by decide +kernel) (by decide +kernel)
    sBound56 matches56 check56 hQ hd
private noncomputable def F57 : Nat := 0x70f51be3447dcd4ac020740aa01e97e85242c6cc7d7419ee0000000000000
private noncomputable def T57 : Nat := 3249
private noncomputable def S57 : Nat := 57
private noncomputable def exps57 : List (Nat × Nat) := [(3, 2), (19, 2)]
private noncomputable def certs57 : List (Nat × Gap) := [(1,⟨0x2a833853d599d0c79fb2723310977eb, 5, 28, 7, 39⟩), (19,⟨0xb94edb35aad8287b362b028011d0fcd, 2, 33, 3, 49⟩), (3,⟨0x49a24a4018deac440efafb80314ebc9, 12, 35, 11, 32⟩), (57,⟨0x140f682645051825413d9490538351a0, 13, 49, 4, 15⟩)]
private theorem check57 : (certs57.all fun (r,w) => w.check (F57*r) S57) = true := by decide +kernel
private theorem sBound57 : T57 < (S57+1)^2 := by decide +kernel
private theorem matches57 : (certs57.map Prod.fst) = cores (exps57.map Prod.fst) := by decide +kernel
private theorem T_eq_57 : divProd 57 = T57 := by decide +kernel
private theorem fact_57_checked : F57*T57 = factorial 57 := by
  change F57*T57 = factFrom 1 0 (0+57)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_57 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 57) : factorial 57/Q+1 ≠ y^2 := by
  rw [T_eq_57] at hd
  exact exclude exps57 certs57 fact_57_checked (by decide +kernel) (by decide +kernel)
    sBound57 matches57 check57 hQ hd
private noncomputable def F58 : Nat := 0x18b790abd9cc25f921efedce418ddde529dcb71f0e6abb89330000000000000
private noncomputable def T58 : Nat := 3364
private noncomputable def S58 : Nat := 58
private noncomputable def exps58 : List (Nat × Nat) := [(2, 2), (29, 2)]
private noncomputable def certs58 : List (Nat × Gap) := [(1,⟨0x13e2f18fc8cb6e4fc243ff6c6d330f22, 5, 56, 1, 11⟩), (29,⟨0x6b1791ffe77d0c56f5c9cfd536f30f44, 5, 18, 12, 43⟩), (2,⟨0x1c1fae75c8432df6f650536eee2ccb4e, 49, 55, 41, 46⟩), (58,⟨0x977378aaa8f3f7c728ebb6d5eb1bb35d, 12, 53, 5, 22⟩)]
private theorem check58 : (certs58.all fun (r,w) => w.check (F58*r) S58) = true := by decide +kernel
private theorem sBound58 : T58 < (S58+1)^2 := by decide +kernel
private theorem matches58 : (certs58.map Prod.fst) = cores (exps58.map Prod.fst) := by decide +kernel
private theorem T_eq_58 : divProd 58 = T58 := by decide +kernel
private theorem fact_58_checked : F58*T58 = factorial 58 := by
  change F58*T58 = factFrom 1 0 (0+58)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_58 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 58) : factorial 58/Q+1 ≠ y^2 := by
  rw [T_eq_58] at hd
  exact exclude exps58 certs58 fact_58_checked (by decide +kernel) (by decide +kernel)
    sBound58 matches58 check58 hQ hd
theorem band_49_59 {n Q y : Nat} (lo : 49 ≤ n) (hi : n < 59) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn49 : n=49
  · subst n; exact exclude_49 hQ hd
  by_cases hn50 : n=50
  · subst n; exact exclude_50 hQ hd
  by_cases hn51 : n=51
  · subst n; exact exclude_51 hQ hd
  by_cases hn52 : n=52
  · subst n; exact exclude_52 hQ hd
  by_cases hn53 : n=53
  · subst n; exact exclude_53 hQ hd
  by_cases hn54 : n=54
  · subst n; exact exclude_54 hQ hd
  by_cases hn55 : n=55
  · subst n; exact exclude_55 hQ hd
  by_cases hn56 : n=56
  · subst n; exact exclude_56 hQ hd
  by_cases hn57 : n=57
  · subst n; exact exclude_57 hQ hd
  by_cases hn58 : n=58
  · subst n; exact exclude_58 hQ hd
  omega

private noncomputable def F59 : Nat := 0x144cc291239fea2fdc1f4d0ea556c37d75a18565419728856e22c0000000000000
private noncomputable def T59 : Nat := 59
private noncomputable def S59 : Nat := 7
private noncomputable def exps59 : List (Nat × Nat) := [(59, 1)]
private noncomputable def certs59 : List (Nat × Gap) := [(1,⟨0x4816aba937e16fe120367de90bd916db9, 1, 5, 1, 4⟩), (59,⟨0x229b903a48f097ba58c7e559dfa8e1eee1, 5, 6, 6, 7⟩)]
private theorem check59 : (certs59.all fun (r,w) => w.check (F59*r) S59) = true := by decide +kernel
private theorem sBound59 : T59 < (S59+1)^2 := by decide +kernel
private theorem matches59 : (certs59.map Prod.fst) = cores (exps59.map Prod.fst) := by decide +kernel
private theorem T_eq_59 : divProd 59 = T59 := by decide +kernel
private theorem fact_59_checked : F59*T59 = factorial 59 := by
  change F59*T59 = factFrom 1 0 (0+59)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_59 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 59) : factorial 59/Q+1 ≠ y^2 := by
  rw [T_eq_59] at hd
  exact exclude exps59 certs59 fact_59_checked (by decide +kernel) (by decide +kernel)
    sBound59 matches59 check59 hQ hd
private noncomputable def F60 : Nat := 0x19d748055099897bd07e63e9d5ac00fbe05a206ef48a1be2700000000000
private noncomputable def T60 : Nat := 46656000000
private noncomputable def S60 : Nat := 216000
private noncomputable def exps60 : List (Nat × Nat) := [(2, 12), (3, 6), (5, 6)]
private noncomputable def certs60 : List (Nat × Gap) := [(1,⟨0x515599e979b6ff46bfd5ba1a71f523, 22085, 91388, 42047, 173991⟩), (5,⟨0xb5de840698609a902e85494fd51c11, 66742, 191985, 11233, 32312⟩), (3,⟨0x8ce0123a8cd5d170380733e22d0ee8, 145513, 180956, 90474, 112511⟩), (15,⟨0x13b01b6faa10441ca448c230da427e4, 17307, 204329, 9662, 114071⟩), (2,⟨0x730630da7e7af888061bbe2a8c1288, 6655, 34411, 39186, 202619⟩), (10,⟨0x10133af33bc01571085d5d46a929860, 14171, 15804, 188345, 210049⟩), (6,⟨0xc73a4c71f3ddd23f7edb22631ef2d3, 52483, 181208, 21712, 74965⟩), (30,⟨0x1bd7c9b514a80670044b6b213207c9e, 39724, 123947, 52835, 164856⟩)]
private theorem check60 : (certs60.all fun (r,w) => w.check (F60*r) S60) = true := by decide +kernel
private theorem sBound60 : T60 < (S60+1)^2 := by decide +kernel
private theorem matches60 : (certs60.map Prod.fst) = cores (exps60.map Prod.fst) := by decide +kernel
private theorem T_eq_60 : divProd 60 = T60 := by decide +kernel
private theorem fact_60_checked : F60*T60 = factorial 60 := by
  change F60*T60 = factFrom 1 0 (0+60)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_60 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 60) : factorial 60/Q+1 ≠ y^2 := by
  rw [T_eq_60] at hd
  exact exclude exps60 certs60 fact_60_checked (by decide +kernel) (by decide +kernel)
    sBound60 matches60 check60 hQ hd
private noncomputable def F61 : Nat := 0x118b5727f009f525dcfe0d58e8653c742de9d889c2efe3c5516f88700000000000000
private noncomputable def T61 : Nat := 61
private noncomputable def S61 : Nat := 7
private noncomputable def exps61 : List (Nat × Nat) := [(61, 1)]
private noncomputable def certs61 : List (Nat × Gap) := [(1,⟨0x10c11e20742e8e3dd6ec4ac20a917b2e726, 6, 7, 1, 1⟩), (61,⟨0x82db147a4f036283cec8137a8fb40e091ce, 3, 4, 4, 5⟩)]
private theorem check61 : (certs61.all fun (r,w) => w.check (F61*r) S61) = true := by decide +kernel
private theorem sBound61 : T61 < (S61+1)^2 := by decide +kernel
private theorem matches61 : (certs61.map Prod.fst) = cores (exps61.map Prod.fst) := by decide +kernel
private theorem T_eq_61 : divProd 61 = T61 := by decide +kernel
private theorem fact_61_checked : F61*T61 = factorial 61 := by
  change F61*T61 = factFrom 1 0 (0+61)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_61 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 61) : factorial 61/Q+1 ≠ y^2 := by
  rw [T_eq_61] at hd
  exact exclude exps61 certs61 fact_61_checked (by decide +kernel) (by decide +kernel)
    sBound61 matches61 check61 hQ hd
private noncomputable def F62 : Nat := 0x1142e644325c60ad82b7e3d7794ad440c1d16dd1dcb236ce85ccb3a80000000000000
private noncomputable def T62 : Nat := 3844
private noncomputable def S62 : Nat := 62
private noncomputable def exps62 : List (Nat × Nat) := [(2, 2), (31, 2)]
private noncomputable def certs62 : List (Nat × Gap) := [(1,⟨0x109e632d8451a6925c9903c14e362bd5123, 39, 46, 28, 33⟩), (31,⟨0x5c876d375194925aa311e99a42cfd693d0b, 33, 46, 28, 39⟩), (2,⟨0x17809cc4e65c821d610e15ac085fc8f1d43, 24, 47, 23, 45⟩), (62,⟨0x82db147a4f036283cec8137a8fb40e091ce, 19, 24, 42, 53⟩)]
private theorem check62 : (certs62.all fun (r,w) => w.check (F62*r) S62) = true := by decide +kernel
private theorem sBound62 : T62 < (S62+1)^2 := by decide +kernel
private theorem matches62 : (certs62.map Prod.fst) = cores (exps62.map Prod.fst) := by decide +kernel
private theorem T_eq_62 : divProd 62 = T62 := by decide +kernel
private theorem fact_62_checked : F62*T62 = factorial 62 := by
  change F62*T62 = factFrom 1 0 (0+62)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_62 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 62) : factorial 62/Q+1 ≠ y^2 := by
  rw [T_eq_62] at hd
  exact exclude exps62 certs62 fact_62_checked (by decide +kernel) (by decide +kernel)
    sBound62 matches62 check62 hQ hd
private noncomputable def F63 : Nat := 0x10b7baf57cd1f43d7e055e2e88f386aed183d1a01a2e0d7a4bcaf6a00000000000000
private noncomputable def T63 : Nat := 250047
private noncomputable def S63 : Nat := 500
private noncomputable def exps63 : List (Nat × Nat) := [(3, 6), (7, 3)]
private noncomputable def certs63 : List (Nat × Gap) := [(1,⟨0x105adb8220b1e0e14eeffb9189ec2b22f58, 41, 392, 25, 239⟩), (7,⟨0x2b4562338c5b58a0a4b6398a056497f3f54, 104, 283, 147, 400⟩), (3,⟨0x1c53d98ec8d1401a9b939005cfcf6b4dd2a, 77, 474, 45, 277⟩), (21,⟨0x4af2975970dca0f2fac99cd446dd961ca27, 448, 463, 239, 247⟩)]
private theorem check63 : (certs63.all fun (r,w) => w.check (F63*r) S63) = true := by decide +kernel
private theorem sBound63 : T63 < (S63+1)^2 := by decide +kernel
private theorem matches63 : (certs63.map Prod.fst) = cores (exps63.map Prod.fst) := by decide +kernel
private theorem T_eq_63 : divProd 63 = T63 := by decide +kernel
private theorem fact_63_checked : F63*T63 = factorial 63 := by
  change F63*T63 = factFrom 1 0 (0+63)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_63 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 63) : factorial 63/Q+1 ≠ y^2 := by
  rw [T_eq_63] at hd
  exact exclude exps63 certs63 fact_63_checked (by decide +kernel) (by decide +kernel)
    sBound63 matches63 check63 hQ hd
private noncomputable def F64 : Nat := 0x7f91e3b8d211279f54aafa255db13e57f669c1179486377c9e68b16002c0000000000
private noncomputable def T64 : Nat := 2097152
private noncomputable def S64 : Nat := 1448
private noncomputable def exps64 : List (Nat × Nat) := [(2, 21)]
private noncomputable def certs64 : List (Nat × Gap) := [(1,⟨0x2d2dc193b2b6a3cd873ab31da7623c31aa5, 299, 384, 1094, 1405⟩), (2,⟨0x3fe473001d3ee0dd333510f5cbf6885e382, 703, 1225, 435, 758⟩)]
private theorem check64 : (certs64.all fun (r,w) => w.check (F64*r) S64) = true := by decide +kernel
private theorem sBound64 : T64 < (S64+1)^2 := by decide +kernel
private theorem matches64 : (certs64.map Prod.fst) = cores (exps64.map Prod.fst) := by decide +kernel
private theorem T_eq_64 : divProd 64 = T64 := by decide +kernel
private theorem fact_64_checked : F64*T64 = factorial 64 := by
  change F64*T64 = factFrom 1 0 (0+64)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_64 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 64) : factorial 64/Q+1 ≠ y^2 := by
  rw [T_eq_64] at hd
  exact exclude exps64 certs64 fact_64_checked (by decide +kernel) (by decide +kernel)
    sBound64 matches64 check64 hQ hd
private noncomputable def F65 : Nat := 0x3ecdbaf0a66ed86df28b4fd3615351e4698ea5f3fa59b4eaa4a1d16a58000000000000000
private noncomputable def T65 : Nat := 4225
private noncomputable def S65 : Nat := 65
private noncomputable def exps65 : List (Nat × Nat) := [(5, 2), (13, 2)]
private noncomputable def certs65 : List (Nat × Gap) := [(1,⟨0x1fb31244183f78bec3adf18ec030636da154d, 17, 18, 52, 55⟩), (13,⟨0x724b4e4cf975c77f8d2f1c4f323db0ebb66c1, 13, 61, 3, 14⟩), (5,⟨0x46e1d9e7370b20c833e650e28e12945740dbb, 10, 51, 11, 56⟩), (65,⟨0xff91cc0074fb8374ccd443d72fda2178e0a4b, 13, 20, 41, 63⟩)]
private theorem check65 : (certs65.all fun (r,w) => w.check (F65*r) S65) = true := by decide +kernel
private theorem sBound65 : T65 < (S65+1)^2 := by decide +kernel
private theorem matches65 : (certs65.map Prod.fst) = cores (exps65.map Prod.fst) := by decide +kernel
private theorem T_eq_65 : divProd 65 = T65 := by decide +kernel
private theorem fact_65_checked : F65*T65 = factorial 65 := by
  change F65*T65 = factFrom 1 0 (0+65)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_65 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 65) : factorial 65/Q+1 ≠ y^2 := by
  rw [T_eq_65] at hd
  exact exclude exps65 certs65 fact_65_checked (by decide +kernel) (by decide +kernel)
    sBound65 matches65 check65 hQ hd
private noncomputable def F66 : Nat := 0xec46a927862b20bb475e5dcd8b78fd35bfcff59965e4090d0cb07eab000000000000000
private noncomputable def T66 : Nat := 18974736
private noncomputable def S66 : Nat := 4356
private noncomputable def exps66 : List (Nat × Nat) := [(2, 4), (3, 4), (11, 4)]
private noncomputable def certs66 : List (Nat × Gap) := [(1,⟨0x3d7c2edc698334fb306eb1e72780277abf42, 1291, 2197, 1965, 3344⟩), (11,⟨0xcbec4803fb5c09aed55196014af5b2e0bd2a, 306, 1117, 1081, 3946⟩), (3,⟨0x6a7ecbf8be875d03d48fa43f26730afdf4dc, 213, 400, 2302, 4323⟩), (33,⟨0x1613477b4d20dc87cb6e68e66f661bc3b5e39, 440, 1701, 701, 2710⟩), (2,⟨0x56f3faf7dc8e57f89e636d69da438230302f, 3432, 3763, 3235, 3547⟩), (22,⟨0x1206400ad40803360808a76704f06bf08a2e0, 2260, 2873, 3237, 4115⟩), (6,⟨0x969b6abc12d48ce809d52719fe65f4ef04c6, 1831, 2621, 2524, 3613⟩), (66,⟨0x1f381da027654c3fc0b6f1c6c508de0affdb5, 1868, 3801, 661, 1345⟩)]
private theorem check66 : (certs66.all fun (r,w) => w.check (F66*r) S66) = true := by decide +kernel
private theorem sBound66 : T66 < (S66+1)^2 := by decide +kernel
private theorem matches66 : (certs66.map Prod.fst) = cores (exps66.map Prod.fst) := by decide +kernel
private theorem T_eq_66 : divProd 66 = T66 := by decide +kernel
private theorem fact_66_checked : F66*T66 = factorial 66 := by
  change F66*T66 = factFrom 1 0 (0+66)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_66 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 66) : factorial 66/Q+1 ≠ y^2 := by
  rw [T_eq_66] at hd
  exact exclude exps66 certs66 fact_66_checked (by decide +kernel) (by decide +kernel)
    sBound66 matches66 check66 hQ hd
private noncomputable def F67 : Nat := 0x10b395943e6086f3f811b267cc58286d7c1eb06b9a4de25bacad2cd8d5dc2b0000000000000000
private noncomputable def T67 : Nat := 67
private noncomputable def S67 : Nat := 8
private noncomputable def exps67 : List (Nat × Nat) := [(67, 1)]
private noncomputable def certs67 : List (Nat × Gap) := [(1,⟨0x416350d5e735c9182241b8b213c209fc49e6907, 2, 3, 5, 7⟩), (67,⟨0x2173934666346aa220528424234613b7fa23826d, 1, 5, 1, 4⟩)]
private theorem check67 : (certs67.all fun (r,w) => w.check (F67*r) S67) = true := by decide +kernel
private theorem sBound67 : T67 < (S67+1)^2 := by decide +kernel
private theorem matches67 : (certs67.map Prod.fst) = cores (exps67.map Prod.fst) := by decide +kernel
private theorem T_eq_67 : divProd 67 = T67 := by decide +kernel
private theorem fact_67_checked : F67*T67 = factorial 67 := by
  change F67*T67 = factFrom 1 0 (0+67)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_67 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 67) : factorial 67/Q+1 ≠ y^2 := by
  rw [T_eq_67] at hd
  exact exclude exps67 certs67 fact_67_checked (by decide +kernel) (by decide +kernel)
    sBound67 matches67 check67 hQ hd
private noncomputable def F68 : Nat := 0x3df39b569b32acd607c92c5aeee59187f19b784211d925fa95c692dd73a21000000000000000
private noncomputable def T68 : Nat := 314432
private noncomputable def S68 : Nat := 560
private noncomputable def exps68 : List (Nat × Nat) := [(2, 6), (17, 3)]
private noncomputable def certs68 : List (Nat × Gap) := [(1,⟨0x7def579f9ee373534c81f178fd440dffe9ef18, 7, 36, 106, 545⟩), (17,⟨0x2073e36a922397dd3633e750584c8e81680337f, 263, 347, 191, 252⟩), (2,⟨0xb21950a9f736efe22f9b41a8b45089519190da, 243, 547, 247, 556⟩), (34,⟨0x2de520dcfd3da6a12f087130ec888d03b7bbfe4, 15, 382, 13, 331⟩)]
private theorem check68 : (certs68.all fun (r,w) => w.check (F68*r) S68) = true := by decide +kernel
private theorem sBound68 : T68 < (S68+1)^2 := by decide +kernel
private theorem matches68 : (certs68.map Prod.fst) = cores (exps68.map Prod.fst) := by decide +kernel
private theorem T_eq_68 : divProd 68 = T68 := by decide +kernel
private theorem fact_68_checked : F68*T68 = factorial 68 := by
  change F68*T68 = factFrom 1 0 (0+68)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_68 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 68) : factorial 68/Q+1 ≠ y^2 := by
  rw [T_eq_68] at hd
  exact exclude exps68 certs68 fact_68_checked (by decide +kernel) (by decide +kernel)
    sBound68 matches68 check68 hQ hd
theorem band_59_69 {n Q y : Nat} (lo : 59 ≤ n) (hi : n < 69) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn59 : n=59
  · subst n; exact exclude_59 hQ hd
  by_cases hn60 : n=60
  · subst n; exact exclude_60 hQ hd
  by_cases hn61 : n=61
  · subst n; exact exclude_61 hQ hd
  by_cases hn62 : n=62
  · subst n; exact exclude_62 hQ hd
  by_cases hn63 : n=63
  · subst n; exact exclude_63 hQ hd
  by_cases hn64 : n=64
  · subst n; exact exclude_64 hQ hd
  by_cases hn65 : n=65
  · subst n; exact exclude_65 hQ hd
  by_cases hn66 : n=66
  · subst n; exact exclude_66 hQ hd
  by_cases hn67 : n=67
  · subst n; exact exclude_67 hQ hd
  by_cases hn68 : n=68
  · subst n; exact exclude_68 hQ hd
  omega

private noncomputable def F69 : Nat := 0x44ec87e4b3815d285249082139aae23320aee1542c16bf2e43f72edf4d756740000000000000000
private noncomputable def T69 : Nat := 4761
private noncomputable def S69 : Nat := 69
private noncomputable def exps69 : List (Nat × Nat) := [(3, 2), (23, 2)]
private noncomputable def certs69 : List (Nat × Gap) := [(1,⟨0x21354b3e433158bb27412e313ca2ea22107c14b4, 11, 54, 10, 49⟩), (23,⟨0x9f42c5fb3b140687f28089adaad68a6d3965788a, 6, 41, 5, 34⟩), (3,⟨0x3984ac498f619af5ed2d15dcba4c390673f67960, 23, 24, 47, 49⟩), (69,⟨0x113d90d09da2e8ad84cb92e2aee8abb4bf41b5bdf, 3, 38, 5, 63⟩)]
private theorem check69 : (certs69.all fun (r,w) => w.check (F69*r) S69) = true := by decide +kernel
private theorem sBound69 : T69 < (S69+1)^2 := by decide +kernel
private theorem matches69 : (certs69.map Prod.fst) = cores (exps69.map Prod.fst) := by decide +kernel
private theorem T_eq_69 : divProd 69 = T69 := by decide +kernel
private theorem fact_69_checked : F69*T69 = factorial 69 := by
  change F69*T69 = factFrom 1 0 (0+69)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_69 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 69) : factorial 69/Q+1 ≠ y^2 := by
  rw [T_eq_69] at hd
  exact exclude exps69 certs69 fact_69_checked (by decide +kernel) (by decide +kernel)
    sBound69 matches69 check69 hQ hd
private noncomputable def F70 : Nat := 0xf4ea10c989e8c584895d8d257034d62b3cac4acbabe59dafc633c5b1a1df78000000000000000
private noncomputable def T70 : Nat := 24010000
private noncomputable def S70 : Nat := 4900
private noncomputable def exps70 : List (Nat × Nat) := [(2, 4), (5, 4), (7, 4)]
private noncomputable def certs70 : List (Nat × Gap) := [(1,⟨0x3e995514360f7c91c5bf53b3a06adc6486c5ab5, 368, 979, 1787, 4754⟩), (7,⟨0xa59f0b46b89f4ce69ed664d76c5b3dfa6a75891, 3222, 4331, 491, 660⟩), (5,⟨0x8bf9bb8361c4770c86a8378fb24a315605b8285, 1271, 2310, 2668, 4849⟩), (35,⟨0x1725725093a2298b4ed3a59ec0c8c58ed5984fb4, 4463, 4529, 2502, 2539⟩), (2,⟨0x58873e09bfe2e5ea5b6a86551e8ede141615cf4, 1152, 4007, 1175, 4087⟩), (14,⟨0xea394d998b5cee3b21b2951b89d43066f36f60f, 2681, 4161, 1230, 1909⟩), (10,⟨0xc5f48cea95160241ff09fb7f18dfb1006b05722, 1830, 2663, 2957, 4303⟩), (70,⟨0x20bbd8cc00677fb12a59d96b0c3a2fee60b4d294, 1783, 4789, 277, 744⟩)]
private theorem check70 : (certs70.all fun (r,w) => w.check (F70*r) S70) = true := by decide +kernel
private theorem sBound70 : T70 < (S70+1)^2 := by decide +kernel
private theorem matches70 : (certs70.map Prod.fst) = cores (exps70.map Prod.fst) := by decide +kernel
private theorem T_eq_70 : divProd 70 = T70 := by decide +kernel
private theorem fact_70_checked : F70*T70 = factorial 70 := by
  change F70*T70 = factFrom 1 0 (0+70)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_70 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 70) : factorial 70/Q+1 ≠ y^2 := by
  rw [T_eq_70] at hd
  exact exclude exps70 certs70 fact_70_checked (by decide +kernel) (by decide +kernel)
    sBound70 matches70 check70 hQ hd
private noncomputable def F71 : Nat := 0x15e7fac56dd6e7c91c9e1ef5da5d7a466ebd61151206c7499f01401d6035065dc8f80000000000000000
private noncomputable def T71 : Nat := 71
private noncomputable def S71 : Nat := 8
private noncomputable def exps71 : List (Nat × Nat) := [(71, 1)]
private noncomputable def certs71 : List (Nat × Gap) := [(1,⟨0x4ae2ee076dac06c562d021e1a2a7d6274239f837a5, 7, 8, 1, 1⟩), (71,⟨0x277012033f85237e301505c852ef9352f154a69b812, 0, 1, 1, 8⟩)]
private theorem check71 : (certs71.all fun (r,w) => w.check (F71*r) S71) = true := by decide +kernel
private theorem sBound71 : T71 < (S71+1)^2 := by decide +kernel
private theorem matches71 : (certs71.map Prod.fst) = cores (exps71.map Prod.fst) := by decide +kernel
private theorem T_eq_71 : divProd 71 = T71 := by decide +kernel
private theorem fact_71_checked : F71*T71 = factorial 71 := by
  change F71*T71 = factFrom 1 0 (0+71)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_71 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 71) : factorial 71/Q+1 ≠ y^2 := by
  rw [T_eq_71] at hd
  exact exclude exps71 certs71 fact_71_checked (by decide +kernel) (by decide +kernel)
    sBound71 matches71 check71 hQ hd
private noncomputable def F72 : Nat := 0xd7c6897e3ca61e8894f1870ae748458b5468a54ffdf8c349facd638a0425af710000000000000
private noncomputable def T72 : Nat := 139314069504
private noncomputable def S72 : Nat := 373248
private noncomputable def exps72 : List (Nat × Nat) := [(2, 18), (3, 12)]
private noncomputable def certs72 : List (Nat × Gap) := [(1,⟨0x3ac1d7de3686fb6173a74eb77b09ad818df6e3c, 120218, 349683, 57123, 166156⟩), (3,⟨0x65c53c99c8ac2b77cae0e82506d0c2140f70ff4, 286190, 359857, 70923, 89179⟩), (2,⟨0x531860f2d3cb9e0280b3246a084af5181c1670f, 48376, 229861, 35637, 169331⟩), (6,⟨0x8fecd7391ede54f924bbaaf130b4bb8892e59c8, 16072, 37423, 149367, 347795⟩)]
private theorem check72 : (certs72.all fun (r,w) => w.check (F72*r) S72) = true := by decide +kernel
private theorem sBound72 : T72 < (S72+1)^2 := by decide +kernel
private theorem matches72 : (certs72.map Prod.fst) = cores (exps72.map Prod.fst) := by decide +kernel
private theorem T_eq_72 : divProd 72 = T72 := by decide +kernel
private theorem fact_72_checked : F72*T72 = factorial 72 := by
  change F72*T72 = factFrom 1 0 (0+72)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_72 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 72) : factorial 72/Q+1 ≠ y^2 := by
  rw [T_eq_72] at hd
  exact exclude exps72 certs72 fact_72_checked (by decide +kernel) (by decide +kernel)
    sBound72 matches72 check72 hQ hd
private noncomputable def F73 : Nat := 0x1b5705796695b6477f3757a3d607aa1ae7355aa9cbff75b861f20f84a9922d720c518400000000000000000
private noncomputable def T73 : Nat := 73
private noncomputable def S73 : Nat := 8
private noncomputable def exps73 : List (Nat × Nat) := [(73, 1)]
private noncomputable def certs73 : List (Nat × Gap) := [(1,⟨0x14ea3ff6f928cc3b104aede50fabd1e2bda881d3ad3f, 3, 7, 1, 2⟩), (73,⟨0xb2b2bb1ab99ed56e1d38965af95985898569266564a6, 2, 7, 1, 3⟩)]
private theorem check73 : (certs73.all fun (r,w) => w.check (F73*r) S73) = true := by decide +kernel
private theorem sBound73 : T73 < (S73+1)^2 := by decide +kernel
private theorem matches73 : (certs73.map Prod.fst) = cores (exps73.map Prod.fst) := by decide +kernel
private theorem T_eq_73 : divProd 73 = T73 := by decide +kernel
private theorem fact_73_checked : F73*T73 = factorial 73 := by
  change F73*T73 = factFrom 1 0 (0+73)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_73 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 73) : factorial 73/Q+1 ≠ y^2 := by
  rw [T_eq_73] at hd
  exact exclude exps73 certs73 fact_73_checked (by decide +kernel) (by decide +kernel)
    sBound73 matches73 check73 hQ hd
private noncomputable def F74 : Nat := 0x1af870a4bbaf5d545e5ca605f245d4c7833817b557143951910decb6c2f486c6fe506a00000000000000000
private noncomputable def T74 : Nat := 5476
private noncomputable def S74 : Nat := 74
private noncomputable def exps74 : List (Nat × Nat) := [(2, 2), (37, 2)]
private noncomputable def certs74 : List (Nat × Gap) := [(1,⟨0x14c5f30ecdec4f0bb54a26e22b6ac29e664173a2f823, 3, 19, 10, 63⟩), (37,⟨0x7e5bd2d8c148ed0c630ca5ecb773c926519554381e4b, 43, 70, 8, 13⟩), (2,⟨0x1d60b75ac280b4722bbf508d87e2bd6a45eb52ecdecb, 1, 4, 18, 71⟩), (74,⟨0xb2b2bb1ab99ed56e1d38965af95985898569266564a6, 23, 74, 14, 45⟩)]
private theorem check74 : (certs74.all fun (r,w) => w.check (F74*r) S74) = true := by decide +kernel
private theorem sBound74 : T74 < (S74+1)^2 := by decide +kernel
private theorem matches74 : (certs74.map Prod.fst) = cores (exps74.map Prod.fst) := by decide +kernel
private theorem T_eq_74 : divProd 74 = T74 := by decide +kernel
private theorem fact_74_checked : F74*T74 = factorial 74 := by
  change F74*T74 = factFrom 1 0 (0+74)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_74 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 74) : factorial 74/Q+1 ≠ y^2 := by
  rw [T_eq_74] at hd
  exact exclude exps74 certs74 fact_74_checked (by decide +kernel) (by decide +kernel)
    sBound74 matches74 check74 hQ hd
private noncomputable def F75 : Nat := 0x1a418c8fcdb251d89e7d9a1dba4b2c13a5a76dc76dc20a8ff0d5fc9b8767bef69b30a800000000000000000
private noncomputable def T75 : Nat := 421875
private noncomputable def S75 : Nat := 649
private noncomputable def exps75 : List (Nat × Nat) := [(3, 3), (5, 6)]
private noncomputable def certs75 : List (Nat × Gap) := [(1,⟨0x147f0b1fac751acab2df5990a5b7d7eacb4ad1ab094f, 23, 364, 40, 633⟩), (5,⟨0x2dd4beef5975c156d164ed735e95aefc6143f4a865cc, 99, 241, 175, 426⟩), (3,⟨0x23802556535f128574968291d5002c9cfbd80aa60ccf, 404, 625, 117, 181⟩), (15,⟨0x4f61b63f832f9f5bfc265a31f74b2fbff93a96efffa2, 128, 467, 91, 332⟩)]
private theorem check75 : (certs75.all fun (r,w) => w.check (F75*r) S75) = true := by decide +kernel
private theorem sBound75 : T75 < (S75+1)^2 := by decide +kernel
private theorem matches75 : (certs75.map Prod.fst) = cores (exps75.map Prod.fst) := by decide +kernel
private theorem T_eq_75 : divProd 75 = T75 := by decide +kernel
private theorem fact_75_checked : F75*T75 = factorial 75 := by
  change F75*T75 = factFrom 1 0 (0+75)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_75 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 75) : factorial 75/Q+1 ≠ y^2 := by
  rw [T_eq_75] at hd
  exact exclude exps75 certs75 fact_75_checked (by decide +kernel) (by decide +kernel)
    sBound75 matches75 check75 hQ hd
private noncomputable def F76 : Nat := 0x77db93e1ee2dbb17a2981f0559e3407ad9fd7470eddfc813ea113d31ea90a81b893a64b80000000000000000
private noncomputable def T76 : Nat := 438976
private noncomputable def S76 : Nat := 662
private noncomputable def exps76 : List (Nat × Nat) := [(2, 6), (19, 3)]
private noncomputable def certs76 : List (Nat × Gap) := [(1,⟨0xaf2ad32d514443cf20f41f349e5bcea84670bb478951, 226, 547, 69, 167⟩), (19,⟨0x2fb8957959c3bd43b0d8fdfed088570f26a79a654a486, 276, 539, 191, 373⟩), (2,⟨0xf7b954c71c3ee4fdfb4cf878cbfcf8f6c1df7b17eb9a, 176, 365, 149, 309⟩), (38,⟨0x437cdbce113182e5db10d71ce9666c21c2423b18e541f, 57, 124, 268, 583⟩)]
private theorem check76 : (certs76.all fun (r,w) => w.check (F76*r) S76) = true := by decide +kernel
private theorem sBound76 : T76 < (S76+1)^2 := by decide +kernel
private theorem matches76 : (certs76.map Prod.fst) = cores (exps76.map Prod.fst) := by decide +kernel
private theorem T_eq_76 : divProd 76 = T76 := by decide +kernel
private theorem fact_76_checked : F76*T76 = factorial 76 := by
  change F76*T76 = factFrom 1 0 (0+76)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_76 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 76) : factorial 76/Q+1 ≠ y^2 := by
  rw [T_eq_76] at hd
  exact exclude exps76 certs76 fact_76_checked (by decide +kernel) (by decide +kernel)
    sBound76 matches76 check76 hQ hd
private noncomputable def F77 : Nat := 0xa6d2b55c96e23f5d35443f8a337fc7831807fd71c047357d6143f12c7d13359d993bd1e62000000000000000000
private noncomputable def T77 : Nat := 5929
private noncomputable def S77 : Nat := 77
private noncomputable def exps77 : List (Nat × Nat) := [(7, 2), (11, 2)]
private noncomputable def certs77 : List (Nat × Gap) := [(1,⟨0x33a9fc2568a171ce944e83594e07158a6a426e4ddcc65b, 7, 52, 5, 37⟩), (11,⟨0xab59a12a113b99d96faf657f45001083c7c3ff1b2a9a06, 34, 73, 7, 15⟩), (7,⟨0x88b0aac13343234fbd6d945c44ff20957d09bdd8d3188a, 10, 73, 7, 51⟩), (77,⟨0x1c5598c00d4c38603100d6cf4bd0f3b0fef383ac241afdd, 5, 6, 61, 73⟩)]
private theorem check77 : (certs77.all fun (r,w) => w.check (F77*r) S77) = true := by decide +kernel
private theorem sBound77 : T77 < (S77+1)^2 := by decide +kernel
private theorem matches77 : (certs77.map Prod.fst) = cores (exps77.map Prod.fst) := by decide +kernel
private theorem T_eq_77 : divProd 77 = T77 := by decide +kernel
private theorem fact_77_checked : F77*T77 = factorial 77 := by
  change F77*T77 = factFrom 1 0 (0+77)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_77 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 77) : factorial 77/Q+1 ≠ y^2 := by
  rw [T_eq_77] at hd
  exact exclude exps77 certs77 fact_77_checked (by decide +kernel) (by decide +kernel)
    sBound77 matches77 check77 hQ hd
private noncomputable def F78 : Nat := 0x21592a7d9f8caaffc93b4381957cc81f7acc4da30b90335ad23f3f0b47a8c56be77c83bbc00000000000000000
private noncomputable def T78 : Nat := 37015056
private noncomputable def S78 : Nat := 6084
private noncomputable def exps78 : List (Nat × Nat) := [(2, 4), (3, 4), (13, 4)]
private noncomputable def certs78 : List (Nat × Gap) := [(1,⟨0x5c6593bcd2803e4ffbfb00290d7d6872fcd36d3b6f3f4, 908, 3489, 781, 3001⟩), (13,⟨0x14d242f6188d19563a994fa74c4a160d90fad10ac39c82, 2845, 4906, 831, 1433⟩), (3,⟨0xa00932836c5a3a498e0a8806e295122066659ed9a897f, 1604, 1627, 5091, 5164⟩), (39,⟨0x241048aa930d0031c5a795ee600efcd18e9c326f620271, 4527, 5537, 2138, 2615⟩), (2,⟨0x82ab35a3fadf631ad3f52871ba1c0bdb256bdab2bce21, 1323, 5120, 1223, 4733⟩), (26,⟨0x1d7220d1b5f35e2f0a296a4b707154266b2ff81e4a57b1, 1, 63, 96, 6047⟩), (6,⟨0xe25331c9dd4a8b32394fc1f7e8c7451bc4d8ceabbf6ea, 1524, 4631, 1679, 5102⟩), (78,⟨0x33006bc9081c17bb8546f1412f7d25acbe3b03dd464087, 2836, 3099, 3483, 3806⟩)]
private theorem check78 : (certs78.all fun (r,w) => w.check (F78*r) S78) = true := by decide +kernel
private theorem sBound78 : T78 < (S78+1)^2 := by decide +kernel
private theorem matches78 : (certs78.map Prod.fst) = cores (exps78.map Prod.fst) := by decide +kernel
private theorem T_eq_78 : divProd 78 = T78 := by decide +kernel
private theorem fact_78_checked : F78*T78 = factorial 78 := by
  change F78*T78 = factFrom 1 0 (0+78)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_78 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 78) : factorial 78/Q+1 ≠ y^2 := by
  rw [T_eq_78] at hd
  exact exclude exps78 certs78 fact_78_checked (by decide +kernel) (by decide +kernel)
    sBound78 matches78 check78 hQ hd
theorem band_69_79 {n Q y : Nat} (lo : 69 ≤ n) (hi : n < 79) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn69 : n=69
  · subst n; exact exclude_69 hQ hd
  by_cases hn70 : n=70
  · subst n; exact exclude_70 hQ hd
  by_cases hn71 : n=71
  · subst n; exact exclude_71 hQ hd
  by_cases hn72 : n=72
  · subst n; exact exclude_72 hQ hd
  by_cases hn73 : n=73
  · subst n; exact exclude_73 hQ hd
  by_cases hn74 : n=74
  · subst n; exact exclude_74 hQ hd
  by_cases hn75 : n=75
  · subst n; exact exclude_75 hQ hd
  by_cases hn76 : n=76
  · subst n; exact exclude_76 hQ hd
  by_cases hn77 : n=77
  · subst n; exact exclude_77 hQ hd
  by_cases hn78 : n=78
  · subst n; exact exclude_78 hQ hd
  omega

private noncomputable def F79 : Nat := 0x49934972874025e5ebda7afd83d54ca63060e31e73872fe66d7e32ed88e4313b232956e36c503c000000000000000000
private noncomputable def T79 : Nat := 79
private noncomputable def S79 : Nat := 8
private noncomputable def exps79 : List (Nat × Nat) := [(79, 1)]
private noncomputable def certs79 : List (Nat × Gap) := [(1,⟨rootShift (F79*1) 0x3bb0b80f4ebc430b9737fd9dfd0ce 192 1, 1, 3, 3, 8⟩), (79,⟨rootShift (F79*79) 0xd6e6e2f4baec9f7d1471407e71c23 195 1, 0, 1, 1, 8⟩)]
private theorem check79 : (certs79.all fun (r,w) => w.check (F79*r) S79) = true := by decide +kernel
private theorem sBound79 : T79 < (S79+1)^2 := by decide +kernel
private theorem matches79 : (certs79.map Prod.fst) = cores (exps79.map Prod.fst) := by decide +kernel
private theorem T_eq_79 : divProd 79 = T79 := by decide +kernel
private theorem fact_79_checked : F79*T79 = factorial 79 := by
  change F79*T79 = factFrom 1 0 (0+79)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_79 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 79) : factorial 79/Q+1 ≠ y^2 := by
  rw [T_eq_79] at hd
  exact exclude exps79 certs79 fact_79_checked (by decide +kernel) (by decide +kernel)
    sBound79 matches79 check79 hQ hd
private noncomputable def F80 : Nat := 0x94cc7bf6c6fbcb3629feaae95c8a1a66a0eb44284914ade0c339634f644fbfb98b83872c324c400000000000000
private noncomputable def T80 : Nat := 3276800000
private noncomputable def S80 : Nat := 57243
private noncomputable def exps80 : List (Nat × Nat) := [(2, 20), (5, 5)]
private noncomputable def certs80 : List (Nat × Gap) := [(1,⟨0x30cb11c5f35fa998a3caf669c0fea9c9fdd29de063a46a, 3979, 28547, 7872, 56477⟩), (5,⟨0x6d1ae15e9bab028be174d99fa95ce4cba8431dac5c6a22, 8250, 19973, 19037, 46088⟩), (2,⟨0x45010a2fcc3b90ccb8a3b1d15ba32845a6b3dec49e0339, 20411, 30778, 28310, 42689⟩), (10,⟨0x9a4c3ad4289ff0e149218630812057af8fcbfabfcdc469, 3079, 27605, 5548, 49741⟩)]
private theorem check80 : (certs80.all fun (r,w) => w.check (F80*r) S80) = true := by decide +kernel
private theorem sBound80 : T80 < (S80+1)^2 := by decide +kernel
private theorem matches80 : (certs80.map Prod.fst) = cores (exps80.map Prod.fst) := by decide +kernel
private theorem T_eq_80 : divProd 80 = T80 := by decide +kernel
private theorem fact_80_checked : F80*T80 = factorial 80 := by
  change F80*T80 = factFrom 1 0 (0+80)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_80 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 80) : factorial 80/Q+1 ≠ y^2 := by
  rw [T_eq_80] at hd
  exact exclude exps80 certs80 fact_80_checked (by decide +kernel) (by decide +kernel)
    sBound80 matches80 check80 hQ hd
private noncomputable def F81 : Nat := 0x27ddad3d5a7db5b84741b4c50ff2b22290347f469448322f3f30b6cf5dd69864852e474f54acb40000000000000000000
private noncomputable def T81 : Nat := 59049
private noncomputable def S81 : Nat := 243
private noncomputable def exps81 : List (Nat × Nat) := [(3, 10)]
private noncomputable def certs81 : List (Nat × Gap) := [(1,⟨rootShift (F81*1) 0x51171f86f7e1807491879bca3308a 193 1, 26, 33, 171, 217⟩), (3,⟨rootShift (F81*3) 0x5da292182b2c200fd42e56b05c734 194 1, 59, 82, 136, 189⟩)]
private theorem check81 : (certs81.all fun (r,w) => w.check (F81*r) S81) = true := by decide +kernel
private theorem sBound81 : T81 < (S81+1)^2 := by decide +kernel
private theorem matches81 : (certs81.map Prod.fst) = cores (exps81.map Prod.fst) := by decide +kernel
private theorem T_eq_81 : divProd 81 = T81 := by decide +kernel
private theorem fact_81_checked : F81*T81 = factorial 81 := by
  change F81*T81 = factFrom 1 0 (0+81)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_81 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 81) : factorial 81/Q+1 ≠ y^2 := by
  rw [T_eq_81] at hd
  exact exclude exps81 certs81 fact_81_checked (by decide +kernel) (by decide +kernel)
    sBound81 matches81 check81 hQ hd
private noncomputable def F82 : Nat := 0x7023d75f2e3732bcf59c53a06b754edc90c8f06860344d435d8adeea1cba880f5775118a74e7375a0000000000000000000
private noncomputable def T82 : Nat := 6724
private noncomputable def S82 : Nat := 82
private noncomputable def exps82 : List (Nat × Nat) := [(2, 2), (41, 2)]
private noncomputable def certs82 : List (Nat × Gap) := [(1,⟨rootShift (F82*1) 0x182cb3fb6238a1418a2ae6cbdf7eac 198 1, 37, 67, 21, 38⟩), (41,⟨rootShift (F82*41) 0x78d06acd141ed9326c182b03d6e946 201 1, 3, 20, 11, 73⟩), (2,⟨rootShift (F82*2) 0x111812eae3b78787ba667b677fc95c 198 1, 7, 40, 10, 57⟩), (82,⟨rootShift (F82*82) 0x556db18b073fbd0e4b5b3def5aa2f1 201 1, 21, 44, 32, 67⟩)]
private theorem check82 : (certs82.all fun (r,w) => w.check (F82*r) S82) = true := by decide +kernel
private theorem sBound82 : T82 < (S82+1)^2 := by decide +kernel
private theorem matches82 : (certs82.map Prod.fst) = cores (exps82.map Prod.fst) := by decide +kernel
private theorem T_eq_82 : divProd 82 = T82 := by decide +kernel
private theorem fact_82_checked : F82*T82 = factorial 82 := by
  change F82*T82 = factFrom 1 0 (0+82)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_82 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 82) : factorial 82/Q+1 ≠ y^2 := by
  rw [T_eq_82] at hd
  exact exclude exps82 certs82 fact_82_checked (by decide +kernel) (by decide +kernel)
    sBound82 matches82 check82 hQ hd
private noncomputable def F83 : Nat := 0xb816d64dff9e1d0ab231e048186752b594addca757eddbd5d64f386fd1a935db2f51ee0b8a68909d7e80000000000000000000
private noncomputable def T83 : Nat := 83
private noncomputable def S83 : Nat := 9
private noncomputable def exps83 : List (Nat × Nat) := [(83, 1)]
private noncomputable def certs83 : List (Nat × Gap) := [(1,⟨rootShift (F83*1) 0x96f1a87907a007d7a9a1ba0bb1eb39 204 1, 2, 7, 1, 3⟩), (83,⟨rootShift (F83*83) 0x2122f22dcfd2b145ef403c9270042cb 207 1, 7, 8, 8, 9⟩)]
private theorem check83 : (certs83.all fun (r,w) => w.check (F83*r) S83) = true := by decide +kernel
private theorem sBound83 : T83 < (S83+1)^2 := by decide +kernel
private theorem matches83 : (certs83.map Prod.fst) = cores (exps83.map Prod.fst) := by decide +kernel
private theorem T_eq_83 : divProd 83 = T83 := by decide +kernel
private theorem fact_83_checked : F83*T83 = factorial 83 := by
  change F83*T83 = factFrom 1 0 (0+83)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_83 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 83) : factorial 83/Q+1 ≠ y^2 := by
  rw [T_eq_83] at hd
  exact exclude exps83 certs83 fact_83_checked (by decide +kernel) (by decide +kernel)
    sBound83 matches83 check83 hQ hd
private noncomputable def F84 : Nat := 0x3d4bb1dbc02595352fe21ae28dbd37858f439c213090306079a66f541c0bf2a33f7bd636ff1363600000000000000000
private noncomputable def T84 : Nat := 351298031616
private noncomputable def S84 : Nat := 592704
private noncomputable def exps84 : List (Nat × Nat) := [(2, 12), (3, 6), (7, 6)]
private noncomputable def certs84 : List (Nat × Gap) := [(1,⟨0x7d4439037e8f25a30eed037e2e498dcc8ccb590f22645461, 32453, 43595, 411983, 553428⟩), (7,⟨rootShift (F84*7) 0x62dece076dc5e481a6b3b932cf4c9 193 1, 11611, 289074, 14521, 361523⟩), (3,⟨rootShift (F84*3) 0x25c1b9265de55e77d51a30158813f 192 1, 117291, 549791, 25679, 120368⟩), (21,⟨rootShift (F84*21) 0x722a6661d603e6c2f24b50b085ee6 194 1, 350242, 589397, 9859, 16591⟩), (2,⟨rootShift (F84*2) 0x2e3e0b830ee399e02db02beb8175d 192 1, 15322, 27675, 318325, 574967⟩), (14,⟨rootShift (F84*14) 0x45e97114092f54c2fd5b04fe84f88 193 1, 77785, 142733, 282697, 518740⟩), (6,⟨rootShift (F84*6) 0x6acacb3648b8ac36cbad0452a3f0b 193 1, 30370, 576991, 5451, 103562⟩), (42,⟨rootShift (F84*42) 0x50ba2f8232e7c9084ef22ca428d84 194 1, 7275, 540934, 4789, 356087⟩)]
private theorem check84 : (certs84.all fun (r,w) => w.check (F84*r) S84) = true := by decide +kernel
private theorem sBound84 : T84 < (S84+1)^2 := by decide +kernel
private theorem matches84 : (certs84.map Prod.fst) = cores (exps84.map Prod.fst) := by decide +kernel
private theorem T_eq_84 : divProd 84 = T84 := by decide +kernel
private theorem fact_84_checked : F84*T84 = factorial 84 := by
  change F84*T84 = factFrom 1 0 (0+84)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_84 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 84) : factorial 84/Q+1 ≠ y^2 := by
  rw [T_eq_84] at hd
  exact exclude exps84 certs84 fact_84_checked (by decide +kernel) (by decide +kernel)
    sBound84 matches84 check84 hQ hd
private noncomputable def F85 : Nat := 0x3afba582df985ab7856c7f880a744e1fbb73001028a4ba87c2ecad3c4c42373b7389bba8af97ff46ca8e00000000000000000000
private noncomputable def T85 : Nat := 7225
private noncomputable def S85 : Nat := 85
private noncomputable def exps85 : List (Nat × Nat) := [(5, 2), (17, 2)]
private noncomputable def certs85 : List (Nat × Gap) := [(1,⟨rootShift (F85*1) 0x21554a542a55430f6e85123d87fd9ee 207 1, 7, 59, 5, 42⟩), (17,⟨rootShift (F85*17) 0x40ad03e845c0198c99831c9552d8d55 209 1, 71, 84, 11, 13⟩), (5,⟨rootShift (F85*5) 0x7741a0ae48b2bc030a12fd9fcccd1f2 209 1, 16, 53, 13, 43⟩), (85,⟨rootShift (F85*85) 0xe7642db982c2bc97ecbe635bf92bb91 211 1, 28, 33, 45, 53⟩)]
private theorem check85 : (certs85.all fun (r,w) => w.check (F85*r) S85) = true := by decide +kernel
private theorem sBound85 : T85 < (S85+1)^2 := by decide +kernel
private theorem matches85 : (certs85.map Prod.fst) = cores (exps85.map Prod.fst) := by decide +kernel
private theorem T_eq_85 : divProd 85 = T85 := by decide +kernel
private theorem fact_85_checked : F85*T85 = factorial 85 := by
  change F85*T85 = factFrom 1 0 (0+85)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_85 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 85) : factorial 85/Q+1 ≠ y^2 := by
  rw [T_eq_85] at hd
  exact exclude exps85 certs85 fact_85_checked (by decide +kernel) (by decide +kernel)
    sBound85 matches85 check85 hQ hd
private noncomputable def F86 : Nat := 0x135b41e2ba54af2a7b66eb7add92014ff8c26cfc5f626e6063dd22aa2bf4c0d8b534f4aa5e8e0e2e61fbed00000000000000000000
private noncomputable def T86 : Nat := 7396
private noncomputable def S86 : Nat := 86
private noncomputable def exps86 : List (Nat × Nat) := [(2, 2), (43, 2)]
private noncomputable def certs86 : List (Nat × Gap) := [(1,⟨rootShift (F86*1) 0xe8bf9b9c9e84b5ffe7fe17f23b55a74 211 1, 27, 49, 43, 78⟩), (43,⟨rootShift (F86*43) 0x11bf351f2b29d51d82e6253ffc97a4c1 213 1, 35, 82, 3, 7⟩), (2,⟨rootShift (F86*2) 0xa493f9214c948953c92b28bb7da702a 211 1, 85, 86, 1, 1⟩), (86,⟨rootShift (F86*86) 0x191910cfefafa1ed806431e006043b68 214 1, 9, 82, 1, 9⟩)]
private theorem check86 : (certs86.all fun (r,w) => w.check (F86*r) S86) = true := by decide +kernel
private theorem sBound86 : T86 < (S86+1)^2 := by decide +kernel
private theorem matches86 : (certs86.map Prod.fst) = cores (exps86.map Prod.fst) := by decide +kernel
private theorem T_eq_86 : divProd 86 = T86 := by decide +kernel
private theorem fact_86_checked : F86*T86 = factorial 86 := by
  change F86*T86 = factFrom 1 0 (0+86)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_86 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 86) : factorial 86/Q+1 ≠ y^2 := by
  rw [T_eq_86] at hd
  exact exclude exps86 certs86 fact_86_checked (by decide +kernel) (by decide +kernel)
    sBound86 matches86 check86 hQ hd
private noncomputable def F87 : Nat := 0x66d85d54496b242a8b3f86777a5ae230ffc84a6bfdbdbeaf38d9e21cc1d2f4dd93b60e13822935475c7910c00000000000000000000
private noncomputable def T87 : Nat := 7569
private noncomputable def S87 : Nat := 87
private noncomputable def exps87 : List (Nat × Nat) := [(3, 2), (29, 2)]
private noncomputable def certs87 : List (Nat × Gap) := [(1,⟨rootShift (F87*1) 0x193e500fe301fc264e4009bb2f13de28 214 1, 37, 57, 50, 77⟩), (29,⟨rootShift (F87*29) 0x25802bb99b02dcd4757faa239bd2b444 216 1, 14, 37, 25, 66⟩), (3,⟨rootShift (F87*3) 0x3a4c126ef6cf08d529790313f0926b50 215 1, 3, 28, 7, 65⟩), (87,⟨rootShift (F87*87) 0x569aa5109a3d49ac9dc3c177e6733849 217 1, 23, 59, 16, 41⟩)]
private theorem check87 : (certs87.all fun (r,w) => w.check (F87*r) S87) = true := by decide +kernel
private theorem sBound87 : T87 < (S87+1)^2 := by decide +kernel
private theorem matches87 : (certs87.map Prod.fst) = cores (exps87.map Prod.fst) := by decide +kernel
private theorem T_eq_87 : divProd 87 = T87 := by decide +kernel
private theorem fact_87_checked : F87*T87 = factorial 87 := by
  change F87*T87 = factFrom 1 0 (0+87)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_87 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 87) : factorial 87/Q+1 ≠ y^2 := by
  rw [T_eq_87] at hd
  exact exclude exps87 certs87 fact_87_checked (by decide +kernel) (by decide +kernel)
    sBound87 matches87 check87 hQ hd
private noncomputable def F88 : Nat := 0x1246cc7343993fb69c5d31c25f10e25793dfc9f4ab6d62c830c1b1f30af48b995c1b5ec34f80e44e1b266a82000000000000000000
private noncomputable def T88 : Nat := 59969536
private noncomputable def S88 : Nat := 7744
private noncomputable def exps88 : List (Nat × Nat) := [(2, 12), (11, 4)]
private noncomputable def certs88 : List (Nat × Gap) := [(1,⟨rootShift (F88*1) 0xef86ab8ddf1fd7766d98c409baacead 211 1, 2671, 3526, 4964, 6553⟩), (11,⟨rootShift (F88*11) 0x90708ca2d0c3761665a52c42f88614d 212 1, 4386, 6377, 2117, 3078⟩), (2,⟨rootShift (F88*2) 0xa95ed8f3736ee996f970ad596018d4a 211 1, 4363, 4822, 6977, 7711⟩), (22,⟨rootShift (F88*22) 0x1988979a5e42be4ff0fd188e41461e81 213 1, 47, 247, 1461, 7678⟩)]
private theorem check88 : (certs88.all fun (r,w) => w.check (F88*r) S88) = true := by decide +kernel
private theorem sBound88 : T88 < (S88+1)^2 := by decide +kernel
private theorem matches88 : (certs88.map Prod.fst) = cores (exps88.map Prod.fst) := by decide +kernel
private theorem T_eq_88 : divProd 88 = T88 := by decide +kernel
private theorem fact_88_checked : F88*T88 = factorial 88 := by
  change F88*T88 = factFrom 1 0 (0+88)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_88 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 88) : factorial 88/Q+1 ≠ y^2 := by
  rw [T_eq_88] at hd
  exact exclude exps88 certs88 fact_88_checked (by decide +kernel) (by decide +kernel)
    sBound88 matches88 check88 hQ hd
theorem band_79_89 {n Q y : Nat} (lo : 79 ≤ n) (hi : n < 89) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn79 : n=79
  · subst n; exact exclude_79 hQ hd
  by_cases hn80 : n=80
  · subst n; exact exclude_80 hQ hd
  by_cases hn81 : n=81
  · subst n; exact exclude_81 hQ hd
  by_cases hn82 : n=82
  · subst n; exact exclude_82 hQ hd
  by_cases hn83 : n=83
  · subst n; exact exclude_83 hQ hd
  by_cases hn84 : n=84
  · subst n; exact exclude_84 hQ hd
  by_cases hn85 : n=85
  · subst n; exact exclude_85 hQ hd
  by_cases hn86 : n=86
  · subst n; exact exclude_86 hQ hd
  by_cases hn87 : n=87
  · subst n; exact exclude_87 hQ hd
  by_cases hn88 : n=88
  · subst n; exact exclude_88 hQ hd
  omega

private noncomputable def F89 : Nat := 0x4154312cc1d0f84dac4adeacd5ef4a0d2b021cd22002aee7b2c75b22cf58be3dddcb956a015ea8116fec01154e2000000000000000000000
private noncomputable def T89 : Nat := 89
private noncomputable def S89 : Nat := 9
private noncomputable def exps89 : List (Nat × Nat) := [(89, 1)]
private noncomputable def certs89 : List (Nat × Gap) := [(1,⟨rootShift (F89*1) 0x3f5881ff6fe691d762cd6cf7fe9783ecc 224 1, 1, 5, 2, 9⟩), (89,⟨rootShift (F89*89) 0xd6de48d244242d5b4 227 2, 8, 9, 1, 1⟩)]
private theorem check89 : (certs89.all fun (r,w) => w.check (F89*r) S89) = true := by decide +kernel
private theorem sBound89 : T89 < (S89+1)^2 := by decide +kernel
private theorem matches89 : (certs89.map Prod.fst) = cores (exps89.map Prod.fst) := by decide +kernel
private theorem T_eq_89 : divProd 89 = T89 := by decide +kernel
private theorem fact_89_checked : F89*T89 = factorial 89 := by
  change F89*T89 = factFrom 1 0 (0+89)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_89 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 89) : factorial 89/Q+1 ≠ y^2 := by
  rw [T_eq_89] at hd
  exact exclude exps89 certs89 fact_89_checked (by decide +kernel) (by decide +kernel)
    sBound89 matches89 check89 hQ hd
private noncomputable def F90 : Nat := 0x10850c0244441f96d30aacbffc1daedde0f6c3cccc6dec0b626d0bb9b7baf5cea1cb76956c6c1b28f5fd3d00000000000000000000
private noncomputable def T90 : Nat := 531441000000
private noncomputable def S90 : Nat := 729000
private noncomputable def exps90 : List (Nat × Nat) := [(2, 6), (3, 12), (5, 6)]
private noncomputable def certs90 : List (Nat × Gap) := [(1,⟨rootShift (F90*1) 0xfbf0df43a24f933b07e542558a70c8d 211 1, 140083, 696170, 70025, 348003⟩), (5,⟨rootShift (F90*5) 0xe157c193f22f1af17b753265dc5369d 212 1, 239718, 327293, 479759, 655027⟩), (3,⟨rootShift (F90*3) 0x91754956fee3340164f7c81fd8eabb0 211 1, 18381, 605995, 12307, 405744⟩), (15,⟨rootShift (F90*15) 0x821a0aa3068e926ff7395b350fead8e 212 1, 36867, 94381, 280987, 719338⟩), (2,⟨rootShift (F90*2) 0xb2262cf719a2a0d8a51e8ff99f0eff8 211 1, 581055, 676318, 142612, 165993⟩), (10,⟨rootShift (F90*10) 0x9f576750adb83402aa84d5100d7f7b0 212 1, 607148, 697281, 152789, 175471⟩), (6,⟨rootShift (F90*6) 0xcdb579bf090e8180f2bcc30cc22175a 212 1, 627318, 722267, 58841, 67747⟩), (30,⟨rootShift (F90*30) 0x16ffbb61a41d07de9430cfdc673025b1 213 1, 579626, 696863, 113115, 135994⟩)]
private theorem check90 : (certs90.all fun (r,w) => w.check (F90*r) S90) = true := by decide +kernel
private theorem sBound90 : T90 < (S90+1)^2 := by decide +kernel
private theorem matches90 : (certs90.map Prod.fst) = cores (exps90.map Prod.fst) := by decide +kernel
private theorem T_eq_90 : divProd 90 = T90 := by decide +kernel
private theorem fact_90_checked : F90*T90 = factorial 90 := by
  change F90*T90 = factFrom 1 0 (0+90)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_90 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 90) : factorial 90/Q+1 ≠ y^2 := by
  rw [T_eq_90] at hd
  exact exclude exps90 certs90 fact_90_checked (by decide +kernel) (by decide +kernel)
    sBound90 matches90 check90 hQ hd
private noncomputable def F91 : Nat := 0x16766077f04471dbf002723be91e6e19519f7940129c59e599ab185e68916466a26fde13c4621012d4a898e66163c000000000000000000000
private noncomputable def T91 : Nat := 8281
private noncomputable def S91 : Nat := 91
private noncomputable def exps91 : List (Nat × Nat) := [(7, 2), (13, 2)]
private noncomputable def certs91 : List (Nat × Gap) := [(1,⟨rootShift (F91*1) 0xd80f07df2419c4cad 227 2, 23, 72, 8, 25⟩), (13,⟨rootShift (F91*13) 0xefb21447b82215d45 229 2, 15, 91, 1, 6⟩), (7,⟨rootShift (F91*7) 0xa353358c9f9563476 228 2, 8, 25, 25, 78⟩), (91,⟨rootShift (F91*91) 0xb5315f32dbaec0882 230 2, 1, 27, 3, 80⟩)]
private theorem check91 : (certs91.all fun (r,w) => w.check (F91*r) S91) = true := by decide +kernel
private theorem sBound91 : T91 < (S91+1)^2 := by decide +kernel
private theorem matches91 : (certs91.map Prod.fst) = cores (exps91.map Prod.fst) := by decide +kernel
private theorem T_eq_91 : divProd 91 = T91 := by decide +kernel
private theorem fact_91_checked : F91*T91 = factorial 91 := by
  change F91*T91 = factFrom 1 0 (0+91)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_91 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 91) : factorial 91/Q+1 ≠ y^2 := by
  rw [T_eq_91] at hd
  exact exclude exps91 certs91 fact_91_checked (by decide +kernel) (by decide +kernel)
    sBound91 matches91 check91 hQ hd
private noncomputable def F92 : Nat := 0x15fa0c4bba2a48cdc69dbc493199347d5e680881042ca163cfd7d1c333eaebf0648cf701db91e8968977955a23f11c00000000000000000000
private noncomputable def T92 : Nat := 778688
private noncomputable def S92 : Nat := 882
private noncomputable def exps92 : List (Nat × Nat) := [(2, 6), (23, 3)]
private noncomputable def certs92 : List (Nat × Gap) := [(1,⟨rootShift (F92*1) 0xda6ed8224be1c9c4a 227 2, 589, 820, 51, 71⟩), (23,⟨rootShift (F92*23) 0xb62f8a4a20be01ad4 229 2, 117, 383, 245, 802⟩), (2,⟨rootShift (F92*2) 0x9a74980f30a10228a 227 2, 269, 559, 205, 426⟩), (46,⟨rootShift (F92*46) 0x80d32298afde46453 229 2, 271, 440, 449, 729⟩)]
private theorem check92 : (certs92.all fun (r,w) => w.check (F92*r) S92) = true := by decide +kernel
private theorem sBound92 : T92 < (S92+1)^2 := by decide +kernel
private theorem matches92 : (certs92.map Prod.fst) = cores (exps92.map Prod.fst) := by decide +kernel
private theorem T_eq_92 : divProd 92 = T92 := by decide +kernel
private theorem fact_92_checked : F92*T92 = factorial 92 := by
  change F92*T92 = factFrom 1 0 (0+92)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_92 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 92) : factorial 92/Q+1 ≠ y^2 := by
  rw [T_eq_92] at hd
  exact exclude exps92 certs92 fact_92_checked (by decide +kernel) (by decide +kernel)
    sBound92 matches92 check92 hQ hd
private noncomputable def F93 : Nat := 0x2cecb17aa0e685f1601db5aa705b33838bc7ac910614de0a454cd4c03139e6b0c8ba23145b4b2ae4ee1570a8909c9250000000000000000000000
private noncomputable def T93 : Nat := 8649
private noncomputable def S93 : Nat := 93
private noncomputable def exps93 : List (Nat × Nat) := [(3, 2), (31, 2)]
private noncomputable def certs93 : List (Nat × Gap) := [(1,⟨rootShift (F93*1) 0x1318dd0af957dd4a17 233 2, 19, 36, 47, 89⟩), (31,⟨rootShift (F93*31) 0x36e10d80641e3ffd98 236 2, 1, 19, 4, 75⟩), (3,⟨rootShift (F93*3) 0x160d2c5a85f911b024 234 2, 28, 47, 31, 52⟩), (93,⟨rootShift (F93*93) 0x3f5e72e221a6435dab 237 2, 14, 67, 9, 43⟩)]
private theorem check93 : (certs93.all fun (r,w) => w.check (F93*r) S93) = true := by decide +kernel
private theorem sBound93 : T93 < (S93+1)^2 := by decide +kernel
private theorem matches93 : (certs93.map Prod.fst) = cores (exps93.map Prod.fst) := by decide +kernel
private theorem T_eq_93 : divProd 93 = T93 := by decide +kernel
private theorem fact_93_checked : F93*T93 = factorial 93 := by
  change F93*T93 = factFrom 1 0 (0+93)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_93 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 93) : factorial 93/Q+1 ≠ y^2 := by
  rw [T_eq_93] at hd
  exact exclude exps93 certs93 fact_93_checked (by decide +kernel) (by decide +kernel)
    sBound93 matches93 check93 hQ hd
private noncomputable def F94 : Nat := 0x10258a211b4c62c2206dbdf14fcee829f335131e76e095ce0d9c17d3ed9b8b6f6ec86ec1d10673dfd59d21a6a0a81aac18000000000000000000000
private noncomputable def T94 : Nat := 8836
private noncomputable def S94 : Nat := 94
private noncomputable def exps94 : List (Nat × Nat) := [(2, 2), (47, 2)]
private noncomputable def certs94 : List (Nat × Gap) := [(1,⟨rootShift (F94*1) 0x3fb56edacae9436be5 237 2, 30, 43, 37, 53⟩), (47,⟨rootShift (F94*47) 0x4a57cd6f289b800a43 239 2, 25, 38, 52, 79⟩), (2,⟨rootShift (F94*2) 0x2d0c82bc946fadaeee 237 2, 29, 35, 63, 76⟩), (94,⟨rootShift (F94*94) 0x6923087e7b020197e7 240 2, 10, 91, 1, 9⟩)]
private theorem check94 : (certs94.all fun (r,w) => w.check (F94*r) S94) = true := by decide +kernel
private theorem sBound94 : T94 < (S94+1)^2 := by decide +kernel
private theorem matches94 : (certs94.map Prod.fst) = cores (exps94.map Prod.fst) := by decide +kernel
private theorem T_eq_94 : divProd 94 = T94 := by decide +kernel
private theorem fact_94_checked : F94*T94 = factorial 94 := by
  change F94*T94 = factFrom 1 0 (0+94)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_94 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 94) : factorial 94/Q+1 ≠ y^2 := by
  rw [T_eq_94] at hd
  exact exclude exps94 certs94 fact_94_checked (by decide +kernel) (by decide +kernel)
    sBound94 matches94 check94 hQ hd
private noncomputable def F95 : Nat := 0x5ddceb0d410c36036fb6896dfbba31650a84b32f12b730f1dc96d8a992632730def23301a220cb5d44e2f21a25ec29defa0000000000000000000000
private noncomputable def T95 : Nat := 9025
private noncomputable def S95 : Nat := 95
private noncomputable def exps95 : List (Nat × Nat) := [(5, 2), (19, 2)]
private noncomputable def certs95 : List (Nat × Gap) := [(1,⟨rootShift (F95*1) 0x69b1d1cb00a629702d 240 2, 13, 27, 40, 83⟩), (19,⟨rootShift (F95*19) 0x60fdf544502ea72f72 242 2, 2, 95, 1, 47⟩), (5,⟨rootShift (F95*5) 0x5e893fdecc71d6f7d2 241 2, 47, 64, 36, 49⟩), (95,⟨rootShift (F95*95) 0xad812de6ecb1bd100f 243 2, 7, 12, 52, 89⟩)]
private theorem check95 : (certs95.all fun (r,w) => w.check (F95*r) S95) = true := by decide +kernel
private theorem sBound95 : T95 < (S95+1)^2 := by decide +kernel
private theorem matches95 : (certs95.map Prod.fst) = cores (exps95.map Prod.fst) := by decide +kernel
private theorem T_eq_95 : divProd 95 = T95 := by decide +kernel
private theorem fact_95_checked : F95*T95 = factorial 95 := by
  change F95*T95 = factFrom 1 0 (0+95)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_95 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 95) : factorial 95/Q+1 ≠ y^2 := by
  rw [T_eq_95] at hd
  exact exclude exps95 certs95 fact_95_checked (by decide +kernel) (by decide +kernel)
    sBound95 matches95 check95 hQ hd
private noncomputable def F96 : Nat := 0x6cf080586fbe23b17c7ce8eb66f56edc04ff7ac35ff5dde8c6a35b009849882f7838a41689a270c51b2d74b59745e1faa8f0000000000000000
private noncomputable def T96 : Nat := 782757789696
private noncomputable def S96 : Nat := 884736
private noncomputable def exps96 : List (Nat × Nat) := [(2, 30), (3, 6)]
private noncomputable def certs96 : List (Nat × Gap) := [(1,⟨rootShift (F96*1) 0xc437a27b8568fa9f1 230 2, 44745, 876686, 11696, 229159⟩), (3,⟨rootShift (F96*3) 0x1c524fdc308e8f7848 231 2, 278579, 411889, 423168, 625669⟩), (2,⟨rootShift (F96*2) 0x8abf212885167f68d 230 2, 791267, 813754, 330413, 339803⟩), (6,⟨rootShift (F96*6) 0x1406bea7cf9e22cc7f 231 2, 63937, 865025, 23318, 315477⟩)]
private theorem check96 : (certs96.all fun (r,w) => w.check (F96*r) S96) = true := by decide +kernel
private theorem sBound96 : T96 < (S96+1)^2 := by decide +kernel
private theorem matches96 : (certs96.map Prod.fst) = cores (exps96.map Prod.fst) := by decide +kernel
private theorem T_eq_96 : divProd 96 = T96 := by decide +kernel
private theorem fact_96_checked : F96*T96 = factorial 96 := by
  change F96*T96 = factFrom 1 0 (0+96)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_96 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 96) : factorial 96/Q+1 ≠ y^2 := by
  rw [T_eq_96] at hd
  exact exclude exps96 certs96 fact_96_checked (by decide +kernel) (by decide +kernel)
    sBound96 matches96 check96 hQ hd
private noncomputable def F97 : Nat := 0x4d8e375ef58d1ce91adfecd1960c3a2c228ee1259710c93af769cb892c6a5933cb5652d10b7be4c852991c5646f18020b2c4dc00000000000000000000000
private noncomputable def T97 : Nat := 97
private noncomputable def S97 : Nat := 9
private noncomputable def exps97 : List (Nat × Nat) := [(97, 1)]
private noncomputable def certs97 : List (Nat × Gap) := [(1,⟨rootShift (F97*1) 0x1d11b941b4f31ba5cba 250 2, 6, 7, 7, 8⟩), (97,⟨rootShift (F97*97) 0x2f397b1dfe355aac01c 253 2, 1, 3, 3, 8⟩)]
private theorem check97 : (certs97.all fun (r,w) => w.check (F97*r) S97) = true := by decide +kernel
private theorem sBound97 : T97 < (S97+1)^2 := by decide +kernel
private theorem matches97 : (certs97.map Prod.fst) = cores (exps97.map Prod.fst) := by decide +kernel
private theorem T_eq_97 : divProd 97 = T97 := by decide +kernel
private theorem fact_97_checked : F97*T97 = factorial 97 := by
  change F97*T97 = factFrom 1 0 (0+97)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_97 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 97) : factorial 97/Q+1 ≠ y^2 := by
  rw [T_eq_97] at hd
  exact exclude exps97 certs97 fact_97_checked (by decide +kernel) (by decide +kernel)
    sBound97 matches97 check97 hQ hd
private noncomputable def F98 : Nat := 0xc886d996bd001afbed342864e9ffd757c77e6f81b65c3c1e0f8ae0f214cc9a4c8e553a5ac5842661a5b0fc64acc4a716623700000000000000000000000
private noncomputable def T98 : Nat := 941192
private noncomputable def S98 : Nat := 970
private noncomputable def exps98 : List (Nat × Nat) := [(2, 3), (7, 6)]
private noncomputable def certs98 : List (Nat × Gap) := [(1,⟨rootShift (F98*1) 0x90a0090bda8365aec5 246 2, 262, 531, 337, 683⟩), (7,⟨rootShift (F98*7) 0x1b54e28f85032845420 248 2, 699, 959, 164, 225⟩), (2,⟨rootShift (F98*2) 0x1990fc92b2d3eac5c49 247 2, 53, 296, 171, 955⟩), (14,⟨rootShift (F98*14) 0x13538b7a22edfc14724 248 2, 59, 143, 380, 921⟩)]
private theorem check98 : (certs98.all fun (r,w) => w.check (F98*r) S98) = true := by decide +kernel
private theorem sBound98 : T98 < (S98+1)^2 := by decide +kernel
private theorem matches98 : (certs98.map Prod.fst) = cores (exps98.map Prod.fst) := by decide +kernel
private theorem T_eq_98 : divProd 98 = T98 := by decide +kernel
private theorem fact_98_checked : F98*T98 = factorial 98 := by
  change F98*T98 = factFrom 1 0 (0+98)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_98 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 98) : factorial 98/Q+1 ≠ y^2 := by
  rw [T_eq_98] at hd
  exact exclude exps98 certs98 fact_98_checked (by decide +kernel) (by decide +kernel)
    sBound98 matches98 check98 hQ hd
theorem band_89_99 {n Q y : Nat} (lo : 89 ≤ n) (hi : n < 99) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn89 : n=89
  · subst n; exact exclude_89 hQ hd
  by_cases hn90 : n=90
  · subst n; exact exclude_90 hQ hd
  by_cases hn91 : n=91
  · subst n; exact exclude_91 hQ hd
  by_cases hn92 : n=92
  · subst n; exact exclude_92 hQ hd
  by_cases hn93 : n=93
  · subst n; exact exclude_93 hQ hd
  by_cases hn94 : n=94
  · subst n; exact exclude_94 hQ hd
  by_cases hn95 : n=95
  · subst n; exact exclude_95 hQ hd
  by_cases hn96 : n=96
  · subst n; exact exclude_96 hQ hd
  by_cases hn97 : n=97
  · subst n; exact exclude_97 hQ hd
  by_cases hn98 : n=98
  · subst n; exact exclude_98 hQ hd
  omega

private noncomputable def F99 : Nat := 0x4b389ff5a8c2971de72f3946252fc61f0d7becfe5993d89e2bb3cb717b22bd608bb381aa06550f4345cb6e9f9598b63474077800000000000000000000000
private noncomputable def T99 : Nat := 970299
private noncomputable def S99 : Nat := 985
private noncomputable def exps99 : List (Nat × Nat) := [(3, 6), (11, 3)]
private noncomputable def certs99 : List (Nat × Gap) := [(1,⟨rootShift (F99*1) 0x1d844fa2a628292bfa1 250 2, 91, 302, 295, 979⟩), (11,⟨rootShift (F99*11) 0x23994109680cae55e7d 251 2, 99, 299, 248, 749⟩), (3,⟨rootShift (F99*3) 0x110aa3634661f4320a6 250 2, 301, 775, 87, 224⟩), (33,⟨rootShift (F99*33) 0x291b1450c8c0cb67e53 252 2, 142, 275, 489, 947⟩)]
private theorem check99 : (certs99.all fun (r,w) => w.check (F99*r) S99) = true := by decide +kernel
private theorem sBound99 : T99 < (S99+1)^2 := by decide +kernel
private theorem matches99 : (certs99.map Prod.fst) = cores (exps99.map Prod.fst) := by decide +kernel
private theorem T_eq_99 : divProd 99 = T99 := by decide +kernel
private theorem fact_99_checked : F99*T99 = factorial 99 := by
  change F99*T99 = factFrom 1 0 (0+99)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_99 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 99) : factorial 99/Q+1 ≠ y^2 := by
  rw [T_eq_99] at hd
  exact exclude exps99 certs99 fact_99_checked (by decide +kernel) (by decide +kernel)
    sBound99 matches99 check99 hQ hd
private noncomputable def F100 : Nat := 0x74c77e7ef06cc3444b96fd37ab2a4c22578d9ac2431b2efba5ef7a802ce4c7a778a73f09613b626b3bb2a9cc34136b79a498890000000000000000000000
private noncomputable def T100 : Nat := 1000000000
private noncomputable def S100 : Nat := 31622
private noncomputable def exps100 : List (Nat × Nat) := [(2, 9), (5, 9)]
private noncomputable def certs100 : List (Nat × Gap) := [(1,⟨rootShift (F100*1) 0x17b0874f60592329b39 248 2, 290, 30051, 141, 14611⟩), (5,⟨rootShift (F100*5) 0x1530477c47ff3d93f18 249 2, 6752, 10871, 17607, 28348⟩), (2,⟨rootShift (F100*2) 0x10c044ee9c171c84967 248 2, 11731, 30119, 5306, 13623⟩), (10,⟨rootShift (F100*10) 0x1df716da3c0054afbed 250 2, 23804, 31225, 14165, 18581⟩)]
private theorem check100 : (certs100.all fun (r,w) => w.check (F100*r) S100) = true := by decide +kernel
private theorem sBound100 : T100 < (S100+1)^2 := by decide +kernel
private theorem matches100 : (certs100.map Prod.fst) = cores (exps100.map Prod.fst) := by decide +kernel
private theorem T_eq_100 : divProd 100 = T100 := by decide +kernel
private theorem fact_100_checked : F100*T100 = factorial 100 := by
  change F100*T100 = factFrom 1 0 (100+0)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_100 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 100) : factorial 100/Q+1 ≠ y^2 := by
  rw [T_eq_100] at hd
  exact exclude exps100 certs100 fact_100_checked (by decide +kernel) (by decide +kernel)
    sBound100 matches100 check100 hQ hd
private noncomputable def F101 : Nat := 0x1b30964ec395dc24069528d54bbda40d16e966ef9a70eb21b5b2943a321cdf10391745570cca9420c6ecb3b72ed2ee8b02ea2735c61a000000000000000000000000
private noncomputable def T101 : Nat := 101
private noncomputable def S101 : Nat := 10
private noncomputable def exps101 : List (Nat × Nat) := [(101, 1)]
private noncomputable def certs101 : List (Nat × Gap) := [(1,⟨rootShift (F101*1) 0x188c28051b71baee2dbc 263 2, 3, 8, 2, 5⟩), (101,⟨rootShift (F101*101) 0x138a601a7f24a0d37fd5 266 2, 2, 9, 1, 4⟩)]
private theorem check101 : (certs101.all fun (r,w) => w.check (F101*r) S101) = true := by decide +kernel
private theorem sBound101 : T101 < (S101+1)^2 := by decide +kernel
private theorem matches101 : (certs101.map Prod.fst) = cores (exps101.map Prod.fst) := by decide +kernel
private theorem T_eq_101 : divProd 101 = T101 := by decide +kernel
private theorem fact_101_checked : F101*T101 = factorial 101 := by
  change F101*T101 = factFrom 1 0 (100+1)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_101 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 101) : factorial 101/Q+1 ≠ y^2 := by
  rw [T_eq_101] at hd
  exact exclude exps101 certs101 fact_101_checked (by decide +kernel) (by decide +kernel)
    sBound101 matches101 check101 hQ hd
private noncomputable def F102 : Nat := 0xa997af8564bfc82f8aee9ae7b489d481c274288d6ebbcc1ad633af4a44cb17c0a7bd9685cb20d54d16795f2569b20b37e9779538c00000000000000000000000
private noncomputable def T102 : Nat := 108243216
private noncomputable def S102 : Nat := 10404
private noncomputable def exps102 : List (Nat × Nat) := [(2, 4), (3, 4), (17, 4)]
private noncomputable def certs102 : List (Nat × Gap) := [(1,⟨rootShift (F102*1) 0x4ea1aa8a461efbf6399 256 2, 4457, 10400, 3, 7⟩), (17,⟨rootShift (F102*17) 0x4c48a508ef2a723962d 258 2, 2837, 4044, 4896, 6979⟩), (3,⟨rootShift (F102*3) 0x5acbbc828672033a4b9 257 2, 4723, 6994, 6393, 9467⟩), (51,⟨rootShift (F102*51) 0xb02b791807edc840479 259 2, 309, 8669, 200, 5611⟩), (2,⟨rootShift (F102*2) 0x6f33a59bb325915d2ef 257 2, 3251, 6308, 3804, 7381⟩), (34,⟨rootShift (F102*34) 0xd7c359295b4822c7aa6 259 2, 246, 359, 7097, 10357⟩), (6,⟨rootShift (F102*6) 0x4033cdb90e3e345e3a8 257 2, 6503, 9251, 3978, 5659⟩), (102,⟨rootShift (F102*102) 0xf9244951d51302889de 260 2, 6701, 7574, 5304, 5995⟩)]
private theorem check102 : (certs102.all fun (r,w) => w.check (F102*r) S102) = true := by decide +kernel
private theorem sBound102 : T102 < (S102+1)^2 := by decide +kernel
private theorem matches102 : (certs102.map Prod.fst) = cores (exps102.map Prod.fst) := by decide +kernel
private theorem T_eq_102 : divProd 102 = T102 := by decide +kernel
private theorem fact_102_checked : F102*T102 = factorial 102 := by
  change F102*T102 = factFrom 1 0 (100+2)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_102 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 102) : factorial 102/Q+1 ≠ y^2 := by
  rw [T_eq_102] at hd
  exact exclude exps102 certs102 fact_102_checked (by decide +kernel) (by decide +kernel)
    sBound102 matches102 check102 hQ hd
private noncomputable def F103 : Nat := 0x4462d40b5a2c8b0f1c0e681377df98fc6c0049c5e290c16368de868fdeca5d88ed976786514c034ff05296825ae4c5b7e1f4ad5e5fa0a4c000000000000000000000000
private noncomputable def T103 : Nat := 103
private noncomputable def S103 : Nat := 10
private noncomputable def exps103 : List (Nat × Nat) := [(103, 1)]
private noncomputable def certs103 : List (Nat × Gap) := [(1,⟨rootShift (F103*1) 0x3de9e318545891a3117f 270 2, 4, 5, 5, 6⟩), (103,⟨rootShift (F103*103) 0x619bc5c1cfcc5abf51b8 273 2, 4, 5, 5, 6⟩)]
private theorem check103 : (certs103.all fun (r,w) => w.check (F103*r) S103) = true := by decide +kernel
private theorem sBound103 : T103 < (S103+1)^2 := by decide +kernel
private theorem matches103 : (certs103.map Prod.fst) = cores (exps103.map Prod.fst) := by decide +kernel
private theorem T_eq_103 : divProd 103 = T103 := by decide +kernel
private theorem fact_103_checked : F103*T103 = factorial 103 := by
  change F103*T103 = factFrom 1 0 (100+3)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_103 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 103) : factorial 103/Q+1 ≠ y^2 := by
  rw [T_eq_103] at hd
  exact exclude exps103 certs103 fact_103_checked (by decide +kernel) (by decide +kernel)
    sBound103 matches103 check103 hQ hd
private noncomputable def F104 : Nat := 0x19a60e8255ca17f4e3412de8c5d640230355fc353e7c702637697b872cfd7a96ddb68358b66fb4cdb29343c090166a153134f743ac14a20000000000000000000000
private noncomputable def T104 : Nat := 116985856
private noncomputable def S104 : Nat := 10816
private noncomputable def exps104 : List (Nat × Nat) := [(2, 12), (13, 4)]
private noncomputable def certs104 : List (Nat × Gap) := [(1,⟨rootShift (F104*1) 0x194632d052ffa0b4f98d 263 2, 5491, 6053, 6087, 6710⟩), (13,⟨rootShift (F104*13) 0x1c0a0a6e4b44823ce733 265 2, 501, 8281, 622, 10281⟩), (2,⟨rootShift (F104*2) 0x11df1f08d9d32320d401 263 2, 1145, 4964, 2454, 10639⟩), (26,⟨rootShift (F104*26) 0x13d3a42b5e35826edc99 265 2, 2027, 5712, 3241, 9133⟩)]
private theorem check104 : (certs104.all fun (r,w) => w.check (F104*r) S104) = true := by decide +kernel
private theorem sBound104 : T104 < (S104+1)^2 := by decide +kernel
private theorem matches104 : (certs104.map Prod.fst) = cores (exps104.map Prod.fst) := by decide +kernel
private theorem T_eq_104 : divProd 104 = T104 := by decide +kernel
private theorem fact_104_checked : F104*T104 = factorial 104 := by
  change F104*T104 = factFrom 1 0 (100+4)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_104 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 104) : factorial 104/Q+1 ≠ y^2 := by
  rw [T_eq_104] at hd
  exact exclude exps104 certs104 fact_104_checked (by decide +kernel) (by decide +kernel)
    sBound104 matches104 check104 hQ hd
private noncomputable def F105 : Nat := 0xa1ff88d0c5a0f67f6ed0f2731b59712a40f3e02967af1921067488fceec027eadd87f28f1d4e9aa66476028d90a7c744519e330c5c520000000000000000000000000
private noncomputable def T105 : Nat := 121550625
private noncomputable def S105 : Nat := 11025
private noncomputable def exps105 : List (Nat × Nat) := [(3, 4), (5, 4), (7, 4)]
private noncomputable def certs105 : List (Nat × Gap) := [(1,⟨rootShift (F105*1) 0x141d05fa168f77f946ff 266 2, 704, 8017, 753, 8575⟩), (7,⟨rootShift (F105*7) 0x3cd12ee415439423bae4 268 2, 3674, 6707, 3439, 6278⟩), (5,⟨rootShift (F105*5) 0x23fada5cc12ca55cbb74 267 2, 7586, 9855, 1227, 1594⟩), (35,⟨rootShift (F105*35) 0x3665803242a9c815093d 269 2, 1871, 2518, 6602, 8885⟩), (3,⟨rootShift (F105*3) 0x2e7328f9dafb17a028fb 267 2, 6149, 10650, 347, 601⟩), (21,⟨rootShift (F105*21) 0x231cdf417c384bd18267 268 2, 555, 5647, 658, 6695⟩), (15,⟨rootShift (F105*15) 0x298bc6e26c01886d31bc 268 2, 229, 2287, 992, 9907⟩), (105,⟨rootShift (F105*105) 0x3ecfc881f11bdb21311c 270 2, 2122, 3995, 5403, 10172⟩)]
private theorem check105 : (certs105.all fun (r,w) => w.check (F105*r) S105) = true := by decide +kernel
private theorem sBound105 : T105 < (S105+1)^2 := by decide +kernel
private theorem matches105 : (certs105.map Prod.fst) = cores (exps105.map Prod.fst) := by decide +kernel
private theorem T_eq_105 : divProd 105 = T105 := by decide +kernel
private theorem fact_105_checked : F105*T105 = factorial 105 := by
  change F105*T105 = factFrom 1 0 (100+5)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_105 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 105) : factorial 105/Q+1 ≠ y^2 := by
  rw [T_eq_105] at hd
  exact exclude exps105 certs105 fact_105_checked (by decide +kernel) (by decide +kernel)
    sBound105 matches105 check105 hQ hd
private noncomputable def F106 : Nat := 0xb12887c1eb0a401be6db26b821c0798362e59878d618d66b203db6392acc83818bd5c3d5571128258b3c5d40a54e26251c0481dbaef22e4450000000000000000000000000
private noncomputable def T106 : Nat := 11236
private noncomputable def S106 : Nat := 106
private noncomputable def exps106 : List (Nat × Nat) := [(2, 2), (53, 2)]
private noncomputable def certs106 : List (Nat × Gap) := [(1,⟨rootShift (F106*1) 0x99de49559175caa5c2fb 276 2, 29, 95, 11, 36⟩), (53,⟨rootShift (F106*53) 0x1522ac05bc29cefff99dd 279 2, 20, 89, 9, 40⟩), (2,⟨rootShift (F106*2) 0xd99a46ffc484877eb605 277 2, 16, 49, 33, 101⟩), (106,⟨rootShift (F106*106) 0x1de3d87de3e698e33983c 280 2, 15, 106, 1, 7⟩)]
private theorem check106 : (certs106.all fun (r,w) => w.check (F106*r) S106) = true := by decide +kernel
private theorem sBound106 : T106 < (S106+1)^2 := by decide +kernel
private theorem matches106 : (certs106.map Prod.fst) = cores (exps106.map Prod.fst) := by decide +kernel
private theorem T_eq_106 : divProd 106 = T106 := by decide +kernel
private theorem fact_106_checked : F106*T106 = factorial 106 := by
  change F106*T106 = factFrom 1 0 (100+6)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_106 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 106) : factorial 106/Q+1 ≠ y^2 := by
  rw [T_eq_106] at hd
  exact exclude exps106 certs106 fact_106_checked (by decide +kernel) (by decide +kernel)
    sBound106 matches106 check106 hQ hd
private noncomputable def F107 : Nat := 0x1e5f96e67b300de5c8a06aaf69a963d54aa0a5181794da22f5d31491e51a783be1dd72473fa16d060fd3256ce9575a0234c1b5d38e0a7d76ae4740000000000000000000000000
private noncomputable def T107 : Nat := 107
private noncomputable def S107 : Nat := 10
private noncomputable def exps107 : List (Nat × Nat) := [(107, 1)]
private noncomputable def certs107 : List (Nat × Gap) := [(1,⟨rootShift (F107*1) 0x2e73684079320cdfed948 283 2, 1, 3, 3, 8⟩), (107,⟨rootShift (F107*107) 0x23ecaf921c006bc606692 286 2, 4, 7, 3, 5⟩)]
private theorem check107 : (certs107.all fun (r,w) => w.check (F107*r) S107) = true := by decide +kernel
private theorem sBound107 : T107 < (S107+1)^2 := by decide +kernel
private theorem matches107 : (certs107.map Prod.fst) = cores (exps107.map Prod.fst) := by decide +kernel
private theorem T_eq_107 : divProd 107 = T107 := by decide +kernel
private theorem fact_107_checked : F107*T107 = factorial 107 := by
  change F107*T107 = factFrom 1 0 (100+7)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_107 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 107) : factorial 107/Q+1 ≠ y^2 := by
  rw [T_eq_107] at hd
  exact exclude exps107 certs107 fact_107_checked (by decide +kernel) (by decide +kernel)
    sBound107 matches107 check107 hQ hd
private noncomputable def F108 : Nat := 0x3b5fcfbbcab19a9167c47f1c28fd46ded075e32a9565f8c990fad5588ac1da2699c624f7065c53c5b3259c58be18f399cfd5d80aab8dfb1d00000000000000000000000
private noncomputable def T108 : Nat := 1586874322944
private noncomputable def S108 : Nat := 1259712
private noncomputable def exps108 : List (Nat × Nat) := [(2, 12), (3, 18)]
private noncomputable def certs108 : List (Nat × Gap) := [(1,⟨rootShift (F108*1) 0x2139208fbab7269934f7 269 2, 279997, 795856, 418032, 1188203⟩), (3,⟨rootShift (F108*3) 0x265cdffca6a6f3169718 270 2, 648622, 670687, 1150029, 1189151⟩), (2,⟨rootShift (F108*2) 0x2efc10f433f3828d0004 270 2, 70129, 195977, 392737, 1097512⟩), (6,⟨rootShift (F108*6) 0x6c81a10c5156fdde24af 271 2, 231247, 245259, 1153875, 1223792⟩)]
private theorem check108 : (certs108.all fun (r,w) => w.check (F108*r) S108) = true := by decide +kernel
private theorem sBound108 : T108 < (S108+1)^2 := by decide +kernel
private theorem matches108 : (certs108.map Prod.fst) = cores (exps108.map Prod.fst) := by decide +kernel
private theorem T_eq_108 : divProd 108 = T108 := by decide +kernel
private theorem fact_108_checked : F108*T108 = factorial 108 := by
  change F108*T108 = factFrom 1 0 (100+8)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_108 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 108) : factorial 108/Q+1 ≠ y^2 := by
  rw [T_eq_108] at hd
  exact exclude exps108 certs108 fact_108_checked (by decide +kernel) (by decide +kernel)
    sBound108 matches108 check108 hQ hd
theorem band_99_109 {n Q y : Nat} (lo : 99 ≤ n) (hi : n < 109) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn99 : n=99
  · subst n; exact exclude_99 hQ hd
  by_cases hn100 : n=100
  · subst n; exact exclude_100 hQ hd
  by_cases hn101 : n=101
  · subst n; exact exclude_101 hQ hd
  by_cases hn102 : n=102
  · subst n; exact exclude_102 hQ hd
  by_cases hn103 : n=103
  · subst n; exact exclude_103 hQ hd
  by_cases hn104 : n=104
  · subst n; exact exclude_104 hQ hd
  by_cases hn105 : n=105
  · subst n; exact exclude_105 hQ hd
  by_cases hn106 : n=106
  · subst n; exact exclude_106 hQ hd
  by_cases hn107 : n=107
  · subst n; exact exclude_107 hQ hd
  by_cases hn108 : n=108
  · subst n; exact exclude_108 hQ hd
  omega

private noncomputable def F109 : Nat := 0x55b12f7bc10c5335894694fd63da25e881cbb9c73887b46d220ac4c89c9dedb6f1fb03a983452dd65a2574568552b1b0b957833c1b7d1878153084500000000000000000000000000
private noncomputable def T109 : Nat := 109
private noncomputable def S109 : Nat := 10
private noncomputable def exps109 : List (Nat × Nat) := [(109, 1)]
private noncomputable def certs109 : List (Nat × Gap) := [(1,⟨rootShift (F109*1) 0x6e9e72bc99338d17e7a6a 290 2, 1, 5, 2, 9⟩), (109,⟨rootShift (F109*109) 0xa986a57df70b13399f456 293 2, 3, 5, 5, 8⟩)]
private theorem check109 : (certs109.all fun (r,w) => w.check (F109*r) S109) = true := by decide +kernel
private theorem sBound109 : T109 < (S109+1)^2 := by decide +kernel
private theorem matches109 : (certs109.map Prod.fst) = cores (exps109.map Prod.fst) := by decide +kernel
private theorem T_eq_109 : divProd 109 = T109 := by decide +kernel
private theorem fact_109_checked : F109*T109 = factorial 109 := by
  change F109*T109 = factFrom 1 0 (100+9)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_109 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 109) : factorial 109/Q+1 ≠ y^2 := by
  rw [T_eq_109] at hd
  exact exclude exps109 certs109 fact_109_checked (by decide +kernel) (by decide +kernel)
    sBound109 matches109 check109 hQ hd
private noncomputable def F110 : Nat := 0x1cbe8003e4bc3152de2037257ac211d0a23a063fe7bb26f5a829fb2529bf3cb1834e9a4e8a6b4b6d0e578cd8c923786dfb7fa38854f6159c1baee0000000000000000000000000
private noncomputable def T110 : Nat := 146410000
private noncomputable def S110 : Nat := 12100
private noncomputable def exps110 : List (Nat × Nat) := [(2, 4), (5, 4), (11, 4)]
private noncomputable def certs110 : List (Nat × Gap) := [(1,⟨rootShift (F110*1) 0x2fbfc5cd6b79e7f7dfa65 283 2, 1042, 8921, 1099, 9409⟩), (11,⟨rootShift (F110*11) 0x39966cadeec385b29acd7 285 2, 4703, 5051, 8933, 9594⟩), (5,⟨rootShift (F110*5) 0x2ab5464f626b7aa34ad28 284 2, 3744, 4931, 6731, 8865⟩), (55,⟨rootShift (F110*55) 0x3382067dfe417cfbc6a67 286 2, 3944, 4745, 6401, 7701⟩), (2,⟨rootShift (F110*2) 0x21c383360ec4464ceffda 283 2, 2907, 6760, 4213, 9797⟩), (22,⟨rootShift (F110*22) 0x28b877e626de0fa37b509 285 2, 3219, 9908, 1244, 3829⟩), (10,⟨rootShift (F110*10) 0x3c65fc3beeba9df6256b2 285 2, 5005, 5716, 9116, 10411⟩), (110,⟨rootShift (F110*110) 0x246bed8e101361216137e 286 2, 7635, 7952, 6503, 6773⟩)]
private theorem check110 : (certs110.all fun (r,w) => w.check (F110*r) S110) = true := by decide +kernel
private theorem sBound110 : T110 < (S110+1)^2 := by decide +kernel
private theorem matches110 : (certs110.map Prod.fst) = cores (exps110.map Prod.fst) := by decide +kernel
private theorem T_eq_110 : divProd 110 = T110 := by decide +kernel
private theorem fact_110_checked : F110*T110 = factorial 110 := by
  change F110*T110 = factFrom 1 0 (100+10)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_110 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 110) : factorial 110/Q+1 ≠ y^2 := by
  rw [T_eq_110] at hd
  exact exclude exps110 certs110 fact_110_checked (by decide +kernel) (by decide +kernel)
    sBound110 matches110 check110 hQ hd
private noncomputable def F111 : Nat := 0x24284b4bf27b98cdaba272cb220ac46d7981670e0f702dce43ade08ba3618e5fe9e2e7c2ee37baf6640e09b809e06c86711646e32e8dbd0b9af57663200000000000000000000000000
private noncomputable def T111 : Nat := 12321
private noncomputable def S111 : Nat := 111
private noncomputable def exps111 : List (Nat × Nat) := [(3, 2), (37, 2)]
private noncomputable def certs111 : List (Nat × Gap) := [(1,⟨rootShift (F111*1) 0xaa4b777b0d0d74034c436 293 2, 23, 63, 19, 52⟩), (37,⟨rootShift (F111*37) 0x1bff0cf2d1316d81426ca2 296 2, 75, 86, 41, 47⟩), (3,⟨rootShift (F111*3) 0xc4a3b57a1490a43f12cf6 294 2, 84, 103, 31, 38⟩), (111,⟨rootShift (F111*111) 0x1029e6097382614fc2f2fd 296 2, 32, 101, 13, 41⟩)]
private theorem check111 : (certs111.all fun (r,w) => w.check (F111*r) S111) = true := by decide +kernel
private theorem sBound111 : T111 < (S111+1)^2 := by decide +kernel
private theorem matches111 : (certs111.map Prod.fst) = cores (exps111.map Prod.fst) := by decide +kernel
private theorem T_eq_111 : divProd 111 = T111 := by decide +kernel
private theorem fact_111_checked : F111*T111 = factorial 111 := by
  change F111*T111 = factFrom 1 0 (100+11)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_111 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 111) : factorial 111/Q+1 ≠ y^2 := by
  rw [T_eq_111] at hd
  exact exclude exps111 certs111 fact_111_checked (by decide +kernel) (by decide +kernel)
    sBound111 matches111 check111 hQ hd
private noncomputable def F112 : Nat := 0xb98bb55bd4396cc84f7eee1340a80f565a4d1698704696d35ae07eae49d1f7d37481686db1391184964987b45c0d76cc585d193dbc5b3d0bc984167b20000000000000000000000
private noncomputable def T112 : Nat := 17623416832
private noncomputable def S112 : Nat := 132753
private noncomputable def exps112 : List (Nat × Nat) := [(2, 20), (7, 5)]
private noncomputable def certs112 : List (Nat × Gap) := [(1,⟨rootShift (F112*1) 0x25966c3ee85bc31eb5bbd 286 2, 6872, 7185, 122225, 127792⟩), (7,⟨rootShift (F112*7) 0x71a778c85652871c4321f 288 2, 34232, 56717, 53197, 88139⟩), (2,⟨rootShift (F112*2) 0x6a50525e56aeffe19c063 287 2, 51281, 70682, 58682, 80883⟩), (14,⟨rootShift (F112*14) 0x505d9afc931b8d00678d6 288 2, 8566, 102821, 6203, 74457⟩)]
private theorem check112 : (certs112.all fun (r,w) => w.check (F112*r) S112) = true := by decide +kernel
private theorem sBound112 : T112 < (S112+1)^2 := by decide +kernel
private theorem matches112 : (certs112.map Prod.fst) = cores (exps112.map Prod.fst) := by decide +kernel
private theorem T_eq_112 : divProd 112 = T112 := by decide +kernel
private theorem fact_112_checked : F112*T112 = factorial 112 := by
  change F112*T112 = factFrom 1 0 (100+12)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_112 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 112) : factorial 112/Q+1 ≠ y^2 := by
  rw [T_eq_112] at hd
  exact exclude exps112 certs112 fact_112_checked (by decide +kernel) (by decide +kernel)
    sBound112 matches112 check112 hQ hd
private noncomputable def F113 : Nat := 0x2f95832f9fca0614d2db164031f9d986ee427b0671f32a580df3489ce47077e55b85dbeef98e19ad17a6b56c520777f261bd482424190a04d0dafedfed71e000000000000000000000000000
private noncomputable def T113 : Nat := 113
private noncomputable def S113 : Nat := 10
private noncomputable def exps113 : List (Nat × Nat) := [(113, 1)]
private noncomputable def certs113 : List (Nat × Gap) := [(1,⟨rootShift (F113*1) 0x4a391fdba6168c7af25f51 303 2, 1, 8, 1, 7⟩), (113,⟨rootShift (F113*113) 0xdf6f36b68eb37872d2e678 307 2, 5, 8, 2, 3⟩)]
private theorem check113 : (certs113.all fun (r,w) => w.check (F113*r) S113) = true := by decide +kernel
private theorem sBound113 : T113 < (S113+1)^2 := by decide +kernel
private theorem matches113 : (certs113.map Prod.fst) = cores (exps113.map Prod.fst) := by decide +kernel
private theorem T_eq_113 : divProd 113 = T113 := by decide +kernel
private theorem fact_113_checked : F113*T113 = factorial 113 := by
  change F113*T113 = factFrom 1 0 (100+13)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_113 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 113) : factorial 113/Q+1 ≠ y^2 := by
  rw [T_eq_113] at hd
  exact exclude exps113 certs113 fact_113_checked (by decide +kernel) (by decide +kernel)
    sBound113 matches113 check113 hQ hd
private noncomputable def F114 : Nat := 0xedd9de3c628642274d9ee631b13a39403c38108c4de55c12c4a37d33f6399509664bb40db129f58ae086c9958b44d2af59cfc35fba770a83430210611c00000000000000000000000000
private noncomputable def T114 : Nat := 168896016
private noncomputable def S114 : Nat := 12996
private noncomputable def exps114 : List (Nat × Nat) := [(2, 4), (3, 4), (19, 4)]
private noncomputable def certs114 : List (Nat × Gap) := [(1,⟨rootShift (F114*1) 0x109965db479223d601356e 296 2, 2213, 2466, 10339, 11521⟩), (19,⟨rootShift (F114*19) 0x3cee0f49d056efed129826 299 2, 4864, 8119, 5127, 8558⟩), (3,⟨rootShift (F114*3) 0x132ac8323d134130666c0c 297 2, 3222, 6545, 6125, 12442⟩), (57,⟨rootShift (F114*57) 0x232d8b4227f7743733bdd6 299 2, 757, 4335, 2143, 12272⟩), (2,⟨rootShift (F114*2) 0x17798e5d36f301b5eb91da 297 2, 3329, 3789, 8185, 9316⟩), (38,⟨rootShift (F114*38) 0x2b157e69c4dd50b1f09648 299 2, 10145, 11159, 8114, 8925⟩), (6,⟨rootShift (F114*6) 0x1b1b3cd84c74cd718da379 298 2, 503, 9881, 281, 5520⟩), (114,⟨rootShift (F114*114) 0x31bfc32ea5c5f5d190f550 300 2, 2767, 12299, 1007, 4476⟩)]
private theorem check114 : (certs114.all fun (r,w) => w.check (F114*r) S114) = true := by decide +kernel
private theorem sBound114 : T114 < (S114+1)^2 := by decide +kernel
private theorem matches114 : (certs114.map Prod.fst) = cores (exps114.map Prod.fst) := by decide +kernel
private theorem T_eq_114 : divProd 114 = T114 := by decide +kernel
private theorem fact_114_checked : F114*T114 = factorial 114 := by
  change F114*T114 = factFrom 1 0 (100+14)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_114 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 114) : factorial 114/Q+1 ≠ y^2 := by
  rw [T_eq_114] at hd
  exact exclude exps114 certs114 fact_114_checked (by decide +kernel) (by decide +kernel)
    sBound114 matches114 check114 hQ hd
private noncomputable def F115 : Nat := 0x14d23d3f0c297ea9375319a6362569c6306dc0298cf4da82cede932a13bfc06d865363cd127310c3f73c68412770f003eb5be26faccdcef9a7b394fc622d2f4000000000000000000000000000
private noncomputable def T115 : Nat := 13225
private noncomputable def S115 : Nat := 115
private noncomputable def exps115 : List (Nat × Nat) := [(5, 2), (23, 2)]
private noncomputable def certs115 : List (Nat × Gap) := [(1,⟨rootShift (F115*1) 0xe0698a2a25de3b1a725b20 307 2, 23, 85, 13, 48⟩), (23,⟨rootShift (F115*23) 0xbb2c3a7aee2f89ac4d0a9a 309 2, 103, 108, 62, 65⟩), (5,⟨rootShift (F115*5) 0xc8b86e303603dcc3e3427e 308 2, 33, 80, 26, 63⟩), (115,⟨rootShift (F115*115) 0xa76993ddf1be6ff7390627 310 2, 45, 67, 43, 64⟩)]
private theorem check115 : (certs115.all fun (r,w) => w.check (F115*r) S115) = true := by decide +kernel
private theorem sBound115 : T115 < (S115+1)^2 := by decide +kernel
private theorem matches115 : (certs115.map Prod.fst) = cores (exps115.map Prod.fst) := by decide +kernel
private theorem T_eq_115 : divProd 115 = T115 := by decide +kernel
private theorem fact_115_checked : F115*T115 = factorial 115 := by
  change F115*T115 = factFrom 1 0 (100+15)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_115 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 115) : factorial 115/Q+1 ≠ y^2 := by
  rw [T_eq_115] at hd
  exact exclude exps115 certs115 fact_115_checked (by decide +kernel) (by decide +kernel)
    sBound115 matches115 check115 hQ hd
private noncomputable def F116 : Nat := 0x1476bc14a97606181e58a7e08fbcc7c980ae87b04b8b836e2f32fde11df3281a10bf5a1408ca9f255b9c2676facc20406d76ac6150c811877165e6f4c74d527400000000000000000000000000
private noncomputable def T116 : Nat := 1560896
private noncomputable def S116 : Nat := 1249
private noncomputable def exps116 : List (Nat × Nat) := [(2, 6), (29, 3)]
private noncomputable def certs116 : List (Nat × Gap) := [(1,⟨rootShift (F116*1) 0xe25d19d5ec51b199904a1c 307 2, 189, 304, 733, 1179⟩), (29,⟨rootShift (F116*29) 0xa82382f63f14e2c1cf1e9b 309 2, 124, 153, 945, 1166⟩), (2,⟨rootShift (F116*2) 0xa01033c4fc70dc86d8de73 307 2, 535, 702, 708, 929⟩), (58,⟨rootShift (F116*58) 0xedc8b7c3fde4618fb00719 310 2, 685, 1237, 103, 186⟩)]
private theorem check116 : (certs116.all fun (r,w) => w.check (F116*r) S116) = true := by decide +kernel
private theorem sBound116 : T116 < (S116+1)^2 := by decide +kernel
private theorem matches116 : (certs116.map Prod.fst) = cores (exps116.map Prod.fst) := by decide +kernel
private theorem T_eq_116 : divProd 116 = T116 := by decide +kernel
private theorem fact_116_checked : F116*T116 = factorial 116 := by
  change F116*T116 = factFrom 1 0 (100+16)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_116 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 116) : factorial 116/Q+1 ≠ y^2 := by
  rw [T_eq_116] at hd
  exact exclude exps116 certs116 fact_116_checked (by decide +kernel) (by decide +kernel)
    sBound116 matches116 check116 hQ hd
private noncomputable def F117 : Nat := 0x91d65b2d28ef4e28b69a99218efe134f178a82f1ebfff40e012203a028ddc0907733eeec51e0d1bbe531611dd6b24bb5b7d1181c841b2fab10e0ccf8921fc990000000000000000000000000000
private noncomputable def T117 : Nat := 1601613
private noncomputable def S117 : Nat := 1265
private noncomputable def exps117 : List (Nat × Nat) := [(3, 6), (13, 3)]
private noncomputable def certs117 : List (Nat × Gap) := [(1,⟨rootShift (F117*1) 0xa996938a063eff31d31ca9 310 2, 27, 77, 425, 1212⟩), (13,⟨rootShift (F117*13) 0x178484bc856dc18c0b9c0e1 312 2, 19, 46, 506, 1225⟩), (3,⟨rootShift (F117*3) 0x187a5ab580117d76ff096e3 311 2, 662, 1245, 243, 457⟩), (39,⟨rootShift (F117*39) 0x1b27e55d50ac700f4ec1d2c 313 2, 828, 1213, 157, 230⟩)]
private theorem check117 : (certs117.all fun (r,w) => w.check (F117*r) S117) = true := by decide +kernel
private theorem sBound117 : T117 < (S117+1)^2 := by decide +kernel
private theorem matches117 : (certs117.map Prod.fst) = cores (exps117.map Prod.fst) := by decide +kernel
private theorem T_eq_117 : divProd 117 = T117 := by decide +kernel
private theorem fact_117_checked : F117*T117 = factorial 117 := by
  change F117*T117 = factFrom 1 0 (100+17)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_117 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 117) : factorial 117/Q+1 ≠ y^2 := by
  rw [T_eq_117] at hd
  exact exclude exps117 certs117 fact_117_checked (by decide +kernel) (by decide +kernel)
    sBound117 matches117 check117 hQ hd
private noncomputable def F118 : Nat := 0x1e3438d3bcc99ac33b87df46d096b85bbbea7739c62fc0bf12beb0f29e5ac6352130c1072b3cb34e17605c84a39087fb32ff4e2977912ff0f6cde987cc26586ad5f8000000000000000000000000000
private noncomputable def T118 : Nat := 13924
private noncomputable def S118 : Nat := 118
private noncomputable def exps118 : List (Nat × Nat) := [(2, 2), (59, 2)]
private noncomputable def certs118 : List (Nat × Gap) := [(1,⟨rootShift (F118*1) 0x2e94b54553bf9cbc67193f3 317 2, 27, 97, 22, 79⟩), (59,⟨rootShift (F118*59) 0x61076fa80f5ef9999c32854 320 2, 66, 91, 37, 51⟩), (2,⟨rootShift (F118*2) 0x20f00abd7673cfae05229c4 317 2, 10, 21, 51, 107⟩), (118,⟨rootShift (F118*118) 0x449c223d53aaaf2e14bdca5 320 2, 50, 51, 101, 103⟩)]
private theorem check118 : (certs118.all fun (r,w) => w.check (F118*r) S118) = true := by decide +kernel
private theorem sBound118 : T118 < (S118+1)^2 := by decide +kernel
private theorem matches118 : (certs118.map Prod.fst) = cores (exps118.map Prod.fst) := by decide +kernel
private theorem T_eq_118 : divProd 118 = T118 := by decide +kernel
private theorem fact_118_checked : F118*T118 = factorial 118 := by
  change F118*T118 = factFrom 1 0 (100+18)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_118 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 118) : factorial 118/Q+1 ≠ y^2 := by
  rw [T_eq_118] at hd
  exact exclude exps118 certs118 fact_118_checked (by decide +kernel) (by decide +kernel)
    sBound118 matches118 check118 hQ hd
theorem band_109_119 {n Q y : Nat} (lo : 109 ≤ n) (hi : n < 119) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn109 : n=109
  · subst n; exact exclude_109 hQ hd
  by_cases hn110 : n=110
  · subst n; exact exclude_110 hQ hd
  by_cases hn111 : n=111
  · subst n; exact exclude_111 hQ hd
  by_cases hn112 : n=112
  · subst n; exact exclude_112 hQ hd
  by_cases hn113 : n=113
  · subst n; exact exclude_113 hQ hd
  by_cases hn114 : n=114
  · subst n; exact exclude_114 hQ hd
  by_cases hn115 : n=115
  · subst n; exact exclude_115 hQ hd
  by_cases hn116 : n=116
  · subst n; exact exclude_116 hQ hd
  by_cases hn117 : n=117
  · subst n; exact exclude_117 hQ hd
  by_cases hn118 : n=118
  · subst n; exact exclude_118 hQ hd
  omega

private noncomputable def F119 : Nat := 0xdce1ef2cb5d165ddf5804ac6f2301a44801dadd0fdc7b4a6cd6265263560fa2b42db6580421c2c2b7cb33f7a65290701768ed1a6a504f3920abc31bae7c6ac3ec5a20000000000000000000000000000
private noncomputable def T119 : Nat := 14161
private noncomputable def S119 : Nat := 119
private noncomputable def exps119 : List (Nat × Nat) := [(7, 2), (17, 2)]
private noncomputable def certs119 : List (Nat × Gap) := [(1,⟨rootShift (F119*1) 0x44e666a9e42e594eec44946 320 2, 10, 31, 31, 96⟩), (17,⟨rootShift (F119*17) 0x42d7c331792384a8fee5af1 322 2, 5, 41, 11, 90⟩), (7,⟨rootShift (F119*7) 0x682ac17c19a9d430f66ca9b 322 2, 25, 66, 36, 95⟩), (119,⟨rootShift (F119*119) 0xca1d1b357cbd3b999ca19d2 324 2, 76, 89, 41, 48⟩)]
private theorem check119 : (certs119.all fun (r,w) => w.check (F119*r) S119) = true := by decide +kernel
private theorem sBound119 : T119 < (S119+1)^2 := by decide +kernel
private theorem matches119 : (certs119.map Prod.fst) = cores (exps119.map Prod.fst) := by decide +kernel
private theorem T_eq_119 : divProd 119 = T119 := by decide +kernel
private theorem fact_119_checked : F119*T119 = factorial 119 := by
  change F119*T119 = factFrom 1 0 (100+19)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_119 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 119) : factorial 119/Q+1 ≠ y^2 := by
  rw [T_eq_119] at hd
  exact exclude exps119 certs119 fact_119_checked (by decide +kernel) (by decide +kernel)
    sBound119 matches119 check119 hQ hd
private noncomputable def F120 : Nat := 0x257e203ff15cfcd30f9aa338da01489784f8e384fc1f75ad03d32e269e3b8b011778d1a3ae9b303ad64b60b854f86890b1d2a3f16a56720065997503116bd1a6f00000000000000000000000
private noncomputable def T120 : Nat := 42998169600000000
private noncomputable def S120 : Nat := 207360000
private noncomputable def exps120 : List (Nat × Nat) := [(2, 24), (3, 8), (5, 8)]
private noncomputable def certs120 : List (Nat × Gap) := [(1,⟨rootShift (F120*1) 0x539e0eb31ceab605c27954 303 2, 43966330, 70246411, 93196521, 148903061⟩), (5,⟨rootShift (F120*5) 0x4aca28e93ed38f842b2477 304 2, 48993350, 176850767, 29207553, 105430189⟩), (3,⟨rootShift (F120*3) 0x608d9605efb93e08175507 304 2, 84577607, 180337395, 31387322, 66924427⟩), (15,⟨rootShift (F120*15) 0x565c14beff7667e110a2d6 305 2, 4620152, 41417801, 19529193, 175071346⟩), (2,⟨rootShift (F120*2) 0x7640bc99c0997160ce18d7 304 2, 106648324, 176931033, 46664089, 77416364⟩), (10,⟨rootShift (F120*10) 0x69c4c24542576eb2015dda 305 2, 50689278, 93391723, 93661363, 172565016⟩), (6,⟨rootShift (F120*6) 0x4445f9028a6fd5196115d4 304 2, 74669937, 172920437, 82342568, 190688695⟩), (30,⟨rootShift (F120*30) 0x7a218c4c9bdd738cd6b42f 306 2, 10198471, 16652261, 125477921, 204882780⟩)]
private theorem check120 : (certs120.all fun (r,w) => w.check (F120*r) S120) = true := by decide +kernel
private theorem sBound120 : T120 < (S120+1)^2 := by decide +kernel
private theorem matches120 : (certs120.map Prod.fst) = cores (exps120.map Prod.fst) := by decide +kernel
private theorem T_eq_120 : divProd 120 = T120 := by decide +kernel
private theorem fact_120_checked : F120*T120 = factorial 120 := by
  change F120*T120 = factFrom 1 0 (100+20)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_120 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 120) : factorial 120/Q+1 ≠ y^2 := by
  rw [T_eq_120] at hd
  exact exclude exps120 certs120 fact_120_checked (by decide +kernel) (by decide +kernel)
    sBound120 matches120 check120 hQ hd
private noncomputable def F121 : Nat := 0x208abf46c881944708efc14fe91f79c53f1713ba4b1fdda2e7faacff8decf2cb4e71c9e180c33500a0547a1ab6d05554e851a23f97fca4b3b61fb39c8422f7aea066af2d00000000000000000000000000000
private noncomputable def T121 : Nat := 1331
private noncomputable def S121 : Nat := 36
private noncomputable def exps121 : List (Nat × Nat) := [(11, 3)]
private noncomputable def certs121 : List (Nat × Gap) := [(1,⟨rootShift (F121*1) 0x16702dbdad4a5989cb3e8f50 329 2, 15, 22, 13, 19⟩), (11,⟨rootShift (F121*11) 0x361f7af41fb9194b1ff7a2d5 331 2, 5, 17, 8, 27⟩)]
private theorem check121 : (certs121.all fun (r,w) => w.check (F121*r) S121) = true := by decide +kernel
private theorem sBound121 : T121 < (S121+1)^2 := by decide +kernel
private theorem matches121 : (certs121.map Prod.fst) = cores (exps121.map Prod.fst) := by decide +kernel
private theorem T_eq_121 : divProd 121 = T121 := by decide +kernel
private theorem fact_121_checked : F121*T121 = factorial 121 := by
  change F121*T121 = factFrom 1 0 (100+21)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_121 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 121) : factorial 121/Q+1 ≠ y^2 := by
  rw [T_eq_121] at hd
  exact exclude exps121 certs121 fact_121_checked (by decide +kernel) (by decide +kernel)
    sBound121 matches121 check121 hQ hd
private noncomputable def F122 : Nat := 0x16307160222924730f24879db38c69b83347ff6b3941ecc3eeb3f9e555e388b3488142b462af126f824e95e1b0d9dbc2286094cb9fe594804f33416be736cb3f125b001a180000000000000000000000000000
private noncomputable def T122 : Nat := 14884
private noncomputable def S122 : Nat := 122
private noncomputable def exps122 : List (Nat × Nat) := [(2, 2), (61, 2)]
private noncomputable def certs122 : List (Nat × Gap) := [(1,⟨rootShift (F122*1) 0x36589dd4fbd0fa075349d85b 331 2, 69, 121, 4, 7⟩), (61,⟨rootShift (F122*61) 0x37aa9fc4f0133c9a02085440 334 2, 0, 1, 1, 122⟩), (2,⟨rootShift (F122*2) 0x266db49b33e2b4345beff29e 331 2, 49, 96, 24, 47⟩), (122,⟨rootShift (F122*122) 0x275cb682ffcc6f7c7457020f 334 2, 23, 94, 12, 49⟩)]
private theorem check122 : (certs122.all fun (r,w) => w.check (F122*r) S122) = true := by decide +kernel
private theorem sBound122 : T122 < (S122+1)^2 := by decide +kernel
private theorem matches122 : (certs122.map Prod.fst) = cores (exps122.map Prod.fst) := by decide +kernel
private theorem T_eq_122 : divProd 122 = T122 := by decide +kernel
private theorem fact_122_checked : F122*T122 = factorial 122 := by
  change F122*T122 = factFrom 1 0 (100+22)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_122 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 122) : factorial 122/Q+1 ≠ y^2 := by
  rw [T_eq_122] at hd
  exact exclude exps122 certs122 fact_122_checked (by decide +kernel) (by decide +kernel)
    sBound122 matches122 check122 hQ hd
private noncomputable def F123 : Nat := 0xa7d13c5260042b1505c6bf103dcbed9b413d23264020e633fc2469c4e7c1afd972eca7d65693186fc42deb79787c2723f60e7a276587467f7a5fbe64a01eed61b1d8d2764200000000000000000000000000000
private noncomputable def T123 : Nat := 15129
private noncomputable def S123 : Nat := 123
private noncomputable def exps123 : List (Nat × Nat) := [(3, 2), (41, 2)]
private noncomputable def certs123 : List (Nat × Gap) := [(1,⟨rootShift (F123*1) 0x2785ed39796012e89f6742db 334 2, 2, 13, 19, 123⟩), (41,⟨rootShift (F123*41) 0x62c27985eaf9188300dcc26e 337 2, 73, 120, 14, 23⟩), (3,⟨rootShift (F123*3) 0x5b4659c8b9f8fcba70b75f35 335 2, 35, 61, 66, 115⟩), (123,⟨rootShift (F123*123) 0x7209afe8e23ccdb30b18dafb 338 2, 70, 113, 57, 92⟩)]
private theorem check123 : (certs123.all fun (r,w) => w.check (F123*r) S123) = true := by decide +kernel
private theorem sBound123 : T123 < (S123+1)^2 := by decide +kernel
private theorem matches123 : (certs123.map Prod.fst) = cores (exps123.map Prod.fst) := by decide +kernel
private theorem T_eq_123 : divProd 123 = T123 := by decide +kernel
private theorem fact_123_checked : F123*T123 = factorial 123 := by
  change F123*T123 = factFrom 1 0 (100+23)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_123 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 123) : factorial 123/Q+1 ≠ y^2 := by
  rw [T_eq_123] at hd
  exact exclude exps123 certs123 fact_123_checked (by decide +kernel) (by decide +kernel)
    sBound123 matches123 check123 hQ hd
private noncomputable def F124 : Nat := 0xa51f1b44ff67ff4d35956b1c9e0933a11a25a9760098c75558f967decb97aa82b14b7386b0ebf0009e3f5cfc7f5b63fb245e42e16713d643b941de591e8c2ecbd46f320b6f20000000000000000000000000000
private noncomputable def T124 : Nat := 1906624
private noncomputable def S124 : Nat := 1380
private noncomputable def exps124 : List (Nat × Nat) := [(2, 6), (31, 3)]
private noncomputable def certs124 : List (Nat × Gap) := [(1,⟨rootShift (F124*1) 0x27d82fac69b630335c0432bf 334 2, 167, 741, 151, 670⟩), (31,⟨rootShift (F124*31) 0x72801ed54091c3ec617c677e 337 2, 59, 82, 962, 1337⟩), (2,⟨rootShift (F124*2) 0x70b27bbfc696086c9911109f 335 2, 65, 1303, 22, 441⟩), (62,⟨rootShift (F124*62) 0x50f6cc941e88b8a0d17f8dc3 337 2, 44, 1053, 29, 694⟩)]
private theorem check124 : (certs124.all fun (r,w) => w.check (F124*r) S124) = true := by decide +kernel
private theorem sBound124 : T124 < (S124+1)^2 := by decide +kernel
private theorem matches124 : (certs124.map Prod.fst) = cores (exps124.map Prod.fst) := by decide +kernel
private theorem T_eq_124 : divProd 124 = T124 := by decide +kernel
private theorem fact_124_checked : F124*T124 = factorial 124 := by
  change F124*T124 = factFrom 1 0 (100+24)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_124 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 124) : factorial 124/Q+1 ≠ y^2 := by
  rw [T_eq_124] at hd
  exact exclude exps124 certs124 fact_124_checked (by decide +kernel) (by decide +kernel)
    sBound124 matches124 check124 hQ hd
private noncomputable def F125 : Nat := 0x266e45119acbb9ff590d9d2ce913dfa5750f3dd4a980bdf61708b81ffff6ecd2af882ec511ff43bd9da9b1feef50376865b8f0461ee685dcc62ee579cd4488d1c7a0e13fdf899800000000000000000000000000000
private noncomputable def T125 : Nat := 15625
private noncomputable def S125 : Nat := 125
private noncomputable def exps125 : List (Nat × Nat) := [(5, 6)]
private noncomputable def certs125 : List (Nat × Gap) := [(1,⟨rootShift (F125*1) 0xa52e6215aa61a3afe405e3c9 341 2, 21, 116, 2, 11⟩), (5,⟨rootShift (F125*5) 0x93be1744b66980eef166b717 342 2, 41, 84, 21, 43⟩)]
private theorem check125 : (certs125.all fun (r,w) => w.check (F125*r) S125) = true := by decide +kernel
private theorem sBound125 : T125 < (S125+1)^2 := by decide +kernel
private theorem matches125 : (certs125.map Prod.fst) = cores (exps125.map Prod.fst) := by decide +kernel
private theorem T_eq_125 : divProd 125 = T125 := by decide +kernel
private theorem fact_125_checked : F125*T125 = factorial 125 := by
  change F125*T125 = factFrom 1 0 (100+25)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_125 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 125) : factorial 125/Q+1 ≠ y^2 := by
  rw [T_eq_125] at hd
  exact exclude exps125 certs125 fact_125_checked (by decide +kernel) (by decide +kernel)
    sBound125 matches125 check125 hQ hd
private noncomputable def F126 : Nat := 0x13d39545847a8359a2d0af64e56ad4724c9a863f380147413e1f57bcd3e3ca2fc1d677bafdb9871c08a8585ba794a866c957e7b3bb0a60d686c96acd2cb5f6acfd44bb41d40000000000000000000000000000
private noncomputable def T126 : Nat := 4001504141376
private noncomputable def S126 : Nat := 2000376
private noncomputable def exps126 : List (Nat × Nat) := [(2, 6), (3, 12), (7, 6)]
private noncomputable def certs126 : List (Nat × Gap) := [(1,⟨rootShift (F126*1) 0x397e46a729672c2a70a84165 331 2, 1609067, 1721595, 623176, 666757⟩), (7,⟨rootShift (F126*7) 0x2b75f889f3552691fd301e65 332 2, 1621063, 1816156, 200110, 224193⟩), (3,⟨rootShift (F126*3) 0x213199c12b7361847b7ff09c 331 2, 98511, 461243, 395702, 1852735⟩), (21,⟨rootShift (F126*21) 0x322f2a1f0b903fcbca379265 333 2, 60799, 1843995, 7138, 216491⟩), (2,⟨rootShift (F126*2) 0x28a7648bd4391c3dc9d4e232 331 2, 3313, 22948, 287263, 1989771⟩), (14,⟨rootShift (F126*14) 0x3d767fb67213ee56c490e12a 333 2, 97924, 521069, 344445, 1832846⟩), (6,⟨rootShift (F126*6) 0x2ef16c0999eea82641e97781 332 2, 293837, 1838364, 27546, 172339⟩), (42,⟨rootShift (F126*42) 0x237c51319105801866efc941 333 2, 1206226, 1208987, 1355639, 1358742⟩)]
private theorem check126 : (certs126.all fun (r,w) => w.check (F126*r) S126) = true := by decide +kernel
private theorem sBound126 : T126 < (S126+1)^2 := by decide +kernel
private theorem matches126 : (certs126.map Prod.fst) = cores (exps126.map Prod.fst) := by decide +kernel
private theorem T_eq_126 : divProd 126 = T126 := by decide +kernel
private theorem fact_126_checked : F126*T126 = factorial 126 := by
  change F126*T126 = factFrom 1 0 (100+26)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_126 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 126) : factorial 126/Q+1 ≠ y^2 := by
  rw [T_eq_126] at hd
  exact exclude exps126 certs126 fact_126_checked (by decide +kernel) (by decide +kernel)
    sBound126 matches126 check126 hQ hd
private noncomputable def F127 : Nat := 0x4827cea24817c44ba54cb37409abb22aa477423e2bd161f93efa9d0b05caf620a8f58396fe74ba48cfd853bbe7c4a74ddce8117119a59f8275e19e1636a62e96060ca75697a4d3d0f5000000000000000000000000000000
private noncomputable def T127 : Nat := 127
private noncomputable def S127 : Nat := 11
private noncomputable def exps127 : List (Nat × Nat) := [(127, 1)]
private noncomputable def certs127 : List (Nat × Gap) := [(1,⟨rootShift (F127*1) 0x788ca8fdb1d248c50b14a9a3e 352 2, 1, 8, 1, 7⟩), (127,⟨rootShift (F127*127) 0xab270d5ee63c5cfbec0dc3513 355 2, 3, 4, 7, 9⟩)]
private theorem check127 : (certs127.all fun (r,w) => w.check (F127*r) S127) = true := by decide +kernel
private theorem sBound127 : T127 < (S127+1)^2 := by decide +kernel
private theorem matches127 : (certs127.map Prod.fst) = cores (exps127.map Prod.fst) := by decide +kernel
private theorem T_eq_127 : divProd 127 = T127 := by decide +kernel
private theorem fact_127_checked : F127*T127 = factorial 127 := by
  change F127*T127 = factFrom 1 0 (100+27)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_127 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 127) : factorial 127/Q+1 ≠ y^2 := by
  rw [T_eq_127] at hd
  exact exclude exps127 certs127 fact_127_checked (by decide +kernel) (by decide +kernel)
    sBound127 matches127 check127 hQ hd
private noncomputable def F128 : Nat := 0x11e5dfc140e1e530c3808683486616b193cb94ee6bde6fcd531f29f43befd80d19e8e623f41df4350f8e28c51bfd477fd04b90538ddc9510dc3d76b6828e388e36802381fa9d628a54c58000000000000000000000000
private noncomputable def T128 : Nat := 268435456
private noncomputable def S128 : Nat := 16384
private noncomputable def exps128 : List (Nat × Nat) := [(2, 28)]
private noncomputable def certs128 : List (Nat × Gap) := [(1,⟨rootShift (F128*1) 0x1e417aea47f2ac0d57e2fa7ff 345 2, 655, 1006, 10271, 15775⟩), (2,⟨rootShift (F128*2) 0x1564e1abdcc78b9f7d81b86a2 345 2, 485, 1033, 7352, 15659⟩)]
private theorem check128 : (certs128.all fun (r,w) => w.check (F128*r) S128) = true := by decide +kernel
private theorem sBound128 : T128 < (S128+1)^2 := by decide +kernel
private theorem matches128 : (certs128.map Prod.fst) = cores (exps128.map Prod.fst) := by decide +kernel
private theorem T_eq_128 : divProd 128 = T128 := by decide +kernel
private theorem fact_128_checked : F128*T128 = factorial 128 := by
  change F128*T128 = factFrom 1 0 (100+28)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_128 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 128) : factorial 128/Q+1 ≠ y^2 := by
  rw [T_eq_128] at hd
  exact exclude exps128 certs128 fact_128_checked (by decide +kernel) (by decide +kernel)
    sBound128 matches128 check128 hQ hd
theorem band_119_129 {n Q y : Nat} (lo : 119 ≤ n) (hi : n < 129) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn119 : n=119
  · subst n; exact exclude_119 hQ hd
  by_cases hn120 : n=120
  · subst n; exact exclude_120 hQ hd
  by_cases hn121 : n=121
  · subst n; exact exclude_121 hQ hd
  by_cases hn122 : n=122
  · subst n; exact exclude_122 hQ hd
  by_cases hn123 : n=123
  · subst n; exact exclude_123 hQ hd
  by_cases hn124 : n=124
  · subst n; exact exclude_124 hQ hd
  by_cases hn125 : n=125
  · subst n; exact exclude_125 hQ hd
  by_cases hn126 : n=126
  · subst n; exact exclude_126 hQ hd
  by_cases hn127 : n=127
  · subst n; exact exclude_127 hQ hd
  by_cases hn128 : n=128
  · subst n; exact exclude_128 hQ hd
  omega

theorem band_9_129 {n Q y : Nat} (lo : 9 ≤ n) (hi : n < 129) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop19 : n<19
  · exact band_9_19 (by omega) stop19 hQ hd
  by_cases stop29 : n<29
  · exact band_19_29 (by omega) stop29 hQ hd
  by_cases stop39 : n<39
  · exact band_29_39 (by omega) stop39 hQ hd
  by_cases stop49 : n<49
  · exact band_39_49 (by omega) stop49 hQ hd
  by_cases stop59 : n<59
  · exact band_49_59 (by omega) stop59 hQ hd
  by_cases stop69 : n<69
  · exact band_59_69 (by omega) stop69 hQ hd
  by_cases stop79 : n<79
  · exact band_69_79 (by omega) stop79 hQ hd
  by_cases stop89 : n<89
  · exact band_79_89 (by omega) stop89 hQ hd
  by_cases stop99 : n<99
  · exact band_89_99 (by omega) stop99 hQ hd
  by_cases stop109 : n<109
  · exact band_99_109 (by omega) stop109 hQ hd
  by_cases stop119 : n<119
  · exact band_109_119 (by omega) stop119 hQ hd
  exact band_119_129 (by omega) hi hQ hd
end KihelFarey
