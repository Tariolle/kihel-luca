module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F11 : Nat := 0x375f00
private def T11 : Nat := 11
private def S11 : Nat := 3
private def exps11 : List (Nat × Nat) := [(11, 1)]
private def certs11 : List (Nat × Gap) := [(1,⟨rootFrom (F11*1) (1905 <<< 0) 16, 2, 3, 1, 1⟩), (11,⟨rootFrom (F11*11) (6318 <<< 0) 16, 2, 3, 1, 1⟩)]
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
#print axioms exclude_11
private def F13 : Nat := 0x1c8cfc00
private def T13 : Nat := 13
private def S13 : Nat := 3
private def exps13 : List (Nat × Nat) := [(13, 1)]
private def certs13 : List (Nat × Gap) := [(1,⟨rootFrom (F13*1) (21887 <<< 0) 16, 0, 1, 1, 3⟩), (13,⟨rootFrom (F13*13) (78912 <<< 0) 16, 1, 3, 1, 2⟩)]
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
#print axioms exclude_13
private def F14 : Nat := 0x1a82ea00
private def T14 : Nat := 196
private def S14 : Nat := 14
private def exps14 : List (Nat × Nat) := [(2, 2), (7, 2)]
private def certs14 : List (Nat × Gap) := [(1,⟨rootFrom (F14*1) (21090 <<< 0) 16, 13, 14, 1, 1⟩), (7,⟨rootFrom (F14*7) (55799 <<< 0) 16, 5, 6, 11, 13⟩), (2,⟨rootFrom (F14*2) (29826 <<< 0) 16, 8, 11, 3, 4⟩), (14,⟨rootFrom (F14*14) (78912 <<< 0) 16, 6, 13, 1, 2⟩)]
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
#print axioms exclude_14
private def F15 : Nat := 0x15a6a5800
private def T15 : Nat := 225
private def S15 : Nat := 15
private def exps15 : List (Nat × Nat) := [(3, 2), (5, 2)]
private def certs15 : List (Nat × Gap) := [(1,⟨rootFrom (F15*1) (76236 <<< 0) 16, 5, 7, 8, 11⟩), (5,⟨rootFrom (F15*5) (170469 <<< 0) 16, 4, 15, 3, 11⟩), (3,⟨rootFrom (F15*3) (132045 <<< 0) 16, 1, 7, 2, 13⟩), (15,⟨rootFrom (F15*15) (295260 <<< 0) 16, 7, 10, 5, 7⟩)]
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
#print axioms exclude_15
private def F16 : Nat := 0x4c1dddd60
private def T16 : Nat := 1024
private def S16 : Nat := 32
private def exps16 : List (Nat × Nat) := [(2, 10)]
private def certs16 : List (Nat × Gap) := [(1,⟨rootFrom (F16*1) (142942 <<< 0) 16, 31, 32, 1, 1⟩), (2,⟨rootFrom (F16*2) (202151 <<< 0) 16, 15, 31, 1, 2⟩)]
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
#print axioms exclude_16
private def F17 : Nat := 0x130777758000
private def T17 : Nat := 17
private def S17 : Nat := 4
private def exps17 : List (Nat × Nat) := [(17, 1)]
private def certs17 : List (Nat × Gap) := [(1,⟨rootFrom (F17*1) (4574144 <<< 0) 16, 1, 2, 2, 3⟩), (17,⟨rootFrom (F17*17) (18859678 <<< 0) 16, 1, 4, 1, 3⟩)]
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
#print axioms exclude_17
private def F18 : Nat := 0xff9a056000
private def T18 : Nat := 5832
private def S18 : Nat := 76
private def exps18 : List (Nat × Nat) := [(2, 3), (3, 6)]
private def certs18 : List (Nat × Gap) := [(1,⟨rootFrom (F18*1) (1047760 <<< 0) 16, 17, 20, 57, 67⟩), (3,⟨rootFrom (F18*3) (1814774 <<< 0) 16, 5, 17, 18, 61⟩), (2,⟨rootFrom (F18*2) (1481757 <<< 0) 16, 11, 58, 4, 21⟩), (6,⟨rootFrom (F18*6) (2566478 <<< 0) 16, 0, 1, 1, 76⟩)]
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
#print axioms exclude_18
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
end KihelFarey
