module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F29 : Nat := 0x3d925ba47ad2cd59dae000000
private def T29 : Nat := 29
private def S29 : Nat := 5
private def exps29 : List (Nat × Nat) := [(29, 1)]
private def certs29 : List (Nat × Gap) := [(1,⟨rootFrom (F29*1) (4212699536 <<< 17) 16, 2, 5, 1, 2⟩), (29,⟨rootFrom (F29*29) (2835760161 <<< 20) 16, 3, 5, 2, 3⟩)]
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
#print axioms exclude_29
private def F30 : Nat := 0x10ee108d1a43377a5400000
private def T30 : Nat := 810000
private def S30 : Nat := 900
private def exps30 : List (Nat × Nat) := [(2, 4), (3, 4), (5, 4)]
private def certs30 : List (Nat × Gap) := [(1,⟨rootFrom (F30*1) (2209009505 <<< 13) 16, 755, 899, 194, 231⟩), (5,⟨rootFrom (F30*5) (2469747708 <<< 14) 16, 37, 324, 78, 683⟩), (3,⟨rootFrom (F30*3) (3826116696 <<< 13) 16, 357, 605, 488, 827⟩), (15,⟨rootFrom (F30*15) (4277728511 <<< 14) 16, 203, 276, 495, 673⟩), (2,⟨rootFrom (F30*2) (3124011201 <<< 13) 16, 201, 446, 233, 517⟩), (10,⟨rootFrom (F30*10) (3492750703 <<< 14) 16, 9, 598, 7, 465⟩), (6,⟨rootFrom (F30*6) (2705473061 <<< 14) 16, 237, 778, 46, 151⟩), (30,⟨rootFrom (F30*30) (3024810838 <<< 15) 16, 333, 484, 580, 843⟩)]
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
#print axioms exclude_30
private def F31 : Nat := 0xd13f6370f96865df5dd54000000
private def T31 : Nat := 31
private def S31 : Nat := 5
private def exps31 : List (Nat × Nat) := [(31, 1)]
private def certs31 : List (Nat × Gap) := [(1,⟨rootFrom (F31*1) (3883024519 <<< 22) 16, 4, 5, 1, 1⟩), (31,⟨rootFrom (F31*31) (2702470693 <<< 25) 16, 1, 4, 1, 3⟩)]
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
#print axioms exclude_31
private def F32 : Nat := 0x655ab42ab8ce915831734b0000
private def T32 : Nat := 32768
private def S32 : Nat := 181
private def exps32 : List (Nat × Nat) := [(2, 15)]
private def certs32 : List (Nat × Gap) := [(1,⟨rootFrom (F32*1) (2702470693 <<< 20) 16, 54, 59, 119, 130⟩), (2,⟨rootFrom (F32*2) (3821870705 <<< 20) 16, 107, 138, 38, 49⟩)]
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
#print axioms exclude_32
private def F33 : Nat := 0x18921c29631acde6d5af580000000
private def T33 : Nat := 1089
private def S33 : Nat := 33
private def exps33 : List (Nat × Nat) := [(3, 2), (11, 2)]
private def certs33 : List (Nat × Gap) := [(1,⟨rootFrom (F33*1) (2661209175 <<< 25) 16, 20, 29, 9, 13⟩), (11,⟨rootFrom (F33*11) (2206558081 <<< 27) 16, 6, 19, 7, 22⟩), (3,⟨rootFrom (F33*3) (2304674750 <<< 26) 16, 22, 27, 9, 11⟩), (33,⟨rootFrom (F33*33) (3821870705 <<< 27) 16, 1, 4, 8, 31⟩)]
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
#print axioms exclude_33
private def F34 : Nat := 0x312fc86006dcb779dbc33ec0000000
private def T34 : Nat := 1156
private def S34 : Nat := 34
private def exps34 : List (Nat × Nat) := [(2, 2), (17, 2)]
private def certs34 : List (Nat × Gap) := [(1,⟨rootFrom (F34*1) (3765247268 <<< 27) 16, 21, 32, 2, 3⟩), (17,⟨rootFrom (F34*17) (3881128048 <<< 29) 16, 6, 23, 5, 19⟩), (2,⟨rootFrom (F34*2) (2662431876 <<< 28) 16, 5, 11, 11, 24⟩), (34,⟨rootFrom (F34*34) (2744371962 <<< 30) 16, 26, 31, 21, 25⟩)]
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
#print axioms exclude_34
private def F35 : Nat := 0x6589098465efd9d5269136900000000
private def T35 : Nat := 1225
private def S35 : Nat := 35
private def exps35 : List (Nat × Nat) := [(5, 2), (7, 2)]
private def certs35 : List (Nat × Gap) := [(1,⟨rootFrom (F35*1) (2704882537 <<< 30) 16, 6, 13, 13, 28⟩), (7,⟨rootFrom (F35*7) (3578223259 <<< 31) 16, 17, 35, 1, 2⟩), (5,⟨rootFrom (F35*5) (3024150611 <<< 31) 16, 5, 29, 4, 23⟩), (35,⟨rootFrom (F35*35) (4000575222 <<< 32) 16, 11, 34, 1, 3⟩)]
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
#print axioms exclude_35
private def F36 : Nat := 0x71bedb7d069f21721e902e6000000
private def T36 : Nat := 10077696
private def S36 : Nat := 3174
private def exps36 : List (Nat × Nat) := [(2, 9), (3, 9)]
private def certs36 : List (Nat × Gap) := [(1,⟨rootFrom (F36*1) (2862905815 <<< 26) 16, 1129, 2854, 233, 589⟩), (3,⟨rootFrom (F36*3) (2479349164 <<< 27) 16, 296, 2927, 287, 2838⟩), (2,⟨rootFrom (F36*2) (4048760231 <<< 26) 16, 1310, 3009, 229, 526⟩), (6,⟨rootFrom (F36*6) (3506329214 <<< 27) 16, 1561, 3144, 71, 143⟩)]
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
#print axioms exclude_36
private def F37 : Nat := 0x44530acb7ba83a111287cf3b3e400000000
private def T37 : Nat := 37
private def S37 : Nat := 6
private def exps37 : List (Nat × Nat) := [(37, 1)]
private def certs37 : List (Nat × Gap) := [(1,⟨rootFrom (F37*1) (2218848956 <<< 38) 16, 2, 5, 1, 2⟩), (37,⟨rootFrom (F37*37) (3374182822 <<< 40) 16, 2, 3, 3, 4⟩)]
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
#print axioms exclude_37
private def F38 : Nat := 0x4286c067cffb60f5acfd7fac35e00000000
private def T38 : Nat := 1444
private def S38 : Nat := 38
private def exps38 : List (Nat × Nat) := [(2, 2), (19, 2)]
private def certs38 : List (Nat × Gap) := [(1,⟨rootFrom (F38*1) (2189458930 <<< 38) 16, 5, 37, 3, 22⟩), (19,⟨rootFrom (F38*19) (2385907555 <<< 40) 16, 13, 20, 15, 23⟩), (2,⟨rootFrom (F38*2) (3096362513 <<< 38) 16, 2, 37, 1, 18⟩), (38,⟨rootFrom (F38*38) (3374182822 <<< 40) 16, 26, 35, 3, 4⟩)]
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
#print axioms exclude_38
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
end KihelFarey
