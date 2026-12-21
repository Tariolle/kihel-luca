module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F49 : Nat := 0x11a858450d3e1eea09a456536cc86b4f77418fc400000000000
private def T49 : Nat := 343
private def S49 : Nat := 18
private def exps49 : List (Nat × Nat) := [(7, 3)]
private def certs49 : List (Nat × Gap) := [(1,⟨rootFrom (F49*1) (2255982224 <<< 69) 16, 3, 10, 4, 13⟩), (7,⟨rootFrom (F49*7) (2984383963 <<< 70) 16, 8, 17, 1, 2⟩)]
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
#print axioms exclude_49
private def F50 : Nat := 0x26c30f97fdf0d0c3e8eddf7fd6a2405ae290bd700000000000
private def T50 : Nat := 125000
private def S50 : Nat := 353
private def exps50 : List (Nat × Nat) := [(2, 3), (5, 6)]
private def certs50 : List (Nat × Gap) := [(1,⟨rootFrom (F50*1) (3342510039 <<< 67) 16, 1, 155, 2, 309⟩), (5,⟨rootFrom (F50*5) (3737039831 <<< 68) 16, 141, 353, 2, 5⟩), (2,⟨rootFrom (F50*2) (2363511515 <<< 68) 16, 17, 172, 26, 263⟩), (10,⟨rootFrom (F50*10) (2642486206 <<< 69) 16, 30, 193, 37, 238⟩)]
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
#print axioms exclude_50
private def F51 : Nat := 0x1731ccbba5470d14219b47d39fb7bc55211537c9a800000000000
private def T51 : Nat := 2601
private def S51 : Nat := 51
private def exps51 : List (Nat × Nat) := [(3, 2), (17, 2)]
private def certs51 : List (Nat × Gap) := [(1,⟨rootFrom (F51*1) (2585607893 <<< 73) 16, 2, 5, 19, 47⟩), (17,⟨rootFrom (F51*17) (2665183612 <<< 75) 16, 8, 13, 29, 47⟩), (3,⟨rootFrom (F51*3) (2239202119 <<< 74) 16, 4, 33, 5, 41⟩), (51,⟨rootFrom (F51*51) (2308116714 <<< 76) 16, 27, 38, 32, 45⟩)]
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
#print axioms exclude_51
private def F52 : Nat := 0x164f9e66dd5f53ae58c0a1c6ec795a2d271cd5f25a80000000000
private def T52 : Nat := 140608
private def S52 : Nat := 374
private def exps52 : List (Nat × Nat) := [(2, 6), (13, 3)]
private def certs52 : List (Nat × Gap) := [(1,⟨rootFrom (F52*1) (2535884664 <<< 73) 16, 53, 328, 16, 99⟩), (13,⟨rootFrom (F52*13) (2285815546 <<< 75) 16, 18, 155, 41, 353⟩), (2,⟨rootFrom (F52*2) (3586282484 <<< 73) 16, 289, 307, 273, 290⟩), (26,⟨rootFrom (F52*26) (3232631346 <<< 75) 16, 83, 251, 42, 127⟩)]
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
#print axioms exclude_52
private def F53 : Nat := 0x2fde529a3274c649cfeb4b180adb5cb9602a9e0638ab2000000000000
private def T53 : Nat := 53
private def S53 : Nat := 7
private def exps53 : List (Nat × Nat) := [(53, 1)]
private def certs53 : List (Nat × Gap) := [(1,⟨rootFrom (F53*1) (3714450262 <<< 81) 16, 0, 1, 1, 7⟩), (53,⟨rootFrom (F53*53) (3380200761 <<< 84) 16, 1, 2, 4, 7⟩)]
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
#print axioms exclude_53
private def F54 : Nat := 0x41fe71201fb003778a6abe1f8f320a2e3f5c815ddbc00000000000
private def T54 : Nat := 8503056
private def S54 : Nat := 2916
private def exps54 : List (Nat × Nat) := [(2, 4), (3, 12)]
private def certs54 : List (Nat × Gap) := [(1,⟨rootFrom (F54*1) (2180679399 <<< 76) 16, 304, 1985, 321, 2096⟩), (3,⟨rootFrom (F54*3) (3777047514 <<< 76) 16, 953, 2739, 135, 388⟩), (2,⟨rootFrom (F54*2) (3083946381 <<< 76) 16, 1164, 1169, 2561, 2572⟩), (6,⟨rootFrom (F54*6) (2670775910 <<< 77) 16, 630, 949, 1339, 2017⟩)]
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
#print axioms exclude_54
private def F55 : Nat := 0x9bae663eccd30e326276d68d9c53e60020e7b1a5b027e4000000000000
private def T55 : Nat := 3025
private def S55 : Nat := 55
private def exps55 : List (Nat × Nat) := [(5, 2), (11, 2)]
private def certs55 : List (Nat × Gap) := [(1,⟨rootFrom (F55*1) (3349330701 <<< 84) 16, 5, 28, 7, 39⟩), (11,⟨rootFrom (F55*11) (2777118309 <<< 86) 16, 13, 53, 1, 4⟩), (5,⟨rootFrom (F55*5) (3744665563 <<< 85) 16, 23, 24, 47, 49⟩), (55,⟨rootFrom (F55*55) (3104912660 <<< 87) 16, 25, 43, 32, 55⟩)]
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
#print axioms exclude_55
private def F56 : Nat := 0x2ae7ecbd1c0aae26d7a3692c04f3344358edc18afb4d0be0000000000
private def T56 : Nat := 9834496
private def S56 : Nat := 3136
private def exps56 : List (Nat × Nat) := [(2, 12), (7, 4)]
private def certs56 : List (Nat × Gap) := [(1,⟨rootFrom (F56*1) (3516646111 <<< 81) 16, 1076, 1087, 2739, 2767⟩), (7,⟨rootFrom (F56*7) (2326042765 <<< 83) 16, 561, 1787, 944, 3007⟩), (2,⟨rootFrom (F56*2) (2486644312 <<< 82) 16, 389, 2877, 48, 355⟩), (14,⟨rootFrom (F56*14) (3289521224 <<< 83) 16, 76, 961, 197, 2491⟩)]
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
#print axioms exclude_56
private def F57 : Nat := 0x70f51be3447dcd4ac020740aa01e97e85242c6cc7d7419ee0000000000000
private def T57 : Nat := 3249
private def S57 : Nat := 57
private def exps57 : List (Nat × Nat) := [(3, 2), (19, 2)]
private def certs57 : List (Nat × Gap) := [(1,⟨rootFrom (F57*1) (2852970832 <<< 90) 16, 5, 28, 7, 39⟩), (19,⟨rootFrom (F57*19) (3108952886 <<< 92) 16, 2, 33, 3, 49⟩), (3,⟨rootFrom (F57*3) (2470745217 <<< 91) 16, 12, 35, 11, 32⟩), (57,⟨rootFrom (F57*57) (2692432179 <<< 93) 16, 13, 49, 4, 15⟩)]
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
#print axioms exclude_57
private def F58 : Nat := 0x18b790abd9cc25f921efedce418ddde529dcb71f0e6abb89330000000000000
private def T58 : Nat := 3364
private def S58 : Nat := 58
private def exps58 : List (Nat × Nat) := [(2, 2), (29, 2)]
private def certs58 : List (Nat × Gap) := [(1,⟨rootFrom (F58*1) (2669120639 <<< 93) 16, 5, 56, 1, 11⟩), (29,⟨rootFrom (F58*29) (3593413632 <<< 95) 16, 5, 18, 12, 43⟩), (2,⟨rootFrom (F58*2) (3774706607 <<< 93) 16, 49, 55, 41, 46⟩), (58,⟨rootFrom (F58*58) (2540927147 <<< 96) 16, 12, 53, 5, 22⟩)]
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
#print axioms exclude_58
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
end KihelFarey
