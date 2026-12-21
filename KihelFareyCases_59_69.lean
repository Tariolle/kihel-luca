module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F59 : Nat := 0x144cc291239fea2fdc1f4d0ea556c37d75a18565419728856e22c0000000000000
private def T59 : Nat := 59
private def S59 : Nat := 7
private def exps59 : List (Nat × Nat) := [(59, 1)]
private def certs59 : List (Nat × Gap) := [(1,⟨rootFrom (F59*1) (2418890579 <<< 99) 16, 1, 5, 1, 4⟩), (59,⟨rootFrom (F59*59) (2322481386 <<< 102) 16, 5, 6, 6, 7⟩)]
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
#print axioms exclude_59
private def F60 : Nat := 0x19d748055099897bd07e63e9d5ac00fbe05a206ef48a1be2700000000000
private def T60 : Nat := 46656000000
private def S60 : Nat := 216000
private def exps60 : List (Nat × Nat) := [(2, 12), (3, 6), (5, 6)]
private def certs60 : List (Nat × Gap) := [(1,⟨rootFrom (F60*1) (2729128915 <<< 87) 16, 22085, 91388, 42047, 173991⟩), (5,⟨rootFrom (F60*5) (3051258887 <<< 88) 16, 66742, 191985, 11233, 32312⟩), (3,⟨rootFrom (F60*3) (2363494971 <<< 88) 16, 145513, 180956, 90474, 112511⟩), (15,⟨rootFrom (F60*15) (2642467710 <<< 89) 16, 17307, 204329, 9662, 114071⟩), (2,⟨rootFrom (F60*2) (3859571125 <<< 87) 16, 6655, 34411, 39186, 202619⟩), (10,⟨rootFrom (F60*10) (2157565850 <<< 89) 16, 14171, 15804, 188345, 210049⟩), (6,⟨rootFrom (F60*6) (3342486642 <<< 88) 16, 52483, 181208, 21712, 74965⟩), (30,⟨rootFrom (F60*30) (3737013673 <<< 89) 16, 39724, 123947, 52835, 164856⟩)]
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
#print axioms exclude_60
private def F61 : Nat := 0x118b5727f009f525dcfe0d58e8653c742de9d889c2efe3c5516f88700000000000000
private def T61 : Nat := 61
private def S61 : Nat := 7
private def exps61 : List (Nat × Nat) := [(61, 1)]
private def certs61 : List (Nat × Gap) := [(1,⟨rootFrom (F61*1) (2248732932 <<< 105) 16, 6, 7, 1, 1⟩), (61,⟨rootFrom (F61*61) (2195395707 <<< 108) 16, 3, 4, 4, 5⟩)]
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
#print axioms exclude_61
private def F62 : Nat := 0x1142e644325c60ad82b7e3d7794ad440c1d16dd1dcb236ce85ccb3a80000000000000
private def T62 : Nat := 3844
private def S62 : Nat := 62
private def exps62 : List (Nat × Nat) := [(2, 2), (31, 2)]
private def certs62 : List (Nat × Gap) := [(1,⟨rootFrom (F62*1) (2230524269 <<< 105) 16, 39, 46, 28, 33⟩), (31,⟨rootFrom (F62*31) (3104758383 <<< 107) 16, 33, 46, 28, 39⟩), (2,⟨rootFrom (F62*2) (3154437672 <<< 105) 16, 24, 47, 23, 45⟩), (62,⟨rootFrom (F62*62) (2195395707 <<< 108) 16, 19, 24, 42, 53⟩)]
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
#print axioms exclude_62
private def F63 : Nat := 0x10b7baf57cd1f43d7e055e2e88f386aed183d1a01a2e0d7a4bcaf6a00000000000000
private def T63 : Nat := 250047
private def S63 : Nat := 500
private def exps63 : List (Nat × Nat) := [(3, 6), (7, 3)]
private def certs63 : List (Nat × Gap) := [(1,⟨rootFrom (F63*1) (2195119122 <<< 105) 16, 41, 392, 25, 239⟩), (7,⟨rootFrom (F63*7) (2903869647 <<< 106) 16, 104, 283, 147, 400⟩), (3,⟨rootFrom (F63*3) (3802057847 <<< 105) 16, 77, 474, 45, 277⟩), (21,⟨rootFrom (F63*21) (2514824883 <<< 107) 16, 448, 463, 239, 247⟩)]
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
#print axioms exclude_63
private def F64 : Nat := 0x7f91e3b8d211279f54aafa255db13e57f669c1179486377c9e68b16002c0000000000
private def T64 : Nat := 2097152
private def S64 : Nat := 1448
private def exps64 : List (Nat × Nat) := [(2, 21)]
private def certs64 : List (Nat × Gap) := [(1,⟨rootFrom (F64*1) (3031893583 <<< 106) 16, 299, 384, 1094, 1405⟩), (2,⟨rootFrom (F64*2) (4287745025 <<< 106) 16, 703, 1225, 435, 758⟩)]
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
#print axioms exclude_64
private def F65 : Nat := 0x3ecdbaf0a66ed86df28b4fd3615351e4698ea5f3fa59b4eaa4a1d16a58000000000000000
private def T65 : Nat := 4225
private def S65 : Nat := 65
private def exps65 : List (Nat × Nat) := [(5, 2), (13, 2)]
private def certs65 : List (Nat × Gap) := [(1,⟨rootFrom (F65*1) (4254634529 <<< 113) 16, 17, 18, 52, 55⟩), (13,⟨rootFrom (F65*13) (3835075738 <<< 115) 16, 13, 61, 3, 14⟩), (5,⟨rootFrom (F65*5) (2378413007 <<< 115) 16, 10, 51, 11, 56⟩), (65,⟨rootFrom (F65*65) (4287745025 <<< 116) 16, 13, 20, 41, 63⟩)]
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
#print axioms exclude_65
private def F66 : Nat := 0xec46a927862b20bb475e5dcd8b78fd35bfcff59965e4090d0cb07eab000000000000000
private def T66 : Nat := 18974736
private def S66 : Nat := 4356
private def exps66 : List (Nat × Nat) := [(2, 4), (3, 4), (11, 4)]
private def certs66 : List (Nat × Gap) := [(1,⟨rootFrom (F66*1) (4126194546 <<< 110) 16, 1291, 2197, 1965, 3344⟩), (11,⟨rootFrom (F66*11) (3421259780 <<< 112) 16, 306, 1117, 1081, 3946⟩), (3,⟨rootFrom (F66*3) (3573389298 <<< 111) 16, 213, 400, 2302, 4323⟩), (33,⟨rootFrom (F66*33) (2962897883 <<< 113) 16, 440, 1701, 701, 2710⟩), (2,⟨rootFrom (F66*2) (2917660144 <<< 111) 16, 3432, 3763, 3235, 3547⟩), (22,⟨rootFrom (F66*22) (2419195991 <<< 113) 16, 2260, 2873, 3237, 4115⟩), (6,⟨rootFrom (F66*6) (2526767805 <<< 112) 16, 1831, 2621, 2524, 3613⟩), (66,⟨rootFrom (F66*66) (4190170370 <<< 113) 16, 1868, 3801, 661, 1345⟩)]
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
#print axioms exclude_66
private def F67 : Nat := 0x10b395943e6086f3f811b267cc58286d7c1eb06b9a4de25bacad2cd8d5dc2b0000000000000000
private def T67 : Nat := 67
private def S67 : Nat := 8
private def exps67 : List (Nat × Nat) := [(67, 1)]
private def certs67 : List (Nat × Gap) := [(1,⟨rootFrom (F67*1) (2194055596 <<< 123) 16, 2, 3, 5, 7⟩), (67,⟨rootFrom (F67*67) (2244889882 <<< 126) 16, 1, 5, 1, 4⟩)]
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
#print axioms exclude_67
private def F68 : Nat := 0x3df39b569b32acd607c92c5aeee59187f19b784211d925fa95c692dd73a21000000000000000
private def T68 : Nat := 314432
private def S68 : Nat := 560
private def exps68 : List (Nat × Nat) := [(2, 6), (17, 3)]
private def certs68 : List (Nat × Gap) := [(1,⟨rootFrom (F68*1) (4225675072 <<< 119) 16, 7, 36, 106, 545⟩), (17,⟨rootFrom (F68*17) (2177863083 <<< 122) 16, 263, 347, 191, 252⟩), (2,⟨rootFrom (F68*2) (2988003498 <<< 120) 16, 243, 547, 247, 556⟩), (34,⟨rootFrom (F68*34) (3079963508 <<< 122) 16, 15, 382, 13, 331⟩)]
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
#print axioms exclude_68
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
end KihelFarey
