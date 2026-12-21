module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F109 : Nat := 0x55b12f7bc10c5335894694fd63da25e881cbb9c73887b46d220ac4c89c9dedb6f1fb03a983452dd65a2574568552b1b0b957833c1b7d1878153084500000000000000000000000000
private def T109 : Nat := 109
private def S109 : Nat := 10
private def exps109 : List (Nat × Nat) := [(109, 1)]
private def certs109 : List (Nat × Gap) := [(1,⟨rootFrom (F109*1) (2484908203 <<< 258) 16, 1, 5, 2, 9⟩), (109,⟨rootFrom (F109*109) (3242900410 <<< 261) 16, 3, 5, 5, 8⟩)]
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
#print axioms exclude_109
private def F110 : Nat := 0x1cbe8003e4bc3152de2037257ac211d0a23a063fe7bb26f5a829fb2529bf3cb1834e9a4e8a6b4b6d0e578cd8c923786dfb7fa38854f6159c1baee0000000000000000000000000
private def T110 : Nat := 146410000
private def S110 : Nat := 12100
private def exps110 : List (Nat × Nat) := [(2, 4), (5, 4), (11, 4)]
private def certs110 : List (Nat × Gap) := [(1,⟨rootFrom (F110*1) (2878356221 <<< 251) 16, 1042, 8921, 1099, 9409⟩), (11,⟨rootFrom (F110*11) (2386606899 <<< 253) 16, 4703, 5051, 8933, 9594⟩), (5,⟨rootFrom (F110*5) (3218100087 <<< 252) 16, 3744, 4931, 6731, 8865⟩), (55,⟨rootFrom (F110*55) (2668307631 <<< 254) 16, 3944, 4745, 6401, 7701⟩), (2,⟨rootFrom (F110*2) (4070610405 <<< 251) 16, 2907, 6760, 4213, 9797⟩), (22,⟨rootFrom (F110*22) (3375171845 <<< 253) 16, 3219, 9908, 1244, 3829⟩), (10,⟨rootFrom (F110*10) (2275540394 <<< 253) 16, 5005, 5716, 9116, 10411⟩), (110,⟨rootFrom (F110*110) (3773556841 <<< 254) 16, 7635, 7952, 6503, 6773⟩)]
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
#print axioms exclude_110
private def F111 : Nat := 0x24284b4bf27b98cdaba272cb220ac46d7981670e0f702dce43ade08ba3618e5fe9e2e7c2ee37baf6640e09b809e06c86711646e32e8dbd0b9af57663200000000000000000000000000
private def T111 : Nat := 12321
private def S111 : Nat := 111
private def exps111 : List (Nat × Nat) := [(3, 2), (37, 2)]
private def certs111 : List (Nat × Gap) := [(1,⟨rootFrom (F111*1) (3228259701 <<< 261) 16, 23, 63, 19, 52⟩), (37,⟨rootFrom (F111*37) (2454592144 <<< 264) 16, 75, 86, 41, 47⟩), (3,⟨rootFrom (F111*3) (2795754911 <<< 262) 16, 84, 103, 31, 38⟩), (111,⟨rootFrom (F111*111) (4251478305 <<< 264) 16, 32, 101, 13, 41⟩)]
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
#print axioms exclude_111
private def F112 : Nat := 0xb98bb55bd4396cc84f7eee1340a80f565a4d1698704696d35ae07eae49d1f7d37481686db1391184964987b45c0d76cc585d193dbc5b3d0bc984167b20000000000000000000000
private def T112 : Nat := 17623416832
private def S112 : Nat := 132753
private def exps112 : List (Nat × Nat) := [(2, 20), (7, 5)]
private def certs112 : List (Nat × Gap) := [(1,⟨rootFrom (F112*1) (3656498233 <<< 254) 16, 6872, 7185, 122225, 127792⟩), (7,⟨rootFrom (F112*7) (2418546249 <<< 256) 16, 34232, 56717, 53197, 88139⟩), (2,⟨rootFrom (F112*2) (2585534696 <<< 255) 16, 51281, 70682, 58682, 80883⟩), (14,⟨rootFrom (F112*14) (3420340906 <<< 256) 16, 8566, 102821, 6203, 74457⟩)]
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
#print axioms exclude_112
private def F113 : Nat := 0x2f95832f9fca0614d2db164031f9d986ee427b0671f32a580df3489ce47077e55b85dbeef98e19ad17a6b56c520777f261bd482424190a04d0dafedfed71e000000000000000000000000000
private def T113 : Nat := 113
private def S113 : Nat := 10
private def exps113 : List (Nat × Nat) := [(113, 1)]
private def certs113 : List (Nat × Gap) := [(1,⟨rootFrom (F113*1) (3703398943 <<< 271) 16, 1, 8, 1, 7⟩), (113,⟨rootFrom (F113*113) (2460479423 <<< 275) 16, 5, 8, 2, 3⟩)]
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
#print axioms exclude_113
private def F114 : Nat := 0xedd9de3c628642274d9ee631b13a39403c38108c4de55c12c4a37d33f6399509664bb40db129f58ae086c9958b44d2af59cfc35fba770a83430210611c00000000000000000000000000
private def T114 : Nat := 168896016
private def S114 : Nat := 12996
private def exps114 : List (Nat × Nat) := [(2, 4), (3, 4), (19, 4)]
private def certs114 : List (Nat × Gap) := [(1,⟨rootFrom (F114*1) (4139924421 <<< 264) 16, 2213, 2466, 10339, 11521⟩), (19,⟨rootFrom (F114*19) (2255689023 <<< 267) 16, 4864, 8119, 5127, 8558⟩), (3,⟨rootFrom (F114*3) (3585279718 <<< 265) 16, 3222, 6545, 6125, 12442⟩), (57,⟨rootFrom (F114*57) (3906967994 <<< 267) 16, 757, 4335, 2143, 12272⟩), (2,⟨rootFrom (F114*2) (2927368632 <<< 265) 16, 3329, 3789, 8185, 9316⟩), (38,⟨rootFrom (F114*38) (3190026009 <<< 267) 16, 10145, 11159, 8114, 8925⟩), (6,⟨rootFrom (F114*6) (2535175602 <<< 266) 16, 503, 9881, 281, 5520⟩), (114,⟨rootFrom (F114*114) (2762643563 <<< 268) 16, 2767, 12299, 1007, 4476⟩)]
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
#print axioms exclude_114
private def F115 : Nat := 0x14d23d3f0c297ea9375319a6362569c6306dc0298cf4da82cede932a13bfc06d865363cd127310c3f73c68412770f003eb5be26faccdcef9a7b394fc622d2f4000000000000000000000000000
private def T115 : Nat := 13225
private def S115 : Nat := 115
private def exps115 : List (Nat × Nat) := [(5, 2), (23, 2)]
private def certs115 : List (Nat × Gap) := [(1,⟨rootFrom (F115*1) (2449758329 <<< 275) 16, 23, 85, 13, 48⟩), (23,⟨rootFrom (F115*23) (2937157054 <<< 277) 16, 103, 108, 62, 65⟩), (5,⟨rootFrom (F115*5) (2738913076 <<< 276) 16, 33, 80, 26, 63⟩), (115,⟨rootFrom (F115*115) (3283841417 <<< 278) 16, 45, 67, 43, 64⟩)]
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
#print axioms exclude_115
private def F116 : Nat := 0x1476bc14a97606181e58a7e08fbcc7c980ae87b04b8b836e2f32fde11df3281a10bf5a1408ca9f255b9c2676facc20406d76ac6150c811877165e6f4c74d527400000000000000000000000000
private def T116 : Nat := 1560896
private def S116 : Nat := 1249
private def exps116 : List (Nat × Nat) := [(2, 6), (29, 3)]
private def certs116 : List (Nat × Gap) := [(1,⟨rootFrom (F116*1) (2428639723 <<< 275) 16, 189, 304, 733, 1179⟩), (29,⟨rootFrom (F116*29) (3269656291 <<< 277) 16, 124, 153, 945, 1166⟩), (2,⟨rootFrom (F116*2) (3434615234 <<< 275) 16, 535, 702, 708, 929⟩), (58,⟨rootFrom (F116*58) (2311996135 <<< 278) 16, 685, 1237, 103, 186⟩)]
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
#print axioms exclude_116
private def F117 : Nat := 0x91d65b2d28ef4e28b69a99218efe134f178a82f1ebfff40e012203a028ddc0907733eeec51e0d1bbe531611dd6b24bb5b7d1181c841b2fab10e0ccf8921fc990000000000000000000000000000
private def T117 : Nat := 1601613
private def S117 : Nat := 1265
private def exps117 : List (Nat × Nat) := [(3, 6), (13, 3)]
private def certs117 : List (Nat × Gap) := [(1,⟨rootFrom (F117*1) (3241710510 <<< 278) 16, 27, 77, 425, 1212⟩), (13,⟨rootFrom (F117*13) (2922038366 <<< 280) 16, 19, 46, 506, 1225⟩), (3,⟨rootFrom (F117*3) (2807403654 <<< 279) 16, 662, 1245, 243, 457⟩), (39,⟨rootFrom (F117*39) (2530559456 <<< 281) 16, 828, 1213, 157, 230⟩)]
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
#print axioms exclude_117
private def F118 : Nat := 0x1e3438d3bcc99ac33b87df46d096b85bbbea7739c62fc0bf12beb0f29e5ac6352130c1072b3cb34e17605c84a39087fb32ff4e2977912ff0f6cde987cc26586ad5f8000000000000000000000000000
private def T118 : Nat := 13924
private def S118 : Nat := 118
private def exps118 : List (Nat × Nat) := [(2, 2), (59, 2)]
private def certs118 : List (Nat × Gap) := [(1,⟨rootFrom (F118*1) (2950543681 <<< 285) 16, 27, 97, 22, 79⟩), (59,⟨rootFrom (F118*59) (2832944506 <<< 288) 16, 66, 91, 37, 51⟩), (2,⟨rootFrom (F118*2) (4172698889 <<< 285) 16, 10, 21, 51, 107⟩), (118,⟨rootFrom (F118*118) (4006388541 <<< 288) 16, 50, 51, 101, 103⟩)]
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
#print axioms exclude_118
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
end KihelFarey
