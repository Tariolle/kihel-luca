module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F119 : Nat := 0xdce1ef2cb5d165ddf5804ac6f2301a44801dadd0fdc7b4a6cd6265263560fa2b42db6580421c2c2b7cb33f7a65290701768ed1a6a504f3920abc31bae7c6ac3ec5a20000000000000000000000000000
private def T119 : Nat := 14161
private def S119 : Nat := 119
private def exps119 : List (Nat × Nat) := [(7, 2), (17, 2)]
private def certs119 : List (Nat × Gap) := [(1,⟨rootFrom (F119*1) (3989519462 <<< 288) 16, 10, 31, 31, 96⟩), (17,⟨rootFrom (F119*17) (4112302534 <<< 290) 16, 5, 41, 11, 90⟩), (7,⟨rootFrom (F119*7) (2638819087 <<< 290) 16, 25, 66, 36, 95⟩), (119,⟨rootFrom (F119*119) (2720032456 <<< 292) 16, 76, 89, 41, 48⟩)]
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
#print axioms exclude_119
private def F120 : Nat := 0x257e203ff15cfcd30f9aa338da01489784f8e384fc1f75ad03d32e269e3b8b011778d1a3ae9b303ad64b60b854f86890b1d2a3f16a56720065997503116bd1a6f00000000000000000000000
private def T120 : Nat := 42998169600000000
private def S120 : Nat := 207360000
private def exps120 : List (Nat × Nat) := [(2, 24), (3, 8), (5, 8)]
private def certs120 : List (Nat × Gap) := [(1,⟨rootFrom (F120*1) (3287328573 <<< 271) 16, 43966330, 70246411, 93196521, 148903061⟩), (5,⟨rootFrom (F120*5) (3675345076 <<< 272) 16, 48993350, 176850767, 29207553, 105430189⟩), (3,⟨rootFrom (F120*3) (2846910055 <<< 272) 16, 84577607, 180337395, 31387322, 66924427⟩), (15,⟨rootFrom (F120*15) (3182942204 <<< 273) 16, 4620152, 41417801, 19529193, 175071346⟩), (2,⟨rootFrom (F120*2) (2324492326 <<< 272) 16, 106648324, 176931033, 46664089, 77416364⟩), (10,⟨rootFrom (F120*10) (2598861427 <<< 273) 16, 50689278, 93391723, 93661363, 172565016⟩), (6,⟨rootFrom (F120*6) (4026138810 <<< 272) 16, 74669937, 172920437, 82342568, 190688695⟩), (30,⟨rootFrom (F120*30) (2250680017 <<< 274) 16, 10198471, 16652261, 125477921, 204882780⟩)]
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
#print axioms exclude_120
private def F121 : Nat := 0x208abf46c881944708efc14fe91f79c53f1713ba4b1fdda2e7faacff8decf2cb4e71c9e180c33500a0547a1ab6d05554e851a23f97fca4b3b61fb39c8422f7aea066af2d00000000000000000000000000000
private def T121 : Nat := 1331
private def S121 : Nat := 36
private def exps121 : List (Nat × Nat) := [(11, 3)]
private def certs121 : List (Nat × Gap) := [(1,⟨rootFrom (F121*1) (3062611218 <<< 297) 16, 15, 22, 13, 19⟩), (11,⟨rootFrom (F121*11) (2539383072 <<< 299) 16, 5, 17, 8, 27⟩)]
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
#print axioms exclude_121
private def F122 : Nat := 0x16307160222924730f24879db38c69b83347ff6b3941ecc3eeb3f9e555e388b3488142b462af126f824e95e1b0d9dbc2286094cb9fe594804f33416be736cb3f125b001a180000000000000000000000000000
private def T122 : Nat := 14884
private def S122 : Nat := 122
private def exps122 : List (Nat × Nat) := [(2, 2), (61, 2)]
private def certs122 : List (Nat × Gap) := [(1,⟨rootFrom (F122*1) (2528954350 <<< 299) 16, 69, 121, 4, 7⟩), (61,⟨rootFrom (F122*61) (2468970612 <<< 302) 16, 0, 1, 1, 122⟩), (2,⟨rootFrom (F122*2) (3576481540 <<< 299) 16, 49, 96, 24, 47⟩), (122,⟨rootFrom (F122*122) (3491651724 <<< 302) 16, 23, 94, 12, 49⟩)]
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
#print axioms exclude_122
private def F123 : Nat := 0xa7d13c5260042b1505c6bf103dcbed9b413d23264020e633fc2469c4e7c1afd972eca7d65693186fc42deb79787c2723f60e7a276587467f7a5fbe64a01eed61b1d8d2764200000000000000000000000000000
private def T123 : Nat := 15129
private def S123 : Nat := 123
private def exps123 : List (Nat × Nat) := [(3, 2), (41, 2)]
private def certs123 : List (Nat × Gap) := [(1,⟨rootFrom (F123*1) (3477429051 <<< 302) 16, 2, 13, 19, 123⟩), (41,⟨rootFrom (F123*41) (2783301280 <<< 305) 16, 73, 120, 14, 23⟩), (3,⟨rootFrom (F123*3) (3011541898 <<< 303) 16, 35, 61, 66, 115⟩), (123,⟨rootFrom (F123*123) (2410409615 <<< 306) 16, 70, 113, 57, 92⟩)]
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
#print axioms exclude_123
private def F124 : Nat := 0xa51f1b44ff67ff4d35956b1c9e0933a11a25a9760098c75558f967decb97aa82b14b7386b0ebf0009e3f5cfc7f5b63fb245e42e16713d643b941de591e8c2ecbd46f320b6f20000000000000000000000000000
private def T124 : Nat := 1906624
private def S124 : Nat := 1380
private def exps124 : List (Nat × Nat) := [(2, 6), (31, 3)]
private def certs124 : List (Nat × Gap) := [(1,⟨rootFrom (F124*1) (3449385268 <<< 302) 16, 167, 741, 151, 670⟩), (31,⟨rootFrom (F124*31) (2400670546 <<< 305) 16, 59, 82, 962, 1337⟩), (2,⟨rootFrom (F124*2) (2439083714 <<< 303) 16, 65, 1303, 22, 441⟩), (62,⟨rootFrom (F124*62) (3395060845 <<< 305) 16, 44, 1053, 29, 694⟩)]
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
#print axioms exclude_124
private def F125 : Nat := 0x266e45119acbb9ff590d9d2ce913dfa5750f3dd4a980bdf61708b81ffff6ecd2af882ec511ff43bd9da9b1feef50376865b8f0461ee685dcc62ee579cd4488d1c7a0e13fdf899800000000000000000000000000000
private def T125 : Nat := 15625
private def S125 : Nat := 125
private def exps125 : List (Nat × Nat) := [(5, 6)]
private def certs125 : List (Nat × Gap) := [(1,⟨rootFrom (F125*1) (3328198770 <<< 309) 16, 21, 116, 2, 11⟩), (5,⟨rootFrom (F125*5) (3721039346 <<< 310) 16, 41, 84, 21, 43⟩)]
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
#print axioms exclude_125
private def F126 : Nat := 0x13d39545847a8359a2d0af64e56ad4724c9a863f380147413e1f57bcd3e3ca2fc1d677bafdb9871c08a8585ba794a866c957e7b3bb0a60d686c96acd2cb5f6acfd44bb41d40000000000000000000000000000
private def T126 : Nat := 4001504141376
private def S126 : Nat := 2000376
private def exps126 : List (Nat × Nat) := [(2, 6), (3, 12), (7, 6)]
private def certs126 : List (Nat × Gap) := [(1,⟨rootFrom (F126*1) (2390522648 <<< 299) 16, 1609067, 1721595, 623176, 666757⟩), (7,⟨rootFrom (F126*7) (3162364215 <<< 300) 16, 1621063, 1816156, 200110, 224193⟩), (3,⟨rootFrom (F126*3) (4140506683 <<< 299) 16, 98511, 461243, 395702, 1852735⟩), (21,⟨rootFrom (F126*21) (2738687747 <<< 301) 16, 60799, 1843995, 7138, 216491⟩), (2,⟨rootFrom (F126*2) (3380709550 <<< 299) 16, 3313, 22948, 287263, 1989771⟩), (14,⟨rootFrom (F126*14) (2236129182 <<< 301) 16, 97924, 521069, 344445, 1832846⟩), (6,⟨rootFrom (F126*6) (2927780354 <<< 300) 16, 293837, 1838364, 27546, 172339⟩), (42,⟨rootFrom (F126*42) (3873089354 <<< 301) 16, 1206226, 1208987, 1355639, 1358742⟩)]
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
#print axioms exclude_126
private def F127 : Nat := 0x4827cea24817c44ba54cb37409abb22aa477423e2bd161f93efa9d0b05caf620a8f58396fe74ba48cfd853bbe7c4a74ddce8117119a59f8275e19e1636a62e96060ca75697a4d3d0f5000000000000000000000000000000
private def T127 : Nat := 127
private def S127 : Nat := 11
private def exps127 : List (Nat × Nat) := [(127, 1)]
private def certs127 : List (Nat × Gap) := [(1,⟨rootFrom (F127*1) (2280208651 <<< 320) 16, 1, 8, 1, 7⟩), (127,⟨rootFrom (F127*127) (3212080808 <<< 323) 16, 3, 4, 7, 9⟩)]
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
#print axioms exclude_127
private def F128 : Nat := 0x11e5dfc140e1e530c3808683486616b193cb94ee6bde6fcd531f29f43befd80d19e8e623f41df4350f8e28c51bfd477fd04b90538ddc9510dc3d76b6828e388e36802381fa9d628a54c58000000000000000000000000
private def T128 : Nat := 268435456
private def S128 : Nat := 16384
private def exps128 : List (Nat × Nat) := [(2, 28)]
private def certs128 : List (Nat × Gap) := [(1,⟨rootFrom (F128*1) (2271284121 <<< 313) 16, 655, 1006, 10271, 15775⟩), (2,⟨rootFrom (F128*2) (3212080808 <<< 313) 16, 485, 1033, 7352, 15659⟩)]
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
#print axioms exclude_128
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
end KihelFarey
