module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F179 : Nat := 0x7b38ff7389d62259d66f611cc661d9363b8d9ab874b9f11abf059f467ad17cdda27afb89065a2898101e5f29463ce5b989416a0cc05928d2da043ed62dcac1c6992fef3db13c49d64f1da25c5feebc542052ed810dc4963348894b603e858138107f59488ac81aecf6d40bb8748cbba7ea40000000000000000000000000000000000000000000
private def T179 : Nat := 179
private def S179 : Nat := 13
private def exps179 : List (Nat × Nat) := [(179, 1)]
private def certs179 : List (Nat × Gap) := [(1,⟨rootFrom (F179*1) (2979786492 <<< 508) 16, 3, 13, 1, 4⟩), (179,⟨rootFrom (F179*179) (2491676636 <<< 512) 16, 0, 1, 1, 13⟩)]
private theorem check179 : (certs179.all fun (r,w) => w.check (F179*r) S179) = true := by decide +kernel
private theorem sBound179 : T179 < (S179+1)^2 := by decide +kernel
private theorem matches179 : (certs179.map Prod.fst) = cores (exps179.map Prod.fst) := by decide +kernel
private theorem T_eq_179 : divProd 179 = T179 := by decide +kernel
private theorem fact_179_checked : F179*T179 = factorial 179 := by
  change F179*T179 = factFrom 1 0 (100+79)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_179 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 179) : factorial 179/Q+1 ≠ y^2 := by
  rw [T_eq_179] at hd
  exact exclude exps179 certs179 fact_179_checked (by decide +kernel) (by decide +kernel)
    sBound179 matches179 check179 hQ hd
#print axioms exclude_179
private def F180 : Nat := 0x5a24253992a31a83a3b7feb851ead97cdf093600fea7488a6056c7628b0e2ea7076451a2adf9685d1741bc12d2fa0f2613b17c5e8ad0c8d2a13d8f638c0820708377fe55cb0ae05a56418aeacd53edf80646d3d774802de154dd84a0de643b0ad790ebd2a5583151b1b8e0cb2c000000000000000000000000000000000000000
private def T180 : Nat := 198359290368000000000
private def S180 : Nat := 14084008320
private def exps180 : List (Nat × Nat) := [(2, 18), (3, 18), (5, 9)]
private def certs180 : List (Nat × Gap) := [(1,⟨rootFrom (F180*1) (2548599124 <<< 482) 16, 432976328, 12943382837, 61573093, 1840664405⟩), (5,⟨rootFrom (F180*5) (2849420444 <<< 483) 16, 5059472079, 10016841370, 2701072588, 5347636121⟩), (3,⟨rootFrom (F180*3) (2207151585 <<< 483) 16, 935764229, 11017558022, 907566347, 10685560077⟩), (15,⟨rootFrom (F180*15) (2467670491 <<< 484) 16, 430740769, 6935036127, 465017178, 7486895045⟩), (2,⟨rootFrom (F180*2) (3604263446 <<< 482) 16, 9541191668, 13260735667, 6561580339, 9119550834⟩), (10,⟨rootFrom (F180*10) (4029689037 <<< 483) 16, 2939073759, 3855302548, 9193724716, 12059782513⟩), (6,⟨rootFrom (F180*6) (3121383706 <<< 483) 16, 103492525, 1068596983, 1317199622, 13600552717⟩), (30,⟨rootFrom (F180*30) (3489813075 <<< 484) 16, 1325967663, 3850773290, 4119024206, 11962153253⟩)]
private theorem check180 : (certs180.all fun (r,w) => w.check (F180*r) S180) = true := by decide +kernel
private theorem sBound180 : T180 < (S180+1)^2 := by decide +kernel
private theorem matches180 : (certs180.map Prod.fst) = cores (exps180.map Prod.fst) := by decide +kernel
private theorem T_eq_180 : divProd 180 = T180 := by decide +kernel
private theorem fact_180_checked : F180*T180 = factorial 180 := by
  change F180*T180 = factFrom 1 0 (100+80)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_180 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 180) : factorial 180/Q+1 ≠ y^2 := by
  rw [T_eq_180] at hd
  exact exclude exps180 certs180 fact_180_checked (by decide +kernel) (by decide +kernel)
    sBound180 matches180 check180 hQ hd
#print axioms exclude_180
private def F181 : Nat := 0x3c94b9b6f19802cb62e8aa228198432625af523d07831a854241e79a4a89d5ff86cdae8211db7b4d228cae90eec418810376e4ff5ce0d58e09a76e54946b5adc7f780d02b88ebfdd18cd75bea23a031eec14453c1ea0d2481e7d5fcac53cead36c3c5c09261af91cd829a7f3236ce09241ae8f00000000000000000000000000000000000000000000
private def T181 : Nat := 181
private def S181 : Nat := 13
private def exps181 : List (Nat × Nat) := [(181, 1)]
private def certs181 : List (Nat × Gap) := [(1,⟨rootFrom (F181*1) (4178668752 <<< 515) 16, 5, 13, 2, 5⟩), (181,⟨rootFrom (F181*181) (3513639901 <<< 519) 16, 9, 13, 7, 10⟩)]
private theorem check181 : (certs181.all fun (r,w) => w.check (F181*r) S181) = true := by decide +kernel
private theorem sBound181 : T181 < (S181+1)^2 := by decide +kernel
private theorem matches181 : (certs181.map Prod.fst) = cores (exps181.map Prod.fst) := by decide +kernel
private theorem T_eq_181 : divProd 181 = T181 := by decide +kernel
private theorem fact_181_checked : F181*T181 = factorial 181 := by
  change F181*T181 = factFrom 1 0 (100+81)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_181 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 181) : factorial 181/Q+1 ≠ y^2 := by
  rw [T_eq_181] at hd
  exact exclude exps181 certs181 fact_181_checked (by decide +kernel) (by decide +kernel)
    sBound181 matches181 check181 hQ hd
#print axioms exclude_181
private def F182 : Nat := 0x77337f42cfc495b537b55403d879f691e20db7f7b4c735407690894331079879b61973c82a10707e17428dfa256326e801730055a063aa13af9d78bbb1948ed80ea6638c7f72c87cf838ee515cb0a03db95dd2913104a48c79d06bd3b9f3335444bc0d7213873fadcda2f8b398961157c520000000000000000000000000000000000000000000
private def T182 : Nat := 1097199376
private def S182 : Nat := 33124
private def exps182 : List (Nat × Nat) := [(2, 4), (7, 4), (13, 4)]
private def certs182 : List (Nat × Gap) := [(1,⟨rootFrom (F182*1) (2930759090 <<< 508) 16, 2910, 15769, 3619, 19611⟩), (13,⟨rootFrom (F182*13) (2641750544 <<< 510) 16, 10265, 32928, 77, 247⟩), (7,⟨rootFrom (F182*7) (3877029852 <<< 509) 16, 25072, 31997, 17621, 22488⟩), (91,⟨rootFrom (F182*91) (3494707482 <<< 511) 16, 20505, 31904, 10874, 16919⟩), (2,⟨rootFrom (F182*2) (4144719253 <<< 508) 16, 8458, 32261, 7925, 30228⟩), (26,⟨rootFrom (F182*26) (3735999447 <<< 510) 16, 12568, 12777, 30969, 31484⟩), (14,⟨rootFrom (F182*14) (2741474099 <<< 510) 16, 12541, 31323, 1913, 4778⟩), (182,⟨rootFrom (F182*182) (2471131359 <<< 512) 16, 23073, 27145, 27691, 32578⟩)]
private theorem check182 : (certs182.all fun (r,w) => w.check (F182*r) S182) = true := by decide +kernel
private theorem sBound182 : T182 < (S182+1)^2 := by decide +kernel
private theorem matches182 : (certs182.map Prod.fst) = cores (exps182.map Prod.fst) := by decide +kernel
private theorem T_eq_182 : divProd 182 = T182 := by decide +kernel
private theorem fact_182_checked : F182*T182 = factorial 182 := by
  change F182*T182 = factFrom 1 0 (100+82)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_182 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 182) : factorial 182/Q+1 ≠ y^2 := by
  rw [T_eq_182] at hd
  exact exclude exps182 certs182 fact_182_checked (by decide +kernel) (by decide +kernel)
    sBound182 matches182 check182 hQ hd
#print axioms exclude_182
private def F183 : Nat := 0x2a993c132a2a442699737e30cf639f91160fc5a43f4843aa2f25c07be4375eaf2a143c3a4237c9344853b0205694c06658b860f5448e0d6bf3eccd9779481f555793d09491aa68db910937493a501d5d24738b0b5b2d159ca83cba35d97209898a3d326be5ccc7e3a8d4492561e1f269fd8d2e5e00000000000000000000000000000000000000000000
private def T183 : Nat := 33489
private def S183 : Nat := 183
private def exps183 : List (Nat × Nat) := [(3, 2), (61, 2)]
private def certs183 : List (Nat × Gap) := [(1,⟨rootFrom (F183*1) (3504026641 <<< 519) 16, 79, 174, 5, 11⟩), (61,⟨rootFrom (F183*61) (3420915367 <<< 522) 16, 59, 168, 13, 37⟩), (3,⟨rootFrom (F183*3) (3034576087 <<< 520) 16, 80, 89, 89, 99⟩), (183,⟨rootFrom (F183*183) (2962599612 <<< 523) 16, 89, 131, 53, 78⟩)]
private theorem check183 : (certs183.all fun (r,w) => w.check (F183*r) S183) = true := by decide +kernel
private theorem sBound183 : T183 < (S183+1)^2 := by decide +kernel
private theorem matches183 : (certs183.map Prod.fst) = cores (exps183.map Prod.fst) := by decide +kernel
private theorem T_eq_183 : divProd 183 = T183 := by decide +kernel
private theorem fact_183_checked : F183*T183 = factorial 183 := by
  change F183*T183 = factFrom 1 0 (100+83)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_183 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 183) : factorial 183/Q+1 ≠ y^2 := by
  rw [T_eq_183] at hd
  exact exclude exps183 certs183 fact_183_checked (by decide +kernel) (by decide +kernel)
    sBound183 matches183 check183 hQ hd
#print axioms exclude_183
private def F184 : Nat := 0x3aa007b2d03f5298da7be6a79998437743b818b859521ffa6184edeff4fd678db63a60c5f632ffcf05a2533a5eca362093bf46e1e6ee6b1d6cd8c4611567aa19e9b6a60473ed74e9aa1d1031ae4acd6932a8dc2bc531fabdefacae55c94736073625a8707da909498afab3dc9a08b2183b2f0b69000000000000000000000000000000000000000000
private def T184 : Nat := 1146228736
private def S184 : Nat := 33856
private def exps184 : List (Nat × Nat) := [(2, 12), (23, 4)]
private def certs184 : List (Nat × Gap) := [(1,⟨rootFrom (F184*1) (4110661706 <<< 515) 16, 24537, 30476, 7226, 8975⟩), (23,⟨rootFrom (F184*23) (2464255124 <<< 518) 16, 10555, 15674, 22009, 32683⟩), (2,⟨rootFrom (F184*2) (2906676768 <<< 516) 16, 2479, 7463, 9630, 28991⟩), (46,⟨rootFrom (F184*46) (3484983018 <<< 518) 16, 18241, 33053, 2846, 5157⟩)]
private theorem check184 : (certs184.all fun (r,w) => w.check (F184*r) S184) = true := by decide +kernel
private theorem sBound184 : T184 < (S184+1)^2 := by decide +kernel
private theorem matches184 : (certs184.map Prod.fst) = cores (exps184.map Prod.fst) := by decide +kernel
private theorem T_eq_184 : divProd 184 = T184 := by decide +kernel
private theorem fact_184_checked : F184*T184 = factorial 184 := by
  change F184*T184 = factFrom 1 0 (100+84)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_184 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 184) : factorial 184/Q+1 ≠ y^2 := by
  rw [T_eq_184] at hd
  exact exclude exps184 certs184 fact_184_checked (by decide +kernel) (by decide +kernel)
    sBound184 matches184 check184 hQ hd
#print axioms exclude_184
private def F185 : Nat := 0x15a67858838f7fa34f1824d288dacd3450d26613ea4d6b14985b996dae1738b78ee6b9244be82bd3e146617e5a0d7456aa4af5632b13f3e5bf01c66f086180500c78628a116dfdbb4df60e2c8ed6368af388847abf2f4aa322d5cf0359b91465f242243d2546d2fa915f130c4916be92b7820806351000000000000000000000000000000000000000000000
private def T185 : Nat := 34225
private def S185 : Nat := 185
private def exps185 : List (Nat × Nat) := [(5, 2), (37, 2)]
private def certs185 : List (Nat × Gap) := [(1,⟨rootFrom (F185*1) (2498052556 <<< 527) 16, 117, 173, 23, 34⟩), (37,⟨rootFrom (F185*37) (3798765121 <<< 529) 16, 8, 15, 95, 178⟩), (5,⟨rootFrom (F185*5) (2792907663 <<< 528) 16, 167, 173, 28, 29⟩), (185,⟨rootFrom (F185*185) (4247148521 <<< 530) 16, 56, 173, 45, 139⟩)]
private theorem check185 : (certs185.all fun (r,w) => w.check (F185*r) S185) = true := by decide +kernel
private theorem sBound185 : T185 < (S185+1)^2 := by decide +kernel
private theorem matches185 : (certs185.map Prod.fst) = cores (exps185.map Prod.fst) := by decide +kernel
private theorem T_eq_185 : divProd 185 = T185 := by decide +kernel
private theorem fact_185_checked : F185*T185 = factorial 185 := by
  change F185*T185 = factFrom 1 0 (100+85)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_185 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 185) : factorial 185/Q+1 ≠ y^2 := by
  rw [T_eq_185] at hd
  exact exclude exps185 certs185 fact_185_checked (by decide +kernel) (by decide +kernel)
    sBound185 matches185 check185 hQ hd
#print axioms exclude_185
private def F186 : Nat := 0x1d7a8a8d3d2c57ea44d0415e26a8108ee0171d242cd403a9979250c948ebe837524818635673e8a10d07175f8187f2f9e4c34132cef93801707c8641f7942b634f7a1d08b7c24b0b445bd7bc78151e9efac7b08fd542144722f6d7dafb26e0bbb458148afe5bd7cefb66fd7d353e2e62278468ad9a00000000000000000000000000000000000000000000
private def T186 : Nat := 1196883216
private def S186 : Nat := 34596
private def exps186 : List (Nat × Nat) := [(2, 4), (3, 4), (31, 4)]
private def certs186 : List (Nat × Gap) := [(1,⟨rootFrom (F186*1) (2914901380 <<< 523) 16, 2475, 19121, 3656, 28245⟩), (31,⟨rootFrom (F186*31) (4057371006 <<< 525) 16, 24270, 26201, 24911, 26893⟩), (3,⟨rootFrom (F186*3) (2524378645 <<< 524) 16, 9597, 29363, 9446, 28901⟩), (93,⟨rootFrom (F186*93) (3513786364 <<< 526) 16, 14067, 15392, 25448, 27845⟩), (2,⟨rootFrom (F186*2) (4122293065 <<< 523) 16, 943, 3399, 9071, 32696⟩), (62,⟨rootFrom (F186*62) (2868994553 <<< 526) 16, 2632, 20711, 2159, 16989⟩), (6,⟨rootFrom (F186*6) (3570010516 <<< 524) 16, 6197, 17269, 9333, 26008⟩), (186,⟨rootFrom (F186*186) (2484622166 <<< 527) 16, 11191, 31474, 4068, 11441⟩)]
private theorem check186 : (certs186.all fun (r,w) => w.check (F186*r) S186) = true := by decide +kernel
private theorem sBound186 : T186 < (S186+1)^2 := by decide +kernel
private theorem matches186 : (certs186.map Prod.fst) = cores (exps186.map Prod.fst) := by decide +kernel
private theorem T_eq_186 : divProd 186 = T186 := by decide +kernel
private theorem fact_186_checked : F186*T186 = factorial 186 := by
  change F186*T186 = factFrom 1 0 (100+86)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_186 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 186) : factorial 186/Q+1 ≠ y^2 := by
  rw [T_eq_186] at hd
  exact exclude exps186 certs186 fact_186_checked (by decide +kernel) (by decide +kernel)
    sBound186 matches186 check186 hQ hd
#print axioms exclude_186
private def F187 : Nat := 0xb3efa289c108dc6b6adb71629067a07cd5e5c0d3d5f0d6b99298618b1bb69d2e580714b7b262d51d2a2f8e3793996a4cd600a18fec7c93600d487f9d497c07dfb4507fa477ca4991a14e48cb57b20e9c323209f1d5930b235117da8e8b0ae3fe57265a554f05a0a5c1a190b782cc982da9258935b63b8e000000000000000000000000000000000000000000000
private def T187 : Nat := 34969
private def S187 : Nat := 187
private def exps187 : List (Nat × Nat) := [(11, 2), (17, 2)]
private def certs187 : List (Nat × Gap) := [(1,⟨rootFrom (F187*1) (3600799990 <<< 534) 16, 51, 83, 110, 179⟩), (17,⟨rootFrom (F187*17) (3711619674 <<< 536) 16, 103, 106, 172, 177⟩), (11,⟨rootFrom (F187*11) (2985625628 <<< 536) 16, 137, 172, 47, 59⟩), (187,⟨rootFrom (F187*187) (3077512456 <<< 538) 16, 6, 91, 7, 106⟩)]
private theorem check187 : (certs187.all fun (r,w) => w.check (F187*r) S187) = true := by decide +kernel
private theorem sBound187 : T187 < (S187+1)^2 := by decide +kernel
private theorem matches187 : (certs187.map Prod.fst) = cores (exps187.map Prod.fst) := by decide +kernel
private theorem T_eq_187 : divProd 187 = T187 := by decide +kernel
private theorem fact_187_checked : F187*T187 = factorial 187 := by
  change F187*T187 = factFrom 1 0 (100+87)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_187 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 187) : factorial 187/Q+1 ≠ y^2 := by
  rw [T_eq_187] at hd
  exact exclude exps187 certs187 fact_187_checked (by decide +kernel) (by decide +kernel)
    sBound187 matches187 check187 hQ hd
#print axioms exclude_187
private def F188 : Nat := 0xb206e64838548210163056033fd9b8bca41597027e5706a078217f9ff2c3883407cf8d7aac506a3811525a9425c9011c58be7eb42043b6c05801c4a9ceb5980b3742ecf67224f61d97e51a3b2997033a73b0e2912c6070bc0dcab71615a9cc176b4d74fffe1508262443520e912a4761d91ad4aed54e51e00000000000000000000000000000000000000000000
private def T188 : Nat := 6644672
private def S188 : Nat := 2577
private def exps188 : List (Nat × Nat) := [(2, 6), (47, 3)]
private def certs188 : List (Nat × Gap) := [(1,⟨rootFrom (F188*1) (3581646799 <<< 534) 16, 1879, 2043, 1478, 1607⟩), (47,⟨rootFrom (F188*47) (3069316669 <<< 537) 16, 243, 661, 754, 2051⟩), (2,⟨rootFrom (F188*2) (2532606739 <<< 535) 16, 1557, 2279, 248, 363⟩), (94,⟨rootFrom (F188*94) (2170334630 <<< 538) 16, 1775, 2149, 2074, 2511⟩)]
private theorem check188 : (certs188.all fun (r,w) => w.check (F188*r) S188) = true := by decide +kernel
private theorem sBound188 : T188 < (S188+1)^2 := by decide +kernel
private theorem matches188 : (certs188.map Prod.fst) = cores (exps188.map Prod.fst) := by decide +kernel
private theorem T_eq_188 : divProd 188 = T188 := by decide +kernel
private theorem fact_188_checked : F188*T188 = factorial 188 := by
  change F188*T188 = factFrom 1 0 (100+88)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_188 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 188) : factorial 188/Q+1 ≠ y^2 := by
  rw [T_eq_188] at hd
  exact exclude exps188 certs188 fact_188_checked (by decide +kernel) (by decide +kernel)
    sBound188 matches188 check188 hQ hd
#print axioms exclude_188
theorem band_179_189 {n Q y : Nat} (lo : 179 ≤ n) (hi : n < 189) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn179 : n=179
  · subst n; exact exclude_179 hQ hd
  by_cases hn180 : n=180
  · subst n; exact exclude_180 hQ hd
  by_cases hn181 : n=181
  · subst n; exact exclude_181 hQ hd
  by_cases hn182 : n=182
  · subst n; exact exclude_182 hQ hd
  by_cases hn183 : n=183
  · subst n; exact exclude_183 hQ hd
  by_cases hn184 : n=184
  · subst n; exact exclude_184 hQ hd
  by_cases hn185 : n=185
  · subst n; exact exclude_185 hQ hd
  by_cases hn186 : n=186
  · subst n; exact exclude_186 hQ hd
  by_cases hn187 : n=187
  · subst n; exact exclude_187 hQ hd
  by_cases hn188 : n=188
  · subst n; exact exclude_188 hQ hd
  omega
end KihelFarey
