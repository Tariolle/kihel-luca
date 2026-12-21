module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F239 : Nat := 0x1d6c467e25c6849f0c3abed6f386dd82ba4aa73a410087fe81d1c16195383150da328b5b882d146ecca02a387300ee7e4225bb85dc097423e66e6b54b793fb0a5d812d09e8a67c795dac774a1e56876f3d901902238a3359e9176524f76bc037d13011126efedcabe58f6c20c2e4d1092151c2a16d2167decb8cc1a507b85fabb2e3c36dadf4dfb590c65b53126f2d68ae954f9f83192d0610eb63ec7acadf1c015459ff0000000000000000000000000000000000000000000000000000000000
private def T239 : Nat := 239
private def S239 : Nat := 15
private def exps239 : List (Nat × Nat) := [(239, 1)]
private def certs239 : List (Nat × Gap) := [(1,⟨rootFrom (F239*1) (2912144937 <<< 739) 16, 3, 13, 1, 4⟩), (239,⟨rootFrom (F239*239) (2813791761 <<< 743) 16, 7, 8, 8, 9⟩)]
private theorem check239 : (certs239.all fun (r,w) => w.check (F239*r) S239) = true := by decide +kernel
private theorem sBound239 : T239 < (S239+1)^2 := by decide +kernel
private theorem matches239 : (certs239.map Prod.fst) = cores (exps239.map Prod.fst) := by decide +kernel
private theorem T_eq_239 : divProd 239 = T239 := by decide +kernel
private theorem fact_239_checked : F239*T239 = factorial 239 := by
  change F239*T239 = factFrom 1 0 (200+39)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_239 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 239) : factorial 239/Q+1 ≠ y^2 := by
  rw [T_eq_239] at hd
  exact exclude exps239 certs239 fact_239_checked (by decide +kernel) (by decide +kernel)
    sBound239 matches239 check239 hQ hd
#print axioms exclude_239
private def F240 : Nat := 0x311a36868c2ee862a66c9b81aaf239928f61e9fd1e9972872dc37106488271f244c77ac0b68e80884d1ccca7e8678dc1d987f54fb8b408582b08940a621cf55adc9865308a9d4090117980cb831c39105b1201ec98206dc10478ee8e13c8706be4be399171a1f01251583962218b14ace082e7eb781ca5a462ebcd46575d7adfa085417e932878132133e566bb45f2d8a2b34acd81a657c9e17e4d24622cad45f0000000000000000000000000000000000000000000000000
private def T240 : Nat := 634033809653760000000000
private def S240 : Nat := 796262400000
private def exps240 : List (Nat × Nat) := [(2, 40), (3, 10), (5, 10)]
private def certs240 : List (Nat × Gap) := [(1,⟨rootFrom (F240*1) (3762020951 <<< 707) 16, 228467856369, 391056681926, 451840583153, 773392292533⟩), (5,⟨rootFrom (F240*5) (4206067290 <<< 708) 16, 370785018810, 789553802741, 256172688191, 545497012713⟩), (3,⟨rootFrom (F240*3) (3258005714 <<< 708) 16, 532780567325, 688310116266, 85025378336, 109846025995⟩), (15,⟨rootFrom (F240*15) (3642561123 <<< 709) 16, 175378326069, 685328673071, 35326289294, 138045102317⟩), (2,⟨rootFrom (F240*2) (2660150526 <<< 708) 16, 36657553337, 92275679219, 279908055568, 704594376743⟩), (10,⟨rootFrom (F240*10) (2974138703 <<< 709) 16, 318220929470, 326748799369, 757162380499, 777453259179⟩), (6,⟨rootFrom (F240*6) (2303757933 <<< 709) 16, 579909441573, 631512352502, 195188994467, 212557775821⟩), (30,⟨rootFrom (F240*30) (2575679671 <<< 710) 16, 474154119088, 770017318991, 381575015295, 619670605913⟩)]
private theorem check240 : (certs240.all fun (r,w) => w.check (F240*r) S240) = true := by decide +kernel
private theorem sBound240 : T240 < (S240+1)^2 := by decide +kernel
private theorem matches240 : (certs240.map Prod.fst) = cores (exps240.map Prod.fst) := by decide +kernel
private theorem T_eq_240 : divProd 240 = T240 := by decide +kernel
private theorem fact_240_checked : F240*T240 = factorial 240 := by
  change F240*T240 = factFrom 1 0 (200+40)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_240 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 240) : factorial 240/Q+1 ≠ y^2 := by
  rw [T_eq_240] at hd
  exact exclude exps240 certs240 fact_240_checked (by decide +kernel) (by decide +kernel)
    sBound240 matches240 check240 hQ hd
#print axioms exclude_240
private def F241 : Nat := 0x19c09472c8f0107374a42aa802853a403b2cf6fd6c848707317fa65178aa7ea9d3f9dd18ccdff4b239f8eef4082800bd61c52670d8e60636abdf04d0d5ecf4e8c276df7b7c303751f98cc3284f2d9be9ccd1eee36f3b2591e19309f6aacdbeecda8721f13245f104339bd7936c9465350db99f6969940cf97007e23c8111cf3c3742793c2f11230cda069c4e65526eae6f4d8f008cae38f81f2f06252a392fe672e9e404bff00000000000000000000000000000000000000000000000000000000000
private def T241 : Nat := 241
private def S241 : Nat := 15
private def exps241 : List (Nat × Nat) := [(241, 1)]
private def certs241 : List (Nat × Gap) := [(1,⟨rootFrom (F241*1) (2724442158 <<< 747) 16, 2, 15, 1, 7⟩), (241,⟨rootFrom (F241*241) (2643419751 <<< 751) 16, 9, 14, 2, 3⟩)]
private theorem check241 : (certs241.all fun (r,w) => w.check (F241*r) S241) = true := by decide +kernel
private theorem sBound241 : T241 < (S241+1)^2 := by decide +kernel
private theorem matches241 : (certs241.map Prod.fst) = cores (exps241.map Prod.fst) := by decide +kernel
private theorem T_eq_241 : divProd 241 = T241 := by decide +kernel
private theorem fact_241_checked : F241*T241 = factorial 241 := by
  change F241*T241 = factFrom 1 0 (200+41)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_241 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 241) : factorial 241/Q+1 ≠ y^2 := by
  rw [T_eq_241] at hd
  exact exclude exps241 certs241 fact_241_checked (by decide +kernel) (by decide +kernel)
    sBound241 matches241 check241 hQ hd
#print axioms exclude_241
private def F242 : Nat := 0x1b21269708743d2efc71b4e27167f749239b068abdaea3443be8c2a80b2860eda917500c6b12ecc3f0e84fd18a627ab881fef4c21185c2bd0c6b2a16e06c11c2d538e180ac3c18c6f6908c68ec05dfc0e2f6dd10adf8af1fb9570aeefb50086130a1a9befdddba892377a450d258507647255c97f711157bed9170fc051d06972d3936437e775cc137605d9b196ad38b82364137acb369d83137ad16fa8fb834acbecbe0fc0000000000000000000000000000000000000000000000000000000000
private def T242 : Nat := 14172488
private def S242 : Nat := 3764
private def exps242 : List (Nat × Nat) := [(2, 3), (11, 6)]
private def certs242 : List (Nat × Gap) := [(1,⟨rootFrom (F242*1) (2796344860 <<< 743) 16, 89, 394, 794, 3515⟩), (11,⟨rootFrom (F242*11) (2318606671 <<< 745) 16, 645, 902, 2063, 2885⟩), (2,⟨rootFrom (F242*2) (3954628826 <<< 743) 16, 1333, 2777, 1321, 2752⟩), (22,⟨rootFrom (F242*22) (3279005000 <<< 745) 16, 950, 3671, 81, 313⟩)]
private theorem check242 : (certs242.all fun (r,w) => w.check (F242*r) S242) = true := by decide +kernel
private theorem sBound242 : T242 < (S242+1)^2 := by decide +kernel
private theorem matches242 : (certs242.map Prod.fst) = cores (exps242.map Prod.fst) := by decide +kernel
private theorem T_eq_242 : divProd 242 = T242 := by decide +kernel
private theorem fact_242_checked : F242*T242 = factorial 242 := by
  change F242*T242 = factFrom 1 0 (200+42)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_242 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 242) : factorial 242/Q+1 ≠ y^2 := by
  rw [T_eq_242] at hd
  exact exclude exps242 certs242 fact_242_checked (by decide +kernel) (by decide +kernel)
    sBound242 matches242 check242 hQ hd
#print axioms exclude_242
private def F243 : Nat := 0x196f69cd96f197676cec598f690d313b41b7af744f644f4705763128517d127bdf2a6e32c47299a3fe28a1af7d49f6b2d6cd0a852d9cb1d175f39e7c1be7b611eb744dcd5000e785d175260bed8638d440e019b50cff02c44878dae6d50d3fce7d7f26f7169d4e2e8cc6c6faaa00797fd725a5962d93cf7165653c60244c793167451e7fa5a9aca95d90a1fea81d31855100ab63c8b4bf9102bca0d58117832fe5a3afda57e00000000000000000000000000000000000000000000000000000000000
private def T243 : Nat := 14348907
private def S243 : Nat := 3787
private def exps243 : List (Nat × Nat) := [(3, 15)]
private def certs243 : List (Nat × Gap) := [(1,⟨rootFrom (F243*1) (2707618811 <<< 747) 16, 167, 849, 680, 3457⟩), (3,⟨rootFrom (F243*3) (2344866674 <<< 748) 16, 1043, 3474, 130, 433⟩)]
private theorem check243 : (certs243.all fun (r,w) => w.check (F243*r) S243) = true := by decide +kernel
private theorem sBound243 : T243 < (S243+1)^2 := by decide +kernel
private theorem matches243 : (certs243.map Prod.fst) = cores (exps243.map Prod.fst) := by decide +kernel
private theorem T_eq_243 : divProd 243 = T243 := by decide +kernel
private theorem fact_243_checked : F243*T243 = factorial 243 := by
  change F243*T243 = factFrom 1 0 (200+43)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_243 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 243) : factorial 243/Q+1 ≠ y^2 := by
  rw [T_eq_243] at hd
  exact exclude exps243 certs243 fact_243_checked (by decide +kernel) (by decide +kernel)
    sBound243 matches243 check243 hQ hd
#print axioms exclude_243
private def F244 : Nat := 0x17f2328d7c296370d0ef60a03e2618233d7fb036af9784bb3d5a7727ebb172ff80289567d4e4268e7475f3d630337c086fd3515319cf1dea12dfe0b07cbf56339124ed102988a977075f7ff74a4f781cb235aaaa177c95d1bd2d4ca6819f2c8cd6a2be1d3038cf3394777ede183bdbea2b2baf63db628f6f2f1ed7551cdc0335d72f8bd6e863022e7eab33497be097f1bc63325c9fc08baba68a17fce884f749693be9ac4befda0000000000000000000000000000000000000000000000000000000000
private def T244 : Nat := 14526784
private def S244 : Nat := 3811
private def exps244 : List (Nat × Nat) := [(2, 6), (61, 3)]
private def certs244 : List (Nat × Gap) := [(1,⟨rootFrom (F244*1) (2627163635 <<< 751) 16, 1162, 3029, 745, 1942⟩), (61,⟨rootFrom (F244*61) (2564850491 <<< 754) 16, 375, 3532, 43, 405⟩), (2,⟨rootFrom (F244*2) (3715370443 <<< 751) 16, 2959, 3314, 1467, 1643⟩), (122,⟨rootFrom (F244*122) (3627246350 <<< 754) 16, 1218, 2101, 1807, 3117⟩)]
private theorem check244 : (certs244.all fun (r,w) => w.check (F244*r) S244) = true := by decide +kernel
private theorem sBound244 : T244 < (S244+1)^2 := by decide +kernel
private theorem matches244 : (certs244.map Prod.fst) = cores (exps244.map Prod.fst) := by decide +kernel
private theorem T_eq_244 : divProd 244 = T244 := by decide +kernel
private theorem fact_244_checked : F244*T244 = factorial 244 := by
  change F244*T244 = factFrom 1 0 (200+44)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_244 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 244) : factorial 244/Q+1 ≠ y^2 := by
  rw [T_eq_244] at hd
  exact exclude exps244 certs244 fact_244_checked (by decide +kernel) (by decide +kernel)
    sBound244 matches244 check244 hQ hd
#print axioms exclude_244
private def F245 : Nat := 0x16a33ebfe539ade3c4fa2e6a26c02c8433504920b4d1f8a1818d52311ce17d8dae0c4ec2f02ef841c85835606ba51fcc9655a9c3d8827e2bb87cc57ae0989c34fa5e5b964f95af347e5b2e3c263fe53a9fd82d00b57d97135f4214ef575d563d4ade185535c5c081ab774516a5cc658a2d6db5cfd658242f459235869bb0dfdddb13b5289742dcb486da09bdcd3260ecab09666ac636ddbf23bb4601c064302bdd6d470a4923c4800000000000000000000000000000000000000000000000000000000000
private def T245 : Nat := 14706125
private def S245 : Nat := 3834
private def exps245 : List (Nat × Nat) := [(5, 3), (7, 6)]
private def certs245 : List (Nat × Gap) := [(1,⟨rootFrom (F245*1) (2554381714 <<< 755) 16, 1982, 2911, 975, 1432⟩), (7,⟨rootFrom (F245*7) (3379129384 <<< 756) 16, 369, 1037, 1049, 2948⟩), (5,⟨rootFrom (F245*5) (2855885576 <<< 756) 16, 1, 2848, 1, 2847⟩), (35,⟨rootFrom (F245*35) (3777981503 <<< 757) 16, 2113, 3724, 644, 1135⟩)]
private theorem check245 : (certs245.all fun (r,w) => w.check (F245*r) S245) = true := by decide +kernel
private theorem sBound245 : T245 < (S245+1)^2 := by decide +kernel
private theorem matches245 : (certs245.map Prod.fst) = cores (exps245.map Prod.fst) := by decide +kernel
private theorem T_eq_245 : divProd 245 = T245 := by decide +kernel
private theorem fact_245_checked : F245*T245 = factorial 245 := by
  change F245*T245 = factFrom 1 0 (200+45)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_245 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 245) : factorial 245/Q+1 ≠ y^2 := by
  rw [T_eq_245] at hd
  exact exclude exps245 certs245 fact_245_checked (by decide +kernel) (by decide +kernel)
    sBound245 matches245 check245 hQ hd
#print axioms exclude_245
private def F246 : Nat := 0x165cdbb9590efa1ce0fdeae4f727e0df9483096c44a875c5c23d2291f8932cb7059273ddca921019d5b7ebe2a2e695d84147c029f05003a40afb599a40ffea312d9606ece7e1e2bdd1600a1feae57705673fbe9eb3d2fce5de8ec3a9e3856fb84f7b36512a27cb64a8a819a4722b0331bf28a40fc9124bf9f2d4fcd376ed79e4ae0c118074f9a5627d3ffea33959f43cfa9c061ad18d7ba821230db9b9d6dcc0d2ab8ac096f10e700000000000000000000000000000000000000000000000000000000000
private def T246 : Nat := 3662186256
private def S246 : Nat := 60516
private def exps246 : List (Nat × Nat) := [(2, 4), (3, 4), (41, 4)]
private def certs246 : List (Nat × Gap) := [(1,⟨rootFrom (F246*1) (2538822055 <<< 755) 16, 9489, 20561, 20033, 43408⟩), (41,⟨rootFrom (F246*41) (4064098258 <<< 757) 16, 36409, 55459, 10055, 15316⟩), (3,⟨rootFrom (F246*3) (2198684395 <<< 756) 16, 14813, 17500, 36925, 43623⟩), (123,⟨rootFrom (F246*123) (3519612335 <<< 758) 16, 10609, 41064, 8730, 33791⟩), (2,⟨rootFrom (F246*2) (3590436582 <<< 755) 16, 11281, 29458, 18294, 47771⟩), (82,⟨rootFrom (F246*82) (2873751438 <<< 758) 16, 26704, 42753, 24897, 39860⟩), (6,⟨rootFrom (F246*6) (3109409291 <<< 756) 16, 23628, 57623, 13055, 31838⟩), (246,⟨rootFrom (F246*246) (2488741749 <<< 759) 16, 44560, 57211, 2691, 3455⟩)]
private theorem check246 : (certs246.all fun (r,w) => w.check (F246*r) S246) = true := by decide +kernel
private theorem sBound246 : T246 < (S246+1)^2 := by decide +kernel
private theorem matches246 : (certs246.map Prod.fst) = cores (exps246.map Prod.fst) := by decide +kernel
private theorem T_eq_246 : divProd 246 = T246 := by decide +kernel
private theorem fact_246_checked : F246*T246 = factorial 246 := by
  change F246*T246 = factFrom 1 0 (200+46)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_246 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 246) : factorial 246/Q+1 ≠ y^2 := by
  rw [T_eq_246] at hd
  exact exclude exps246 certs246 fact_246_checked (by decide +kernel) (by decide +kernel)
    sBound246 matches246 check246 hQ hd
#print axioms exclude_246
private def F247 : Nat := 0x13c34680844ae8efd509b544694ea94ee36c1d31fcf82c326d82f0e46fb5c496e1f110d3785ddb2edca317c0736817582d70d541ff3aec4242c1ac1695f7de21f4bfe5440b86abbdb19d7a349bd35d0702a46389aa422d07a58b154027017daf1dd2de26b256ffafb826bcfd579445c0dbe0b46588856677a30673f443c4e9bd56b2b8df6864de96a3f07316fefda379ed52ad22b7689edc68388c77c8fbe40a94b31b844e59178dfb01000000000000000000000000000000000000000000000000000000000000
private def T247 : Nat := 61009
private def S247 : Nat := 247
private def exps247 : List (Nat × Nat) := [(13, 2), (19, 2)]
private def certs247 : List (Nat × Gap) := [(1,⟨rootFrom (F247*1) (2386679221 <<< 767) 16, 50, 227, 13, 59⟩), (19,⟨rootFrom (F247*19) (2600823383 <<< 769) 16, 5, 8, 152, 243⟩), (13,⟨rootFrom (F247*13) (2151323577 <<< 769) 16, 9, 148, 7, 115⟩), (247,⟨rootFrom (F247*247) (2344350517 <<< 771) 16, 39, 92, 92, 217⟩)]
private theorem check247 : (certs247.all fun (r,w) => w.check (F247*r) S247) = true := by decide +kernel
private theorem sBound247 : T247 < (S247+1)^2 := by decide +kernel
private theorem matches247 : (certs247.map Prod.fst) = cores (exps247.map Prod.fst) := by decide +kernel
private theorem T_eq_247 : divProd 247 = T247 := by decide +kernel
private theorem fact_247_checked : F247*T247 = factorial 247 := by
  change F247*T247 = factFrom 1 0 (200+47)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_247 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 247) : factorial 247/Q+1 ≠ y^2 := by
  rw [T_eq_247] at hd
  exact exclude exps247 certs247 fact_247_checked (by decide +kernel) (by decide +kernel)
    sBound247 matches247 check247 hQ hd
#print axioms exclude_247
private def F248 : Nat := 0x143c722c317ea39bdac7c92cd9aaec9e1ef00272a45171d67c3995adcc4bd090339beb405ba3ac21491994a256d6fddfef62e0a36e3394f925a4ad4ad9661cdc1080a82352ca6015639c5451a686dac9752302d561a1080a5c490970f276ec330d82b421bcb1f1d6ec74bad6cb36e1239cb2f3db04f58e96f8ae5c110bbd918f64823287627e92a984b3c755e74323c1b3421ba61bd25e858a80d4d17f30f6797228a59c76b46e8948278000000000000000000000000000000000000000000000000000000000
private def T248 : Nat := 3782742016
private def S248 : Nat := 61504
private def exps248 : List (Nat × Nat) := [(2, 12), (31, 4)]
private def certs248 : List (Nat × Gap) := [(1,⟨rootFrom (F248*1) (2415090817 <<< 763) 16, 23661, 38782, 22888, 37515⟩), (31,⟨rootFrom (F248*31) (3361664146 <<< 765) 16, 159, 229, 42637, 61408⟩), (2,⟨rootFrom (F248*2) (3415454188 <<< 763) 16, 2512, 13255, 9495, 50102⟩), (62,⟨rootFrom (F248*62) (2377055514 <<< 766) 16, 15555, 20497, 34588, 45577⟩)]
private theorem check248 : (certs248.all fun (r,w) => w.check (F248*r) S248) = true := by decide +kernel
private theorem sBound248 : T248 < (S248+1)^2 := by decide +kernel
private theorem matches248 : (certs248.map Prod.fst) = cores (exps248.map Prod.fst) := by decide +kernel
private theorem T_eq_248 : divProd 248 = T248 := by decide +kernel
private theorem fact_248_checked : F248*T248 = factorial 248 := by
  change F248*T248 = factFrom 1 0 (200+48)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_248 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 248) : factorial 248/Q+1 ≠ y^2 := by
  rw [T_eq_248] at hd
  exact exclude exps248 certs248 fact_248_checked (by decide +kernel) (by decide +kernel)
    sBound248 matches248 check248 hQ hd
#print axioms exclude_248
theorem band_239_249 {n Q y : Nat} (lo : 239 ≤ n) (hi : n < 249) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn239 : n=239
  · subst n; exact exclude_239 hQ hd
  by_cases hn240 : n=240
  · subst n; exact exclude_240 hQ hd
  by_cases hn241 : n=241
  · subst n; exact exclude_241 hQ hd
  by_cases hn242 : n=242
  · subst n; exact exclude_242 hQ hd
  by_cases hn243 : n=243
  · subst n; exact exclude_243 hQ hd
  by_cases hn244 : n=244
  · subst n; exact exclude_244 hQ hd
  by_cases hn245 : n=245
  · subst n; exact exclude_245 hQ hd
  by_cases hn246 : n=246
  · subst n; exact exclude_246 hQ hd
  by_cases hn247 : n=247
  · subst n; exact exclude_247 hQ hd
  by_cases hn248 : n=248
  · subst n; exact exclude_248 hQ hd
  omega
end KihelFarey
