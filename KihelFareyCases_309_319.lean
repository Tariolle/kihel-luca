module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F309 : Nat := 0x80bbeece415e95ef42fc0b47c387ab44afa3159df03a1a1c9a15cd1b3ac7144ee874232b5764ad09594cdaaa9774de483cf3733ee480941cbf7aad66a5d6e0d5792dfa583a1660696348fc27f308b6c3910896252b3b29a4133674d70e62f37effe92552de863d2a0ab1ab37680bb1c8db1e90548d1e0422c8ebdc31d992e0f899b165d96b6b81567df22d35a8659e79dffd8ddf1ef206a4d19ff0e262adc555b53e284804fa06acc254a162470ef5f610af4d5a8ee29c36820b1b2f2d7740e0ff7b406300190da2118be6f2cc4845996f6dd097846bc443ed37e3a7c08838cff0000000000000000000000000000000000000000000000000000000000000000000000000000
private def T309 : Nat := 95481
private def S309 : Nat := 309
private def exps309 : List (Nat × Nat) := [(3, 2), (103, 2)]
private def certs309 : List (Nat × Gap) := [(1,⟨rootFrom (F309*1) (3045697035 <<< 1018) 16, 271, 309, 107, 122⟩), (103,⟨rootFrom (F309*103) (3863806119 <<< 1021) 16, 131, 199, 79, 120⟩), (3,⟨rootFrom (F309*3) (2637651005 <<< 1019) 16, 179, 307, 7, 12⟩), (309,⟨rootFrom (F309*309) (3346154254 <<< 1022) 16, 31, 71, 131, 300⟩)]
private theorem check309 : (certs309.all fun (r,w) => w.check (F309*r) S309) = true := by decide +kernel
private theorem sBound309 : T309 < (S309+1)^2 := by decide +kernel
private theorem matches309 : (certs309.map Prod.fst) = cores (exps309.map Prod.fst) := by decide +kernel
private theorem T_eq_309 : divProd 309 = T309 := by decide +kernel
private theorem fact_309_checked : F309*T309 = factorial 309 := by
  change F309*T309 = factFrom 1 0 (300+9)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_309 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 309) : factorial 309/Q+1 ≠ y^2 := by
  rw [T_eq_309] at hd
  exact exclude exps309 certs309 fact_309_checked (by decide +kernel) (by decide +kernel)
    sBound309 matches309 check309 hQ hd
#print axioms exclude_309
private def F310 : Nat := 0x699fec4e8d2a113052b80915de7626fb73967b5f0ef86ebea253b7cd116e150877efc20ed173641263321a2eb71bfa0c6365f461e34bc9002d41b1ceb1e2b18baa396c95f930fb2306d5f1da6f08eade4e8c2e0dcb68d6b725e5ff822e72fa310615c5e224f6758bd4a5fbb199189aa2c930eadbccb9eab776aa30cacac91477cd7dc4d41fc09c27e665258988aed87aab056aee20d4edcbd0f838a84b5b08b3d974a7d20fbf64a87b0f86fa423fea99fdd624bcb4f3f96e8be966b7e5e875fb37229cfb8b6f003523dceb64b11fe5c92548009c2c04c84210f42b113d76961a000000000000000000000000000000000000000000000000000000000000000000000000000
private def T310 : Nat := 9235210000
private def S310 : Nat := 96100
private def exps310 : List (Nat × Nat) := [(2, 4), (5, 4), (31, 4)]
private def certs310 : List (Nat × Gap) := [(1,⟨rootFrom (F310*1) (2758815275 <<< 1014) 16, 38495, 94929, 5369, 13240⟩), (31,⟨rootFrom (F310*31) (3840108342 <<< 1016) 16, 34482, 35779, 61387, 63696⟩), (5,⟨rootFrom (F310*5) (3084449246 <<< 1015) 16, 22733, 55192, 31865, 77363⟩), (155,⟨rootFrom (F310*155) (4293371647 <<< 1017) 16, 33609, 90383, 30716, 82603⟩), (2,⟨rootFrom (F310*2) (3901553977 <<< 1014) 16, 3111, 66256, 3898, 83017⟩), (62,⟨rootFrom (F310*62) (2715366650 <<< 1017) 16, 14404, 20611, 54091, 77400⟩), (10,⟨rootFrom (F310*10) (2181034978 <<< 1016) 16, 33267, 45506, 47162, 64513⟩), (310,⟨rootFrom (F310*310) (3035872206 <<< 1018) 16, 58831, 69609, 24885, 29444⟩)]
private theorem check310 : (certs310.all fun (r,w) => w.check (F310*r) S310) = true := by decide +kernel
private theorem sBound310 : T310 < (S310+1)^2 := by decide +kernel
private theorem matches310 : (certs310.map Prod.fst) = cores (exps310.map Prod.fst) := by decide +kernel
private theorem T_eq_310 : divProd 310 = T310 := by decide +kernel
private theorem fact_310_checked : F310*T310 = factorial 310 := by
  change F310*T310 = factFrom 1 0 (300+10)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_310 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 310) : factorial 310/Q+1 ≠ y^2 := by
  rw [T_eq_310] at hd
  exact exclude exps310 certs310 fact_310_checked (by decide +kernel) (by decide +kernel)
    sBound310 matches310 check310 hQ hd
#print axioms exclude_310
private def F311 : Nat := 0xe31e5238a719ba52a8b37162a0a09984685777218a52dd31a18eb10b9475dbdb4f01ba7cd04e6079b1ebd881b33bcd33b449fcd8826ab769696395c7d0162c6577c2d819da3d0aad844dbc3d1ae4e7cee438f8f6bfb58c1edc6533feae1d2a47792727fa15f94ac0c0f3e6bef6a1aa348f8b35a9faa7177fa88d3a1c33b115e3d8c0b63788b06f60025418a96eeaa5d50b1cda9b3c961de55502272ecdd83c4d23d52ee5604561838732c69474009926dbbc62ff2794b80d53ffea1e72bc16f59f1092996caf05376b819c38d344141fffa19895db218389936ce9418478e2aa3f9287a0000000000000000000000000000000000000000000000000000000000000000000000000000
private def T311 : Nat := 311
private def S311 : Nat := 17
private def exps311 : List (Nat × Nat) := [(311, 1)]
private def certs311 : List (Nat × Gap) := [(1,⟨rootFrom (F311*1) (4045442930 <<< 1030) 16, 11, 13, 6, 7⟩), (311,⟨rootFrom (F311*311) (2229442599 <<< 1035) 16, 9, 17, 8, 15⟩)]
private theorem check311 : (certs311.all fun (r,w) => w.check (F311*r) S311) = true := by decide +kernel
private theorem sBound311 : T311 < (S311+1)^2 := by decide +kernel
private theorem matches311 : (certs311.map Prod.fst) = cores (exps311.map Prod.fst) := by decide +kernel
private theorem T_eq_311 : divProd 311 = T311 := by decide +kernel
private theorem fact_311_checked : F311*T311 = factorial 311 := by
  change F311*T311 = factFrom 1 0 (300+11)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_311 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 311) : factorial 311/Q+1 ≠ y^2 := by
  rw [T_eq_311] at hd
  exact exclude exps311 certs311 fact_311_checked (by decide +kernel) (by decide +kernel)
    sBound311 matches311 check311 hQ hd
#print axioms exclude_311
private def F312 : Nat := 0x4515378177a7b02ec69f7dfb1a7f5ad10594e86012fcdb2b8ed7802f2c9088833e7eb2762fc3613f7e27928e5eb94f9b7216426756e77c4cc5265c3c1a7f0cf1fe8f15133bcd2112286204c708a0a3dfa60ac3a395a4103e9669eba444aec059f3bae571dab1f7a7d5a6e68b79f8384ff99fa16e6a956c761b4ce922fa3ef4ec995813bf13393121902472405b6a26a0dcc35b0913a84a81988c954344612838e5ad37834e5dc46955dd068556747414488b6792e2a191db3965aaebc97c02e0e02057d942b552175ce5c4aac2acddb49666e8057f3f590b50c4a000d75f0f5d00000000000000000000000000000000000000000000000000000000000000000000000
private def T312 : Nat := 89791815397090000896
private def S312 : Nat := 9475854336
private def exps312 : List (Nat × Nat) := [(2, 24), (3, 8), (13, 8)]
private def certs312 : List (Nat × Gap) := [(1,⟨rootFrom (F312*1) (2231131102 <<< 1006) 16, 2596004261, 3977269232, 4331899605, 6636788419⟩), (13,⟨rootFrom (F312*13) (4022228795 <<< 1007) 16, 478940488, 5677795841, 656780185, 7786069243⟩), (3,⟨rootFrom (F312*3) (3864432427 <<< 1006) 16, 1545596469, 2885876635, 5029610839, 9391090556⟩), (39,⟨rootFrom (F312*39) (3483352316 <<< 1008) 16, 1528712149, 6921233498, 1736989386, 7864207223⟩), (2,⟨rootFrom (F312*2) (3155295864 <<< 1006) 16, 5675947460, 9009987827, 350754323, 556786722⟩), (26,⟨rootFrom (F312*26) (2844145257 <<< 1008) 16, 1072095268, 9472263083, 162724567, 1437717295⟩), (6,⟨rootFrom (F312*6) (2732566375 <<< 1007) 16, 106970748, 7404941681, 100049765, 6925843643⟩), (78,⟨rootFrom (F312*78) (2463102044 <<< 1009) 16, 1333414832, 4446968599, 2539527431, 8469381374⟩)]
private theorem check312 : (certs312.all fun (r,w) => w.check (F312*r) S312) = true := by decide +kernel
private theorem sBound312 : T312 < (S312+1)^2 := by decide +kernel
private theorem matches312 : (certs312.map Prod.fst) = cores (exps312.map Prod.fst) := by decide +kernel
private theorem T_eq_312 : divProd 312 = T312 := by decide +kernel
private theorem fact_312_checked : F312*T312 = factorial 312 := by
  change F312*T312 = factFrom 1 0 (300+12)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_312 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 312) : factorial 312/Q+1 ≠ y^2 := by
  rw [T_eq_312] at hd
  exact exclude exps312 certs312 fact_312_checked (by decide +kernel) (by decide +kernel)
    sBound312 matches312 check312 hQ hd
#print axioms exclude_312
private def F313 : Nat := 0x15044fcac71284fa63256ee788ee2c84bd29cc01a60d5000f63bb4c91ad27202c8cd207249c4a8b472e35b8e6c86722a9f5872ba46fd810deca51b9db7f4f546b9b79340506e730b7384b381c58b9ba568a577a5d1587c41e1140b723abba9e812298c1687e58c175b3af1e3bed190c09222794cc53653502ba8659719168c8f1010413c9e9197a669e7293239c80dad7961c108aa78c22f37404d813843590081675bb170cb1b988c5446593fc6082c15086c472d79269217bc67f9a64d00bde5a2a818db8b2823135e43e55028c63ec007439f2a01976c8c98ed8bb492b1b59216feb5e1d00000000000000000000000000000000000000000000000000000000000000000000000000000
private def T313 : Nat := 313
private def S313 : Nat := 17
private def exps313 : List (Nat × Nat) := [(313, 1)]
private def certs313 : List (Nat × Gap) := [(1,⟨rootFrom (F313*1) (2461237987 <<< 1039) 16, 16, 17, 1, 1⟩), (313,⟨rootFrom (F313*313) (2721484064 <<< 1043) 16, 7, 9, 11, 14⟩)]
private theorem check313 : (certs313.all fun (r,w) => w.check (F313*r) S313) = true := by decide +kernel
private theorem sBound313 : T313 < (S313+1)^2 := by decide +kernel
private theorem matches313 : (certs313.map Prod.fst) = cores (exps313.map Prod.fst) := by decide +kernel
private theorem T_eq_313 : divProd 313 = T313 := by decide +kernel
private theorem fact_313_checked : F313*T313 = factorial 313 := by
  change F313*T313 = factFrom 1 0 (300+13)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_313 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 313) : factorial 313/Q+1 ≠ y^2 := by
  rw [T_eq_313] at hd
  exact exclude exps313 certs313 fact_313_checked (by decide +kernel) (by decide +kernel)
    sBound313 matches313 check313 hQ hd
#print axioms exclude_313
private def F314 : Nat := 0x14f32d4bc32d5d6bbae1a52ce9836d99837da3685e97de6c939d59b6872b74e8afb403ceddea59e66bfffbe05075b64977b44b3a7fd59022432081706022a63a455adcf92deee9b5cf4721d070f112ff60f9baef7b12e77abd4dddc0f2cd0099e12fefec106e998144ed4e0fdc6063735213b05a62bfef9536eeca5cbb400e8e9b6d254f2d8dde18d6d06978fee594f8be4b6e133cae2ed07e0152264fba2a3f47ebebb4f3b2009a82194e470750d0b4e8f0c0b91750d0d7bdfa954cd43e151f206b83b06bf72590365d265446ef9310e4eb8571d101962061c13488d088718d0b1a2ed105c80000000000000000000000000000000000000000000000000000000000000000000000000000
private def T314 : Nat := 98596
private def S314 : Nat := 314
private def exps314 : List (Nat × Nat) := [(2, 2), (157, 2)]
private def certs314 : List (Nat × Gap) := [(1,⟨rootFrom (F314*1) (2457315693 <<< 1039) 16, 222, 311, 5, 7⟩), (157,⟨rootFrom (F314*157) (3848759673 <<< 1042) 16, 37, 89, 116, 279⟩), (2,⟨rootFrom (F314*2) (3475169180 <<< 1039) 16, 57, 203, 41, 146⟩), (314,⟨rootFrom (F314*314) (2721484064 <<< 1043) 16, 193, 246, 244, 311⟩)]
private theorem check314 : (certs314.all fun (r,w) => w.check (F314*r) S314) = true := by decide +kernel
private theorem sBound314 : T314 < (S314+1)^2 := by decide +kernel
private theorem matches314 : (certs314.map Prod.fst) = cores (exps314.map Prod.fst) := by decide +kernel
private theorem T_eq_314 : divProd 314 = T314 := by decide +kernel
private theorem fact_314_checked : F314*T314 = factorial 314 := by
  change F314*T314 = factFrom 1 0 (300+14)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_314 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 314) : factorial 314/Q+1 ≠ y^2 := by
  rw [T_eq_314] at hd
  exact exclude exps314 certs314 fact_314_checked (by decide +kernel) (by decide +kernel)
    sBound314 matches314 check314 hQ hd
#print axioms exclude_314
private def F315 : Nat := 0xb2c8b1f442232f39cccc3c6160c6ea7bef72113067a5f73cf2484c497b4d3c2c517264baddce049537106df316554632959c353753abbc8de02738959c29e10f5b9333df1b183d1d6e65b5de10fdb7f111c4a875762f1159015cc87dd1c890b5ea2197a2fcdc432f5bb0f684c201fbac0fcc946ac97453e36bba7a5f6739d043878b825e9230cba748e2fc492435f256f02ac90426b16121fb6c596541e770d7f48746f42d396a4278777a44790657419c8b41ea14e29f8a99029dfbe906459651c4a04184205824b6abb3ff29d8c4c309c60aa0f87f610191da62ff7c33a82037c600000000000000000000000000000000000000000000000000000000000000000000000000000
private def T315 : Nat := 976929722015625
private def S315 : Nat := 31255875
private def exps315 : List (Nat × Nat) := [(3, 12), (5, 6), (7, 6)]
private def certs315 : List (Nat × Gap) := [(1,⟨rootFrom (F315*1) (3589253739 <<< 1026) 16, 14900964, 28033753, 3092689, 5818394⟩), (7,⟨rootFrom (F315*7) (2374068196 <<< 1028) 16, 1544613, 4753871, 9498935, 29234968⟩), (5,⟨rootFrom (F315*5) (4012907674 <<< 1027) 16, 17067990, 30807089, 12849059, 23192075⟩), (35,⟨rootFrom (F315*35) (2654288935 <<< 1029) 16, 2397107, 2947431, 24873546, 30583975⟩), (3,⟨rootFrom (F315*3) (3108384918 <<< 1027) 16, 6245662, 25192547, 3015101, 12161733⟩), (21,⟨rootFrom (F315*21) (4112006736 <<< 1028) 16, 20693573, 22766153, 13659158, 15027201⟩), (15,⟨rootFrom (F315*15) (3475279989 <<< 1028) 16, 1257300, 10423961, 2765141, 22925095⟩), (105,⟨rootFrom (F315*105) (2298681647 <<< 1030) 16, 10570979, 25832889, 5950440, 14541421⟩)]
private theorem check315 : (certs315.all fun (r,w) => w.check (F315*r) S315) = true := by decide +kernel
private theorem sBound315 : T315 < (S315+1)^2 := by decide +kernel
private theorem matches315 : (certs315.map Prod.fst) = cores (exps315.map Prod.fst) := by decide +kernel
private theorem T_eq_315 : divProd 315 = T315 := by decide +kernel
private theorem fact_315_checked : F315*T315 = factorial 315 := by
  change F315*T315 = factFrom 1 0 (300+15)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_315 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 315) : factorial 315/Q+1 ≠ y^2 := by
  rw [T_eq_315] at hd
  exact exclude exps315 certs315 fact_315_checked (by decide +kernel) (by decide +kernel)
    sBound315 matches315 check315 hQ hd
#print axioms exclude_315
private def F316 : Nat := 0x1973f396dbe6314bf7c98b9b1a779cd873d809bb1042e7a6057e917f39d9d1e09faf6cbf366541b8aa69ccade85ab1632ce335d6bb01b85c0e6d8e28d34cbfc395900721080abb50c1e203fc651ad846ec3136c6cf2388942bf7b6f1bea638f7922257786672c6f9eee677162791d7fb5b95a13a5b0f04c00b54e9ec718666fb8a2529832125319b1f375b67a416399021a74495a548d6bb92756bae539b9b8f7bc62305d377a7c7cc76f7e503a1fd1ac0ef5f8581f2565cfca33bd78427e42496f4a6822bbd8260de4ed2c377a58c38a259a9a41e58e3f9c6c1e3519e5b3bd14879eb85943eb60000000000000000000000000000000000000000000000000000000000000000000000000000
private def T316 : Nat := 31554496
private def S316 : Nat := 5617
private def exps316 : List (Nat × Nat) := [(2, 6), (79, 3)]
private def certs316 : List (Nat × Gap) := [(1,⟨rootFrom (F316*1) (2708562204 <<< 1043) 16, 689, 4997, 99, 718⟩), (79,⟨rootFrom (F316*79) (3009278432 <<< 1046) 16, 3059, 5074, 419, 695⟩), (2,⟨rootFrom (F316*2) (3830485403 <<< 1043) 16, 162, 1105, 715, 4877⟩), (158,⟨rootFrom (F316*158) (4255762372 <<< 1046) 16, 548, 2509, 873, 3997⟩)]
private theorem check316 : (certs316.all fun (r,w) => w.check (F316*r) S316) = true := by decide +kernel
private theorem sBound316 : T316 < (S316+1)^2 := by decide +kernel
private theorem matches316 : (certs316.map Prod.fst) = cores (exps316.map Prod.fst) := by decide +kernel
private theorem T_eq_316 : divProd 316 = T316 := by decide +kernel
private theorem fact_316_checked : F316*T316 = factorial 316 := by
  change F316*T316 = factFrom 1 0 (300+16)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_316 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 316) : factorial 316/Q+1 ≠ y^2 := by
  rw [T_eq_316] at hd
  exact exclude exps316 certs316 fact_316_checked (by decide +kernel) (by decide +kernel)
    sBound316 matches316 check316 hQ hd
#print axioms exclude_316
private def F317 : Nat := 0x2fdf2a7b73584f26110ab6fba8f4c904c34ae9f72dbad1966ad3f74ee0f27a62405dcc6016a2cbee7d352a3772a379229707dafdbbeb2179d59bd1902d3f58a82ecf29c48253cd22c893627ea73950174e1124b5c5cc650bac3cafbae69239e3333f6a7300f12dd7493041a8b14ea78f6ed5a983550cbc6f612005d155596836e6a7da76326a27ef306359c02aa753e622a78c7892e4816c3b5aab95589c49c10a2b5cd56064cb55c2009e47a0c7de1d5e30863045f1e529f621d3581cbd15f14851a59e119bb6d3c805909ba5cb22bcf16af2951e1aafd082702055fd3db7fe6397dc75955c3d467a800000000000000000000000000000000000000000000000000000000000000000000000000000
private def T317 : Nat := 317
private def S317 : Nat := 17
private def exps317 : List (Nat × Nat) := [(317, 1)]
private def certs317 : List (Nat × Gap) := [(1,⟨rootFrom (F317*1) (3714578065 <<< 1055) 16, 0, 1, 1, 17⟩), (317,⟨rootFrom (F317*317) (4133511386 <<< 1059) 16, 9, 13, 7, 10⟩)]
private theorem check317 : (certs317.all fun (r,w) => w.check (F317*r) S317) = true := by decide +kernel
private theorem sBound317 : T317 < (S317+1)^2 := by decide +kernel
private theorem matches317 : (certs317.map Prod.fst) = cores (exps317.map Prod.fst) := by decide +kernel
private theorem T_eq_317 : divProd 317 = T317 := by decide +kernel
private theorem fact_317_checked : F317*T317 = factorial 317 := by
  change F317*T317 = factFrom 1 0 (300+17)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_317 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 317) : factorial 317/Q+1 ≠ y^2 := by
  rw [T_eq_317] at hd
  exact exclude exps317 certs317 fact_317_checked (by decide +kernel) (by decide +kernel)
    sBound317 matches317 check317 hQ hd
#print axioms exclude_317
private def F318 : Nat := 0x1eed4c769a327e981fe78e42265e89a924500da644a568cdbb848dd6213aa2be4ca4f02df3868eb545ca999460d27b5f1fca2bddcaf214899bbb730e7dc35afe84160a55a8d4221ad8dc00b45ce3d7f109bdb3c3fc1ec256801d6624d915d99d64a88f88a64388408cef818f0cf71ecdfd124adf181c592ffae8d1f79e4a508ec08c5fe8962ae00b29f242448f2985bc8661f5a4cdcc7f6cd42890e915e65146e20d42d94e51039485209a0dcb7b34dbfe6136281ec2bf87e5cee8b8adc61263fe502216f413b05b963fc2f6d4fb1ed3fa40c67de7238379f41eb51f26a279b7d67179cb2cdc6bf00000000000000000000000000000000000000000000000000000000000000000000000000000
private def T318 : Nat := 10226063376
private def S318 : Nat := 101124
private def exps318 : List (Nat × Nat) := [(2, 4), (3, 4), (53, 4)]
private def certs318 : List (Nat × Gap) := [(1,⟨rootFrom (F318*1) (2985646639 <<< 1047) 16, 49591, 99412, 42907, 86013⟩), (53,⟨rootFrom (F318*53) (2716979453 <<< 1050) 16, 241, 40482, 522, 87683⟩), (3,⟨rootFrom (F318*3) (2585645836 <<< 1048) 16, 8504, 55013, 12853, 83147⟩), (159,⟨rootFrom (F318*159) (2352973228 <<< 1051) 16, 3239, 75362, 1876, 43649⟩), (2,⟨rootFrom (F318*2) (4222341969 <<< 1047) 16, 39396, 98801, 4877, 12231⟩), (106,⟨rootFrom (F318*106) (3842389191 <<< 1050) 16, 6400, 50637, 7173, 56753⟩), (6,⟨rootFrom (F318*6) (3656655409 <<< 1048) 16, 67258, 71487, 34623, 36800⟩), (318,⟨rootFrom (F318*318) (3327606651 <<< 1051) 16, 62225, 79246, 25181, 32069⟩)]
private theorem check318 : (certs318.all fun (r,w) => w.check (F318*r) S318) = true := by decide +kernel
private theorem sBound318 : T318 < (S318+1)^2 := by decide +kernel
private theorem matches318 : (certs318.map Prod.fst) = cores (exps318.map Prod.fst) := by decide +kernel
private theorem T_eq_318 : divProd 318 = T318 := by decide +kernel
private theorem fact_318_checked : F318*T318 = factorial 318 := by
  change F318*T318 = factFrom 1 0 (300+18)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_318 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 318) : factorial 318/Q+1 ≠ y^2 := by
  rw [T_eq_318] at hd
  exact exclude exps318 certs318 fact_318_checked (by decide +kernel) (by decide +kernel)
    sBound318 matches318 check318 hQ hd
#print axioms exclude_318
theorem band_309_319 {n Q y : Nat} (lo : 309 ≤ n) (hi : n < 319) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn309 : n=309
  · subst n; exact exclude_309 hQ hd
  by_cases hn310 : n=310
  · subst n; exact exclude_310 hQ hd
  by_cases hn311 : n=311
  · subst n; exact exclude_311 hQ hd
  by_cases hn312 : n=312
  · subst n; exact exclude_312 hQ hd
  by_cases hn313 : n=313
  · subst n; exact exclude_313 hQ hd
  by_cases hn314 : n=314
  · subst n; exact exclude_314 hQ hd
  by_cases hn315 : n=315
  · subst n; exact exclude_315 hQ hd
  by_cases hn316 : n=316
  · subst n; exact exclude_316 hQ hd
  by_cases hn317 : n=317
  · subst n; exact exclude_317 hQ hd
  by_cases hn318 : n=318
  · subst n; exact exclude_318 hQ hd
  omega
end KihelFarey
