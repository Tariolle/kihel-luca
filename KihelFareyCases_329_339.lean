module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F329 : Nat := 0x252b48975a4b23ca314c99bcd9b3f11bf2036121837236308e255f340fbc132c4c33cc31e9d5ff64b10ebbc8841ff424c795aee919d1e3b938852ff99c74a7d696b9853417837234b56cc6b11738024ba0205052cf32899a8a521e4731b428bdbe56bbec67b03c8ebc5130007396832f9bd7f9a98ca518e54d25b60d5eefac08cb17921d38b1457f9c64ff40e379aad4b3b0397107d2c88a8cfb74b55063c4db0a93ef19d1fe670df4f58f878c22b5112a19ccf1efe35bd76cc60b824af4d233fdb8eb395844b4e65e70f5b1580750df3ef403937e16e753fb9de9f4e2f19030d62d78ec5c38123897f9029f45d18556d7ccee000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T329 : Nat := 108241
private def S329 : Nat := 329
private def exps329 : List (Nat × Nat) := [(7, 2), (47, 2)]
private def certs329 : List (Nat × Gap) := [(1,⟨rootFrom (F329*1) (3273111192 <<< 1101) 16, 129, 281, 101, 220⟩), (47,⟨rootFrom (F329*47) (2804914975 <<< 1104) 16, 103, 111, 219, 236⟩), (7,⟨rootFrom (F329*7) (2164959557 <<< 1103) 16, 190, 293, 107, 165⟩), (329,⟨rootFrom (F329*329) (3710553737 <<< 1105) 16, 25, 314, 9, 113⟩)]
private theorem check329 : (certs329.all fun (r,w) => w.check (F329*r) S329) = true := by decide +kernel
private theorem sBound329 : T329 < (S329+1)^2 := by decide +kernel
private theorem matches329 : (certs329.map Prod.fst) = cores (exps329.map Prod.fst) := by decide +kernel
private theorem T_eq_329 : divProd 329 = T329 := by decide +kernel
private theorem fact_329_checked : F329*T329 = factorial 329 := by
  change F329*T329 = factFrom 1 0 (300+29)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_329 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 329) : factorial 329/Q+1 ≠ y^2 := by
  rw [T_eq_329] at hd
  exact exclude exps329 certs329 fact_329_checked (by decide +kernel) (by decide +kernel)
    sBound329 matches329 check329 hQ hd
#print axioms exclude_329
private def F330 : Nat := 0xa6125f0c44898a036f65c279882578dab8fd80ea5a01594001b0fc11a59200fec31d2060ebe0f29223d2b5b024db5e3985acadbeccac762dfe1f8afb516ae36604d7fd68c43c000b635a9e1ce484771702674e8f4d098590e46880140341a69dd684fee5e43c4ac6be17477316c1144e7697d1f43f52ebe9a223fc4c2a2cc3b8c1b59bb8b9d065556753299ba536d869f6efba1e896886461098af176eb7344da4d9cec9141c7345796c513f556752422611d2d4d3a1892563cebadbcf764e5731f96fe1a2df4034ba43ba9b2cb65afe2803dcaa5372c0dfd9f216922f1a077352415f85dd9cd979dab14cf4ca60c0000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T330 : Nat := 140640861824100000000
private def S330 : Nat := 11859210000
private def exps330 : List (Nat × Nat) := [(2, 8), (3, 8), (5, 8), (11, 8)]
private def certs330 : List (Nat × Gap) := [(1,⟨rootFrom (F330*1) (3459296413 <<< 1080) 16, 3032727327, 3790153279, 9205253083, 11504272028⟩), (11,⟨rootFrom (F330*11) (2868297060 <<< 1082) 16, 1588308617, 2418389299, 7304455076, 11121904019⟩), (5,⟨rootFrom (F330*5) (3867610966 <<< 1081) 16, 1865787310, 9476210957, 537856623, 2731738391⟩), (55,⟨rootFrom (F330*55) (3206853603 <<< 1083) 16, 2266274347, 5212486915, 3118914125, 7173579442⟩), (3,⟨rootFrom (F330*3) (2995838573 <<< 1081) 16, 4607598793, 11332341660, 995558415, 2448565643⟩), (33,⟨rootFrom (F330*33) (2484018119 <<< 1083) 16, 2361495547, 10158358529, 1516192051, 6522147574⟩), (15,⟨rootFrom (F330*15) (3349449349 <<< 1082) 16, 10593352930, 10887275619, 8214530069, 8442450047⟩), (165,⟨rootFrom (F330*165) (2777216686 <<< 1084) 16, 6876121697, 8279676146, 5832813026, 7023407235⟩), (2,⟨rootFrom (F330*2) (2446091952 <<< 1081) 16, 3108625851, 10222933016, 2219558315, 7299172389⟩), (22,⟨rootFrom (F330*22) (4056384603 <<< 1082) 16, 3075748824, 4112809325, 6747107789, 9022052651⟩), (10,⟨rootFrom (F330*10) (2734813941 <<< 1082) 16, 1735133164, 1950084969, 10529331405, 11833726271⟩), (110,⟨rootFrom (F330*110) (2267587929 <<< 1084) 16, 1126689287, 9849679699, 287454551, 2512969004⟩), (6,⟨rootFrom (F330*6) (4236755540 <<< 1081) 16, 3717040223, 7078654922, 2602263860, 4955697753⟩), (66,⟨rootFrom (F330*66) (3512932114 <<< 1083) 16, 2363760337, 4462823870, 6029303243, 11383437657⟩), (30,⟨rootFrom (F330*30) (2368418348 <<< 1083) 16, 761754076, 9861764229, 590181137, 7640559347⟩), (330,⟨rootFrom (F330*330) (3927577503 <<< 1084) 16, 544736899, 2393251368, 2374344198, 10431462437⟩)]
private theorem check330 : (certs330.all fun (r,w) => w.check (F330*r) S330) = true := by decide +kernel
private theorem sBound330 : T330 < (S330+1)^2 := by decide +kernel
private theorem matches330 : (certs330.map Prod.fst) = cores (exps330.map Prod.fst) := by decide +kernel
private theorem T_eq_330 : divProd 330 = T330 := by decide +kernel
private theorem fact_330_checked : F330*T330 = factorial 330 := by
  change F330*T330 = factFrom 1 0 (300+30)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_330 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 330) : factorial 330/Q+1 ≠ y^2 := by
  rw [T_eq_330] at hd
  exact exclude exps330 certs330 fact_330_checked (by decide +kernel) (by decide +kernel)
    sBound330 matches330 check330 hQ hd
#print axioms exclude_330
private def F331 : Nat := 0x4f228373b09acf38d1e187662ac3edc47a0a461c293ba4ce90c2a9d9a7bf80f1dab94b15e31e780df33a489a9515b2971d47e845609642df3b2139383bb834320aeb1b82660b3b7da760c6f108ed61784580bc707f462983c3e1ac9ea1dac4a5f9c0e7eecdddb90cf900900543f7ad6f49c4fba128c1a00a659bf0d77af61cfb01e7f5fc1b387ca9843659b7ef3ee22634c08de29e69d0954a0ba6ad38d74ce18cbb019aa0f7ac49aca82a9f4a87f0b8473483a5f310a2d7fd2ba480c9ebc92572041f53eb541e153e0f3021f55f19e0245b22422919437d6867cdcef39fa46e0f628eb744b47af25711e5434652742452aed23d388c000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T331 : Nat := 331
private def S331 : Nat := 18
private def exps331 : List (Nat × Nat) := [(331, 1)]
private def certs331 : List (Nat × Gap) := [(1,⟨rootFrom (F331*1) (2387941501 <<< 1114) 16, 8, 15, 7, 13⟩), (331,⟨rootFrom (F331*331) (2715299237 <<< 1118) 16, 4, 7, 7, 12⟩)]
private theorem check331 : (certs331.all fun (r,w) => w.check (F331*r) S331) = true := by decide +kernel
private theorem sBound331 : T331 < (S331+1)^2 := by decide +kernel
private theorem matches331 : (certs331.map Prod.fst) = cores (exps331.map Prod.fst) := by decide +kernel
private theorem T_eq_331 : divProd 331 = T331 := by decide +kernel
private theorem fact_331_checked : F331*T331 = factorial 331 := by
  change F331*T331 = factFrom 1 0 (300+31)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_331 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 331) : factorial 331/Q+1 ≠ y^2 := by
  rw [T_eq_331] at hd
  exact exclude exps331 certs331 fact_331_checked (by decide +kernel) (by decide +kernel)
    sBound331 matches331 check331 hQ hd
#print axioms exclude_331
private def F332 : Nat := 0x3cd5f89ecccfc05715a953d64a45fbde47e51da1c838d9f6c24da1e69c15ea34f7ab9e1809032bb96aae0d148c0750d8a749bf9abf02e18b2b8fbfc6bf5b67a22dc6fcced2843b42c20098f04bd54ba31a4445ccea261b87ab6ef2c5fb2ec6d0d43765a37ac60679877f1d004b706799f78802e215be9544c01f4a4cb0ba3ac55992c5f2ad0fe391f6617303a5ad505249c6879bd2430098d2068119cf2ac5dc7a0312a956402127a7d9504b7c5f2427404a42f1a8afffbbc87646f21397b866375248c39de8be7f96e771bd4750e06cb155c777de7d546634b09123175f69ee9115ebe004a8538461b47f58524d9526bccb83c8a6400000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T332 : Nat := 36594368
private def S332 : Nat := 6049
private def exps332 : List (Nat × Nat) := [(2, 6), (83, 3)]
private def certs332 : List (Nat × Gap) := [(1,⟨rootFrom (F332*1) (4187449426 <<< 1109) 16, 2767, 4626, 1094, 1829⟩), (83,⟨rootFrom (F332*83) (2384342492 <<< 1113) 16, 2205, 5114, 2039, 4729⟩), (2,⟨rootFrom (F332*2) (2960973885 <<< 1110) 16, 899, 4522, 333, 1675⟩), (166,⟨rootFrom (F332*166) (3371969489 <<< 1113) 16, 2927, 3856, 2697, 3553⟩)]
private theorem check332 : (certs332.all fun (r,w) => w.check (F332*r) S332) = true := by decide +kernel
private theorem sBound332 : T332 < (S332+1)^2 := by decide +kernel
private theorem matches332 : (certs332.map Prod.fst) = cores (exps332.map Prod.fst) := by decide +kernel
private theorem T_eq_332 : divProd 332 = T332 := by decide +kernel
private theorem fact_332_checked : F332*T332 = factorial 332 := by
  change F332*T332 = factFrom 1 0 (300+32)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_332 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 332) : factorial 332/Q+1 ≠ y^2 := by
  rw [T_eq_332] at hd
  exact exclude exps332 certs332 fact_332_checked (by decide +kernel) (by decide +kernel)
    sBound332 matches332 check332 hQ hd
#print axioms exclude_332
private def F333 : Nat := 0x4e6c5ea718c8a4816d6c4a2d1b89ec22a3dc2a8af03ac8c8e29b1f0964c187f4a1c1bef984b3cfcdbccef3965c1eddc460d128b2cf4ff7d291d4db1ef1d847654564600f0ac75cac5bcb57cf57f5ff67c7b6cfef04122b55aa96b2992cd6455ec0691d9aee07c1c728b08528a60214bfb2d576b9949fec7f25a51e7e0ab48c223993ce6e69c4d934dad3282f143e7bf6af06e4b1438f6b697627c57de3175e2bef4606970df80ea610254c56edd7820fea8d8299ce33af056ca4f1210c969c6e0adf28b52b88de340746cfba7c5c02e3a296f6358750c0131be9a91d332c5dea2adf1deb722b66e29c1394e08aca917e2d85fdcecdb0000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T333 : Nat := 36926037
private def S333 : Nat := 6076
private def exps333 : List (Nat × Nat) := [(3, 6), (37, 3)]
private def certs333 : List (Nat × Gap) := [(1,⟨rootFrom (F333*1) (2377182304 <<< 1114) 16, 2248, 3279, 2671, 3896⟩), (37,⟨rootFrom (F333*37) (3614958861 <<< 1116) 16, 2053, 2704, 3100, 4083⟩), (3,⟨rootFrom (F333*3) (4117400529 <<< 1114) 16, 3523, 6052, 1081, 1857⟩), (111,⟨rootFrom (F333*111) (3130646208 <<< 1117) 16, 1605, 3827, 2003, 4776⟩)]
private theorem check333 : (certs333.all fun (r,w) => w.check (F333*r) S333) = true := by decide +kernel
private theorem sBound333 : T333 < (S333+1)^2 := by decide +kernel
private theorem matches333 : (certs333.map Prod.fst) = cores (exps333.map Prod.fst) := by decide +kernel
private theorem T_eq_333 : divProd 333 = T333 := by decide +kernel
private theorem fact_333_checked : F333*T333 = factorial 333 := by
  change F333*T333 = factFrom 1 0 (300+33)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_333 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 333) : factorial 333/Q+1 ≠ y^2 := by
  rw [T_eq_333] at hd
  exact exclude exps333 certs333 fact_333_checked (by decide +kernel) (by decide +kernel)
    sBound333 matches333 check333 hQ hd
#print axioms exclude_333
private def F334 : Nat := 0x844c26aced19e326b7e0768f7950e8e91af99c5df89375a92cd2976f203f50326eff7ffc42321dffc5a15ba19e3896435bfade1dbfaa950c4345ba548bcea6cda8f01d1eccdffd0fb9ca9409aadf0e22fd1cb1d4448b991915ff19b2272e078fa5d926f0865d1febf7322ae4a390dc7edd29f4ea72246a499c4f087fb0e5b1ed5003e148ae3b88c91004e2ebb89646a524bd52e08d601453d6f9f1a4cb281939ba49b061a36456164ce4ade100185139d9c1dfe57a209e311383c6607106bfd34bc4557812588f637ff63952e27fbb7e0cf3b93cec3497fdfbea446605e5fb9f1232fd3bf09138564c200b76820915a909aacd625a39bb88000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T334 : Nat := 111556
private def S334 : Nat := 334
private def exps334 : List (Nat × Nat) := [(2, 2), (167, 2)]
private def certs334 : List (Nat × Gap) := [(1,⟨rootFrom (F334*1) (3087561666 <<< 1122) 16, 47, 330, 1, 7⟩), (167,⟨rootFrom (F334*167) (2493755628 <<< 1126) 16, 260, 317, 73, 89⟩), (2,⟨rootFrom (F334*2) (2183235791 <<< 1123) 16, 182, 295, 29, 47⟩), (334,⟨rootFrom (F334*334) (3526703030 <<< 1126) 16, 107, 220, 125, 257⟩)]
private theorem check334 : (certs334.all fun (r,w) => w.check (F334*r) S334) = true := by decide +kernel
private theorem sBound334 : T334 < (S334+1)^2 := by decide +kernel
private theorem matches334 : (certs334.map Prod.fst) = cores (exps334.map Prod.fst) := by decide +kernel
private theorem T_eq_334 : divProd 334 = T334 := by decide +kernel
private theorem fact_334_checked : F334*T334 = factorial 334 := by
  change F334*T334 = factFrom 1 0 (300+34)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_334 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 334) : factorial 334/Q+1 ≠ y^2 := by
  rw [T_eq_334] at hd
  exact exclude exps334 certs334 fact_334_checked (by decide +kernel) (by decide +kernel)
    sBound334 matches334 check334 hQ hd
#print axioms exclude_334
private def F335 : Nat := 0xac17736845c1bbd5be598e60b828c7fecabe1ff34fba5ea0e5c79261a3708ae3095737db09a42d59da4835ad4cde9955f9051ef1f1d4e6ae3234b82b0a28a4cc2a6d8b5303993086177daf7de9a5b4f4bfb7d24198d433fc0ef7118e70506677e209e8a266c16c2991bad87cd3aab40668a4c624986a6ce28bd098cc676e9b476dc756f23b617a46976db6204eced8561ffe57b5e3137ca38dbdbf055f0bfb14f148799a539885cef146a579d95a793a73a098bf50671c1a5e8e06dbe5eff4a12b309e9ab83f112863d0219038cd2680f1dff2853ad9308d54741cb8b908a406121f01c98a10017645dd68b3b1d161a1dd7e928a994e1549e0000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T335 : Nat := 112225
private def S335 : Nat := 335
private def exps335 : List (Nat × Nat) := [(5, 2), (67, 2)]
private def certs335 : List (Nat × Gap) := [(1,⟨rootFrom (F335*1) (3521435360 <<< 1126) 16, 80, 319, 79, 315⟩), (67,⟨rootFrom (F335*67) (3603023836 <<< 1129) 16, 25, 334, 14, 187⟩), (5,⟨rootFrom (F335*5) (3937084422 <<< 1127) 16, 89, 165, 130, 241⟩), (335,⟨rootFrom (F335*335) (4028303110 <<< 1130) 16, 146, 253, 131, 227⟩)]
private theorem check335 : (certs335.all fun (r,w) => w.check (F335*r) S335) = true := by decide +kernel
private theorem sBound335 : T335 < (S335+1)^2 := by decide +kernel
private theorem matches335 : (certs335.map Prod.fst) = cores (exps335.map Prod.fst) := by decide +kernel
private theorem T_eq_335 : divProd 335 = T335 := by decide +kernel
private theorem fact_335_checked : F335*T335 = factorial 335 := by
  change F335*T335 = factFrom 1 0 (300+35)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_335 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 335) : factorial 335/Q+1 ≠ y^2 := by
  rw [T_eq_335] at hd
  exact exclude exps335 certs335 fact_335_checked (by decide +kernel) (by decide +kernel)
    sBound335 matches335 check335 hQ hd
#print axioms exclude_335
private def F336 : Nat := 0x197f075ae7dbb89713652a7b32e541c7054ef276ce6dfeede890a7925b239f0e72c0857b869c14af522c888ece9e6bc5507cb6b9b8d6e42345d42d54603fde8aa36e451fa0555b4b113c8d760cc462f61fc507bf60800b88999db32eaccc3ad272fdd3999699c4b106eab9c969855489a9c1bd38c1c89f2059a9292e8737473946dd89dd3a9566bb9acfca2855de999eadcf433325b06d3a0d0421fd972670ce393cc13786a637b429b59e868bba8d76b000bda330f0ede769383122d87a5fd784adc442dc8755ce5c9f5db755ce7cc03820c59d6e673fb260ebf8f97af1f8fc0aa1c8ef1b6d8b78909eed4cab46fab3f6b678263fa60000000000000000000000000000000000000000000000000000000000000000000000000
private def T336 : Nat := 18339723085451720682110976
private def S336 : Nat := 4282490290176
private def exps336 : List (Nat × Nat) := [(2, 40), (3, 10), (7, 10)]
private def certs336 : List (Nat × Gap) := [(1,⟨rootFrom (F336*1) (2710863523 <<< 1097) 16, 1464245655463, 1850326966783, 2494374729244, 3152072747877⟩), (7,⟨rootFrom (F336*7) (3586135360 <<< 1098) 16, 2177942651687, 2472096341126, 2950501587911, 3348997355055⟩), (3,⟨rootFrom (F336*3) (2347676678 <<< 1098) 16, 239739561925, 676979896389, 1394648161084, 3938226799151⟩), (21,⟨rootFrom (F336*21) (3105684324 <<< 1099) 16, 4062494313235, 4112405781053, 171757847492, 173868050145⟩), (2,⟨rootFrom (F336*2) (3833739960 <<< 1097) 16, 1369966105536, 2323267415197, 1343322349237, 2278083398908⟩), (14,⟨rootFrom (F336*14) (2535780632 <<< 1099) 16, 2771921476195, 3868872273333, 1227340156217, 1713043584068⟩), (6,⟨rootFrom (F336*6) (3320116197 <<< 1098) 16, 1894855493588, 3820449362705, 458657607945, 924755566798⟩), (42,⟨rootFrom (F336*42) (2196050446 <<< 1100) 16, 137669653121, 1484717213712, 373213779375, 4024975076719⟩)]
private theorem check336 : (certs336.all fun (r,w) => w.check (F336*r) S336) = true := by decide +kernel
private theorem sBound336 : T336 < (S336+1)^2 := by decide +kernel
private theorem matches336 : (certs336.map Prod.fst) = cores (exps336.map Prod.fst) := by decide +kernel
private theorem T_eq_336 : divProd 336 = T336 := by decide +kernel
private theorem fact_336_checked : F336*T336 = factorial 336 := by
  change F336*T336 = factFrom 1 0 (300+36)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_336 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 336) : factorial 336/Q+1 ≠ y^2 := by
  rw [T_eq_336] at hd
  exact exclude exps336 certs336 fact_336_checked (by decide +kernel) (by decide +kernel)
    sBound336 matches336 check336 hQ hd
#print axioms exclude_336
private def F337 : Nat := 0x182c8beb25c709d96558f9583100629e43f6de5acc55a399ebf62cea6fe13f1caa7a250bdf664c8ccf3cc4592bbbda9089124c73983a18bb5657f7ae97d5782686e8f97d8646d5af60fafec27365c3ef3a9fd8261ce50d744c06542cba79cc7166b3699d531c353d4f38cbe211965f8d88baceee537d709b08222354cffebb1239f9acb91a26fad5f6487ad1b6fe9ef4c5d6d106390f0e024b301e5c23f2bdc19f52dde6d6808d4452189e24a2b1ff2c98c48e3d094523782e0f255a8d735025cc44398c790d06084cb8a24d06e96ef5d05280f6a3a684d0a544f4dfdd920cc713436442f07732a5e3245312aa7cc6e8f3a1312553d9095b33b313600000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T337 : Nat := 337
private def S337 : Nat := 18
private def exps337 : List (Nat × Nat) := [(337, 1)]
private def certs337 : List (Nat × Gap) := [(1,⟨rootFrom (F337*1) (2639637095 <<< 1139) 16, 17, 18, 1, 1⟩), (337,⟨rootFrom (F337*337) (3028580981 <<< 1143) 16, 3, 17, 2, 11⟩)]
private theorem check337 : (certs337.all fun (r,w) => w.check (F337*r) S337) = true := by decide +kernel
private theorem sBound337 : T337 < (S337+1)^2 := by decide +kernel
private theorem matches337 : (certs337.map Prod.fst) = cores (exps337.map Prod.fst) := by decide +kernel
private theorem T_eq_337 : divProd 337 = T337 := by decide +kernel
private theorem fact_337_checked : F337*T337 = factorial 337 := by
  change F337*T337 = factFrom 1 0 (300+37)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_337 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 337) : factorial 337/Q+1 ≠ y^2 := by
  rw [T_eq_337] at hd
  exact exclude exps337 certs337 fact_337_checked (by decide +kernel) (by decide +kernel)
    sBound337 matches337 check337 hQ hd
#print axioms exclude_337
private def F338 : Nat := 0x124150d74a5b6a9496eda7188403b26b4e9de72f22b51a8d877a4e6e14afa7463386f2c0f220eb5a0766c2af73ed583549a2be3a572fd32509a8508e06f9343796dcc42f244cb02c3d5e32b5abff95d5985bcf4c672bb16c76f8620e414202a358db9882a2d853033f621ce3d4bdabdb12d3c0f3a5fdb9e169848a81a3cccfb4218feedc8a3e54bf39a3129397ee1b8db821cb4c7342b2ed57357bd80c9713531631791883f008277972e1f5c967c9ab2116ef70ee530fdbd5a96ee049d50edfbed50544079fa352648312d93198bfff310c630037e414cf49c21d27942f027cc997a11fc0ed70d932b190c1812a71fa7af03cc6990a5d4f5e1ed80000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T338 : Nat := 38614472
private def S338 : Nat := 6214
private def exps338 : List (Nat × Nat) := [(2, 3), (13, 6)]
private def certs338 : List (Nat × Gap) := [(1,⟨rootFrom (F338*1) (2293836483 <<< 1135) 16, 228, 5435, 191, 4553⟩), (13,⟨rootFrom (F338*13) (4135272528 <<< 1136) 16, 560, 5919, 79, 835⟩), (2,⟨rootFrom (F338*2) (3243974663 <<< 1135) 16, 2950, 3641, 3061, 3778⟩), (26,⟨rootFrom (F338*26) (2924079246 <<< 1137) 16, 390, 4189, 529, 5682⟩)]
private theorem check338 : (certs338.all fun (r,w) => w.check (F338*r) S338) = true := by decide +kernel
private theorem sBound338 : T338 < (S338+1)^2 := by decide +kernel
private theorem matches338 : (certs338.map Prod.fst) = cores (exps338.map Prod.fst) := by decide +kernel
private theorem T_eq_338 : divProd 338 = T338 := by decide +kernel
private theorem fact_338_checked : F338*T338 = factorial 338 := by
  change F338*T338 = factFrom 1 0 (300+38)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_338 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 338) : factorial 338/Q+1 ≠ y^2 := by
  rw [T_eq_338] at hd
  exact exclude exps338 certs338 fact_338_checked (by decide +kernel) (by decide +kernel)
    sBound338 matches338 check338 hQ hd
#print axioms exclude_338
theorem band_329_339 {n Q y : Nat} (lo : 329 ≤ n) (hi : n < 339) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn329 : n=329
  · subst n; exact exclude_329 hQ hd
  by_cases hn330 : n=330
  · subst n; exact exclude_330 hQ hd
  by_cases hn331 : n=331
  · subst n; exact exclude_331 hQ hd
  by_cases hn332 : n=332
  · subst n; exact exclude_332 hQ hd
  by_cases hn333 : n=333
  · subst n; exact exclude_333 hQ hd
  by_cases hn334 : n=334
  · subst n; exact exclude_334 hQ hd
  by_cases hn335 : n=335
  · subst n; exact exclude_335 hQ hd
  by_cases hn336 : n=336
  · subst n; exact exclude_336 hQ hd
  by_cases hn337 : n=337
  · subst n; exact exclude_337 hQ hd
  by_cases hn338 : n=338
  · subst n; exact exclude_338 hQ hd
  omega
end KihelFarey
