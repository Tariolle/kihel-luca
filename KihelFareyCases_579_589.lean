module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F579 : Nat := 0x3e7abe4a859120eddebcb8a79a0115b4837808e8ec8f6d6583ea0e0a80a959eccb4908cea587dfdbb13bc1e4a1647ef116cb0486bd12885181c686a13f3bd71aa36e9ba974ce54dbf6e4d2336cd2d29fa4d3addd8f15529351f1b1f9416680b33b544e929ed15eb15c6404d67c4f6ffa6ef4c7cfbc1f2708a84a8c6e3f6cb6e68c875704f31f2531d7f311cc16276a126c3b2d89e009bb8408a567e28c78266f340d1ed323038540c260504162118258a3038c968033e8547a8b0ee3aa205b6e64f38895e47edceea69e294ac93583a7f0ec4eead206581de695c0e4f29790adcb046e23878bef3834fdf373d42afc8111b1800904a47f0ede27af4555d277173037cebd777ca060d400b358f5725ad0417349f27f4d8970578a2c2054fdd6faed02ea75a2869845c86b4032b39fed456f48091207c95fa1cee3ede44e390bbf42c269597e5952eedfbfdf29c39c89f2d3935bafdf4d11b24b6841ece2a20e1536eecf0a240f8f7ad1c4b3fa4ad7871dd53ed6ea1ace5a307efdedb46332fd64afab647598dcd576c9573522f1d358169acc480bb3d5ddabed6024460f169038d960eda1fe8012ee76c074c0d32add1751d608b6609f19d48430893c575d17def24f03aa29f35e29841bddf81d7370a420b109e78fc448925da79f5718631b19b0d04f0da3afd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T579 : Nat := 335241
private def S579 : Nat := 579
private def exps579 : List (Nat × Nat) := [(3, 2), (193, 2)]
private def certs579 : List (Nat × Gap) := [(1,⟨rootFrom (F579*1) (4243639950 <<< 2201) 16, 57, 328, 61, 351⟩), (193,⟨rootFrom (F579*193) (3684658145 <<< 2205) 16, 446, 533, 405, 484⟩), (3,⟨rootFrom (F579*3) (3675100001 <<< 2202) 16, 16, 63, 143, 563⟩), (579,⟨rootFrom (F579*579) (3191007558 <<< 2206) 16, 139, 513, 42, 155⟩)]
private theorem check579 : (certs579.all fun (r,w) => w.check (F579*r) S579) = true := by decide +kernel
private theorem sBound579 : T579 < (S579+1)^2 := by decide +kernel
private theorem matches579 : (certs579.map Prod.fst) = cores (exps579.map Prod.fst) := by decide +kernel
private theorem T_eq_579 : divProd 579 = T579 := by decide +kernel
private theorem fact_579_checked : F579*T579 = factorial 579 := by
  change F579*T579 = factFrom 1 0 (500+79)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_579 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 579) : factorial 579/Q+1 ≠ y^2 := by
  rw [T_eq_579] at hd
  exact exclude exps579 certs579 fact_579_checked (by decide +kernel) (by decide +kernel)
    sBound579 matches579 check579 hQ hd
#print axioms exclude_579
private def F580 : Nat := 0x55a9c82d923467a3202376d7e934bf31e072e305f169f50ef85ed94400b7b50ba71d8ccf0cfefea156757f3eb8a010cdbf67d765f95593cc1de1a69cd6c3de71d3e8b984ef3f225de262e0918a74110dbea562fbed18350197c3265cec4fcf13a45663e618b8c423164d6cb6e9f51820124fee0fbc496b79c5f051db545f5a89dd1c3ed858fa7a5878566e659fb37bd18f68de4543819310caef46bfe7468c7cb75ef16ca65a857b6aabbeb4936f44614df53e83b0c8ac6f45e211ba1fe526c0c9bfd9b4a508213159e0bd804d8ebb3d70a5d078600a7e3f0c2dfbf85c91e01442caa7656bc730d7d705f694e1637e0e9463ee5f31f5c1b3f609390bb6d0ce70989870a3c5f6d35ff02c90696d4a555291bf49809e71cfa292b118a64effed4853c28d5c3ca1a0f4bf5362ea2233e2749218d113a9f7ab9b00cf42c8802ebb5541f3b62315aa5ae0150bf0374a90f92b9ddd3de4a00e04e085d907f84ae7aed14286aaf780051a395670336396c1c3935c6e7eafe83515ce6d0a0ecece81bc9654f5746ebf459d1bdfbac92aa23dc32c7560791ba9d5b6cd281660b727f74a973d4792905d6fcc923a67012257f9d2017c065867b7dc12bb62c8d9a1645c367c5acb562368259c6f853ded8c75687af7d1cf36b37490cff77065233029212765ecfddcbc6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T580 : Nat := 38068692544000000
private def S580 : Nat := 195112000
private def exps580 : List (Nat × Nat) := [(2, 12), (5, 6), (29, 6)]
private def certs580 : List (Nat × Gap) := [(1,⟨rootFrom (F580*1) (2484488854 <<< 2188) 16, 56120047, 144429284, 34750615, 89433397⟩), (29,⟨rootFrom (F580*29) (3344845485 <<< 2190) 16, 2219414, 69641585, 5628821, 176623206⟩), (5,⟨rootFrom (F580*5) (2777742983 <<< 2189) 16, 144821884, 154268513, 180034561, 191778088⟩), (145,⟨rootFrom (F580*145) (3739650939 <<< 2191) 16, 12264515, 91498401, 20514666, 153047971⟩), (2,⟨rootFrom (F580*2) (3513597832 <<< 2188) 16, 6919813, 8664838, 149724359, 187481557⟩), (58,⟨rootFrom (F580*58) (2365162924 <<< 2191) 16, 64699105, 82085541, 96382976, 122283743⟩), (10,⟨rootFrom (F580*10) (3928321799 <<< 2189) 16, 41004932, 191732171, 41428487, 193712643⟩), (290,⟨rootFrom (F580*290) (2644332538 <<< 2192) 16, 135585011, 178005185, 20615073, 27064864⟩)]
private theorem check580 : (certs580.all fun (r,w) => w.check (F580*r) S580) = true := by decide +kernel
private theorem sBound580 : T580 < (S580+1)^2 := by decide +kernel
private theorem matches580 : (certs580.map Prod.fst) = cores (exps580.map Prod.fst) := by decide +kernel
private theorem T_eq_580 : divProd 580 = T580 := by decide +kernel
private theorem fact_580_checked : F580*T580 = factorial 580 := by
  change F580*T580 = factFrom 1 0 (500+80)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_580 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 580) : factorial 580/Q+1 ≠ y^2 := by
  rw [T_eq_580] at hd
  exact exclude exps580 certs580 fact_580_checked (by decide +kernel) (by decide +kernel)
    sBound580 matches580 check580 hQ hd
#print axioms exclude_580
private def F581 : Nat := 0x13f0e3b9dde7d6c1ac327aaeb6f4e58661571db1f243388941fab641601a6e82bfcd65adbc506b943df3ff66ecd98878dac4c4c30b1cb33a0e777a8beb409bbf5b34863c54f506a5db3a4a9a087aefcb077caea8715ac729a80ccc3296560d1e3e8dcc2206146245c3125b160b843c0ca324fddabde4aeb6171aaed735b69926228af9be492dcc127f10c5bf8d71963dae61b362fa7a87e7054a59c7f0d46799bbdc8ef756ee771927e946c4dc58ad030e019e2d0abc4ae2bccc737bb1a6ebd2ded9951bd4cf9efa9db5eb834ded079feadb798355727bf1f0ab46d3185308e8f3438bef887ae81bc61481bf54cba7a588e964b2797270b215585cbe35ecf13afaff7f183b61cb417682a2d8b2ec01d5462c2457be553e7bf7344a126bb7b8035423de1e5b8acafb0cde7ca4bc99a2bc785440c83e3e7e1a3cfa779c4c9c2247bcb83d25515f442080db2d2c3fe19e4936ffb62f8f4dd12600d05108cc9d1d843d72c3435c40cde5c9eeb9a31e301e1e708ade179bfe501549007801b8190ebccec4f27be751cbdcbd8a52736dba32ad7733e9e957958e9883236a60e47d4311d35aee2caa7399e1a82140a225932364a78a74d59b404cca3e4a1589130728f8c37bb46a58d00a4b3d5685b1e9701e75becf57e2ba6a4c9f94cc3201fd096eedbedc490402dbe05d4e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T581 : Nat := 337561
private def S581 : Nat := 581
private def exps581 : List (Nat × Nat) := [(7, 2), (83, 2)]
private def certs581 : List (Nat × Gap) := [(1,⟨rootFrom (F581*1) (2397414165 <<< 2211) 16, 411, 436, 148, 157⟩), (83,⟨rootFrom (F581*83) (2730185313 <<< 2214) 16, 19, 402, 13, 275⟩), (7,⟨rootFrom (F581*7) (3171480834 <<< 2212) 16, 284, 347, 275, 336⟩), (581,⟨rootFrom (F581*581) (3611695686 <<< 2215) 16, 12, 53, 125, 552⟩)]
private theorem check581 : (certs581.all fun (r,w) => w.check (F581*r) S581) = true := by decide +kernel
private theorem sBound581 : T581 < (S581+1)^2 := by decide +kernel
private theorem matches581 : (certs581.map Prod.fst) = cores (exps581.map Prod.fst) := by decide +kernel
private theorem T_eq_581 : divProd 581 = T581 := by decide +kernel
private theorem fact_581_checked : F581*T581 = factorial 581 := by
  change F581*T581 = factFrom 1 0 (500+81)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_581 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 581) : factorial 581/Q+1 ≠ y^2 := by
  rw [T_eq_581] at hd
  exact exclude exps581 certs581 fact_581_checked (by decide +kernel) (by decide +kernel)
    sBound581 matches581 check581 hQ hd
#print axioms exclude_581
private def F582 : Nat := 0x8bdbd712e3d37a181391a007ca0e530313c1dde1fa77f956ae4715d22bf850a466f56427580685cb7750de52b972439530a67e5628f9ee64d3156af1c245fbf306bea9b59dec4b4f6809bc71c20c2339ee91c33380eb36cbf33dca94e6c87364b10af291d4246165d35a4892550de3004f99f6ed8a66752071b86fbef89b073078200d6e8c03f85627255ebb47c586a498bd65790e21ea0fbc9e8c939ca80cfbe4b9bcdd4654c2ac59f9560849635821402eed3d971711f67367e0298f098d98d8d79993137c30e72d108ab3685fdc8d9ace8f5ab1dd46be4e333a9285c9f5e19a25ebc3d864b329f81911c623e8c5da35b1701be3ee8b74e7fd8a4ea93b4e8bf32cba7a33a6b22936e26e2d2789881b4e36eceaada6e7dcb15984f89f8d783c217187851854073b63d9dd12f783a5b220e10b08eb81dffe7843e3df4bdf94b3c8eec875d28d95da7f4acfeaeeef81f30f50eeb649bee9fc6de55656e0d7bea5fc866a7ba24099f1016d67b06cad91c09d101aba4c5ea01b5b3ab5c313a17d484a37001ab6f41274902b612b3d2383e73dabe11d3e35df25989537fb09ff798e4fb8776b9b6e6794dc9aa216ac06a1c7001edab583b1fd3395d603d6afd511e6c60001aaac9467e4080d589223298b318bb9fcbb716ff38424acb3c3fe9ce40a880859ae34f556f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T582 : Nat := 114733948176
private def S582 : Nat := 338724
private def exps582 : List (Nat × Nat) := [(2, 4), (3, 4), (97, 4)]
private def certs582 : List (Nat × Gap) := [(1,⟨rootFrom (F582*1) (3174568486 <<< 2206) 16, 36967, 304307, 10127, 83364⟩), (97,⟨rootFrom (F582*97) (3908234200 <<< 2209) 16, 495, 1376, 121661, 338193⟩), (3,⟨rootFrom (F582*3) (2749256955 <<< 2207) 16, 47459, 139812, 69366, 204349⟩), (291,⟨rootFrom (F582*291) (3384630101 <<< 2210) 16, 98517, 125812, 210865, 269287⟩), (2,⟨rootFrom (F582*2) (2244758904 <<< 2207) 16, 47305, 83174, 190614, 335147⟩), (194,⟨rootFrom (F582*194) (2763538905 <<< 2210) 16, 50885, 60116, 247981, 292967⟩), (6,⟨rootFrom (F582*6) (3888036472 <<< 2207) 16, 64475, 78469, 244829, 297968⟩), (582,⟨rootFrom (F582*582) (2393294896 <<< 2211) 16, 207498, 338567, 177767, 290056⟩)]
private theorem check582 : (certs582.all fun (r,w) => w.check (F582*r) S582) = true := by decide +kernel
private theorem sBound582 : T582 < (S582+1)^2 := by decide +kernel
private theorem matches582 : (certs582.map Prod.fst) = cores (exps582.map Prod.fst) := by decide +kernel
private theorem T_eq_582 : divProd 582 = T582 := by decide +kernel
private theorem fact_582_checked : F582*T582 = factorial 582 := by
  change F582*T582 = factFrom 1 0 (500+82)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_582 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 582) : factorial 582/Q+1 ≠ y^2 := by
  rw [T_eq_582] at hd
  exact exclude exps582 certs582 fact_582_checked (by decide +kernel) (by decide +kernel)
    sBound582 matches582 check582 hQ hd
#print axioms exclude_582
private def F583 : Nat := 0x66890570f2c7d45e20e7ff0efb83fb0b0c29336121b51d37e0dce599a613aabab9069544b7345912ddab879c8749f422096399c49324269abbb803e78f8ff6ddef9fcc27ae3f6235c7453760e4956f20bbc1312f349246bc71b32ad899e0524f632c5753efd76e8ddc6472377f158ed5f8c862bce09a01a0d2f0ff28ef1d4567583418bab43b32aecc9a6636eb68b15691d449a92b1ad391f48a88fc6bdb4fc33c6c5a9756d66f09f7e831235496a7a82a8a4b6388c98de585111689f31750b9cefbf44087983982ea929f463ed8666c0406b84378b5b4db5e4016724e5dd68bbb200e0b0498c7d56f6496fb8ceaa8d35171abe34c750c662009c562bd256175ea871a7f6144410ae0e41e4a79645f55d42974d430c69cdabd95d4e3bbd062f563d36a05505ce24e63858b2de9a0bb411b60e6e84ba2a9081f1e25d213878b21c7259d394f4b9c2cc81ca2f1ed65dc574e84fd3243d15083bb5fc9e42a78ead7d2351900f8504557cb20b8101c3b5d6a4984ac02b6e24d94a62f500c519aa0c46bf39a5ee38cd87d02a99e796696416588b144685bc3f66a35ac1af8aa706002631c2772e0c82b92c1c713546e2b877b49cf48838f65f0f474f01f60ecb1aa551d962e793434ff8c42ab1120025b1a13b72a39ffa74c6ebb2b834423b13908df7b2dadc105ed60332a4b2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T583 : Nat := 339889
private def S583 : Nat := 583
private def exps583 : List (Nat × Nat) := [(11, 2), (53, 2)]
private def certs583 : List (Nat × Gap) := [(1,⟨rootFrom (F583*1) (2718168988 <<< 2220) 16, 111, 571, 7, 36⟩), (53,⟨rootFrom (F583*53) (2473571117 <<< 2223) 16, 337, 425, 180, 227⟩), (11,⟨rootFrom (F583*11) (2253786663 <<< 2222) 16, 268, 525, 73, 143⟩), (583,⟨rootFrom (F583*583) (4101953643 <<< 2224) 16, 506, 531, 81, 85⟩)]
private theorem check583 : (certs583.all fun (r,w) => w.check (F583*r) S583) = true := by decide +kernel
private theorem sBound583 : T583 < (S583+1)^2 := by decide +kernel
private theorem matches583 : (certs583.map Prod.fst) = cores (exps583.map Prod.fst) := by decide +kernel
private theorem T_eq_583 : divProd 583 = T583 := by decide +kernel
private theorem fact_583_checked : F583*T583 = factorial 583 := by
  change F583*T583 = factFrom 1 0 (500+83)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_583 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 583) : factorial 583/Q+1 ≠ y^2 := by
  rw [T_eq_583] at hd
  exact exclude exps583 certs583 fact_583_checked (by decide +kernel) (by decide +kernel)
    sBound583 matches583 check583 hQ hd
#print axioms exclude_583
private def F584 : Nat := 0x2ccb0c682ff3393d1f0f5a6e8cce5822818d93aefa29b87133a5fc2a07d35fcdfb47af3d97b9866ad31ec2e388b96c72d212423e0734343851a160322418219146049392938112569aadbaabaf3e9fe526d80acf71b0c38a5d38b42d5663ae0f89224100670a3a4b6d52873c14c15fbd77ffdb2300ed2a6c1e5e7174494adda99ab4eda0025d96e6de3fe2dcf5e5ebeda8c25c76ac1e17f44e3d91f8a45a5405f5fa79449b32a648308205f7fe2f9353cde9c415cc69d6d36db114fafe2f1d024cd20467926d71b87efb514823a73b356baaa1c6d935d27a7c9d30f074c74a4dee827b322f908a169f6d329d64e307eba9822f2feb49980908ec1fe8ec8f7c816a3855251017691c34a0de54e0165c82e28fe82c5680befd2300eb45e4e7c497cca78b54e1a55b50877c0c42deded309eb0642dc4259c1817d2583e15db6465da2712081d8dab7654763e4f41f4426db62190f601545ba1eedd4ab9c7f3aa7c2328948926b007ec40b91cc622009848aa06e89e1019826a81ba97753e47723f81b5f05fc7f8579ef4f4f514f9a819c399ebf56692921f715ca0954d3870add50938e804e10343718f14374e4f9a8d1482e7a59921e8e7f57024a38f5ce60bad492e2ca4b0c1c42063877f0624a4f7755d4fb3142b0a48c50a5a1548781ccaf2b541df2b96e9a11695366260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T584 : Nat := 116319195136
private def S584 : Nat := 341056
private def exps584 : List (Nat × Nat) := [(2, 12), (73, 4)]
private def certs584 : List (Nat × Gap) := [(1,⟨rootFrom (F584*1) (3593153045 <<< 2215) 16, 31301, 208638, 26281, 175177⟩), (73,⟨rootFrom (F584*73) (3837489134 <<< 2218) 16, 191177, 197478, 195273, 201709⟩), (2,⟨rootFrom (F584*2) (2540742884 <<< 2216) 16, 104521, 240282, 61023, 140285⟩), (146,⟨rootFrom (F584*146) (2713514589 <<< 2219) 16, 37819, 250487, 15246, 100979⟩)]
private theorem check584 : (certs584.all fun (r,w) => w.check (F584*r) S584) = true := by decide +kernel
private theorem sBound584 : T584 < (S584+1)^2 := by decide +kernel
private theorem matches584 : (certs584.map Prod.fst) = cores (exps584.map Prod.fst) := by decide +kernel
private theorem T_eq_584 : divProd 584 = T584 := by decide +kernel
private theorem fact_584_checked : F584*T584 = factorial 584 := by
  change F584*T584 = factFrom 1 0 (500+84)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_584 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 584) : factorial 584/Q+1 ≠ y^2 := by
  rw [T_eq_584] at hd
  exact exclude exps584 certs584 fact_584_checked (by decide +kernel) (by decide +kernel)
    sBound584 matches584 check584 hQ hd
#print axioms exclude_584
private def F585 : Nat := 0x1377d5ce5d1134455005607e40206dddb3fa37b2e6be9c73ffcc054402cd1a570ce5955b177d1ed8f082430b4276fdfcd254fd2d595647fcfefdf2196346843e24eec4ae42160e504713e08fbd8e31b8ae3011eddee7a5e63d9fe90ff5e43c4872d64e85d8060abb96a9b1e3c24c26a8858eb133ec24bcbc75aebdef4876b592d3b3b825e321e2a70fa62780d29208925f049ce277899a1c77c22b553ca4e769ffbbb7b83bda0128a389e91e8b7ede4b6c142281218b0d2554426ce10c50ead5d260a51b2ee612477941550ce7caf020941cc2300bde2e44efa5828ce112e348a89c25ee89ed75903d0b65f8df128592c82c2d4cf9d11d8cdc5d31190329eaba9f7c12c140611210764c657a1bcda79e5e40961d8929976b863b14d69ac94a05b56bbc27f0d1d2990ccd554dbab19e684362360fa02fb75a198f8d775487414f37ae6d3f798fa79f45ea6dec3d84eff635754df66362f8a60e4631a49ab15b708f62880fcecd0f5abe632e277e47f3f0b2b50e4eff1f3fa04cf83201df1a0b2e0e8a9f7e52cecd6a77cf36849325f1ef5a1b0bea8c041169c629d350c42b9cd203c098f40f1c039b6008dd79ea9c6375bd20921556714e9eea55e3df54be652f8a39e53cbf2f2599ef4c4d98e2d03759df80d29fbac404ca337999d873089c0039dd092cb27ad64f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T585 : Nat := 40080690652640625
private def S585 : Nat := 200201625
private def exps585 : List (Nat × Nat) := [(3, 12), (5, 6), (13, 6)]
private def certs585 : List (Nat × Gap) := [(1,⟨rootFrom (F585*1) (2368818179 <<< 2211) 16, 27840035, 185962544, 19282774, 128802773⟩), (13,⟨rootFrom (F585*13) (4270447704 <<< 2212) 16, 45238355, 174832979, 41101199, 158844084⟩), (5,⟨rootFrom (F585*5) (2648419238 <<< 2212) 16, 92109641, 95736898, 133420694, 138674771⟩), (65,⟨rootFrom (F585*65) (2387252840 <<< 2214) 16, 2329085, 136072649, 3094899, 180813970⟩), (3,⟨rootFrom (F585*3) (4102913440 <<< 2211) 16, 53577502, 136626423, 34605933, 88247579⟩), (39,⟨rootFrom (F585*39) (3698316197 <<< 2213) 16, 33198262, 123183363, 48358595, 179436332⟩), (15,⟨rootFrom (F585*15) (2293598340 <<< 2213) 16, 94459266, 105714331, 120629065, 135002329⟩), (195,⟨rootFrom (F585*195) (4134843209 <<< 2214) 16, 32408273, 140236506, 45483683, 196816189⟩)]
private theorem check585 : (certs585.all fun (r,w) => w.check (F585*r) S585) = true := by decide +kernel
private theorem sBound585 : T585 < (S585+1)^2 := by decide +kernel
private theorem matches585 : (certs585.map Prod.fst) = cores (exps585.map Prod.fst) := by decide +kernel
private theorem T_eq_585 : divProd 585 = T585 := by decide +kernel
private theorem fact_585_checked : F585*T585 = factorial 585 := by
  change F585*T585 = factFrom 1 0 (500+85)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_585 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 585) : factorial 585/Q+1 ≠ y^2 := by
  rw [T_eq_585] at hd
  exact exclude exps585 certs585 fact_585_checked (by decide +kernel) (by decide +kernel)
    sBound585 matches585 check585 hQ hd
#print axioms exclude_585
private def F586 : Nat := 0x4bb0c5c966a274809fd5898f4f2a3cc757550ffdb4056ac4e53aec38e85e4db785acd2a1f1804905e56b209a01b9e3d1d3a40fb5998330f79adc62debd532049f60bf277a2b1a785d3adfc0d314381971c7b402298ee39d86615320bb1e124f05399c23614722f3310b9d98a94a14f07fe031b028c7edb342545a24b1c6fc9ff64b234e3d28b10628f939d5286220bb9dabcdde1225296e395e28961f681d4cd3a3a7e47fd1911c51c90aa1299232b2c06a7d299d7c02afda030c71d008ad8a342745cc173870b07b59ba82b7dc6c21f6088967bf85f19f507e6c5e7df6a09162b7c9aafb3677ee2746cf90cd87075302011f99540254cd6c7dac090b70c42faa03e63cbd96b4cf9453c27a409a63bab0a1b4b0716611dcd7576148901235512e9daef4a54f06697755ea21389e3dd8528a4b760643f91b6620d0756a8927c471bed0a790b5bdffda041d4fdd0827f2a9c313b2788f69a381ae3bee854c9e2d1dfaa32b5e03e521b99e4c37928f6a3627f1f3bf42eb5b246ac7afb40f1d2a02bbe0aac8d9fcd65d51278cbc31bc43dd962e16f52ae1a5f2b81130acf8b4258a229e3191cdeeaf057ea0482ec0eba7afafc26f5ac0991908d1a0110e86e8bef49a1e7fda9ea2146eee1fb0ef13a9937f2f52616efd893bddc3199a8972661da0854902ddb762ebfe9717b403dabaf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T586 : Nat := 343396
private def S586 : Nat := 586
private def exps586 : List (Nat × Nat) := [(2, 2), (293, 2)]
private def certs586 : List (Nat × Gap) := [(1,⟨rootFrom (F586*1) (2335396459 <<< 2234) 16, 424, 535, 191, 241⟩), (293,⟨rootFrom (F586*293) (2498471759 <<< 2238) 16, 229, 498, 63, 137⟩), (2,⟨rootFrom (F586*2) (3302749345 <<< 2234) 16, 1, 286, 2, 571⟩), (586,⟨rootFrom (F586*586) (3533372647 <<< 2238) 16, 350, 411, 241, 283⟩)]
private theorem check586 : (certs586.all fun (r,w) => w.check (F586*r) S586) = true := by decide +kernel
private theorem sBound586 : T586 < (S586+1)^2 := by decide +kernel
private theorem matches586 : (certs586.map Prod.fst) = cores (exps586.map Prod.fst) := by decide +kernel
private theorem T_eq_586 : divProd 586 = T586 := by decide +kernel
private theorem fact_586_checked : F586*T586 = factorial 586 := by
  change F586*T586 = factFrom 1 0 (500+86)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_586 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 586) : factorial 586/Q+1 ≠ y^2 := by
  rw [T_eq_586] at hd
  exact exclude exps586 certs586 fact_586_checked (by decide +kernel) (by decide +kernel)
    sBound586 matches586 check586 hQ hd
#print axioms exclude_586
private def F587 : Nat := 0x18c9a8d1d414d13bb478000fd6dab2cdff256b1fe371ab26719af326a5f70c1f0b2ea82dc954f54a0690fc79f77336aff1f99126068142ec026ecefff64be649c0ac0b1c765f827ed761d11479035dc332f38bf1a489ba2112744e76ecf59da7153cd1665263a1dd8ee901123e6b309ffbcb57db2e6f363cdc79c5256d94cb0c9ba3cd4aa0ee0b326b09854c2bcdcbcb92368c80afcbc08a9190a3623d28a626e2a2f26586ceb2fe077a0f365db710ae27c0fb3be2341e8435b321610b32b870bd2e17f5595bb8587b15350b982d7488230ed31a22c77301eae1af0d4ebe1b704ae74b2f6cb673815cc544f2992c9a1cadecaaf684f50721318caf4294762bba5034d6921cd88001fd10b2725c29f8b7e42c0eaad6eff770ce48d6bb1b07a86714e6330fdd7f8774f74fa8ff7a8f07c650deab4eb8ec8271d4adc8c87cee12e39090f987427c8b4370f8b726cc061071be0d2e61933e5462c22c57ffd96e6a801fa99ea1e86b20c72a7eb714e06e7f632c6604541841005d5d91b962d581ac74bb394260d45695aa8e8fdfa8ca0a9d0a3e3e18433964c26d4101f2b11658cf03414c2f7420afbc0c267310b91ad5c970cc4e2941e25533f0f9855bdfc25de331e2ddf7a6225cfc5910b106357762f7ded89104907572e834099d548259f199156ce38488883cd0d8ccea2f3a8246ac35c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T587 : Nat := 587
private def S587 : Nat := 24
private def exps587 : List (Nat × Nat) := [(587, 1)]
private def certs587 : List (Nat × Gap) := [(1,⟨rootFrom (F587*1) (2672934228 <<< 2243) 16, 5, 12, 8, 19⟩), (587,⟨rootFrom (F587*587) (4047504500 <<< 2247) 16, 19, 20, 20, 21⟩)]
private theorem check587 : (certs587.all fun (r,w) => w.check (F587*r) S587) = true := by decide +kernel
private theorem sBound587 : T587 < (S587+1)^2 := by decide +kernel
private theorem matches587 : (certs587.map Prod.fst) = cores (exps587.map Prod.fst) := by decide +kernel
private theorem T_eq_587 : divProd 587 = T587 := by decide +kernel
private theorem fact_587_checked : F587*T587 = factorial 587 := by
  change F587*T587 = factFrom 1 0 (500+87)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_587 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 587) : factorial 587/Q+1 ≠ y^2 := by
  rw [T_eq_587] at hd
  exact exclude exps587 certs587 fact_587_checked (by decide +kernel) (by decide +kernel)
    sBound587 matches587 check587 hQ hd
#print axioms exclude_587
private def F588 : Nat := 0x12c8920423cee14a8b3157fd0245e9fa27ced3362fe487d4175a3678d95df0bad1bd88f353e23d728a7c19e152a95f5c1628ef7dd3cebc593a4847469c837e2d074f4dd550f3aff996a53b0efdbc5f336c5b75d3768d373634091dca2d691799e5f206ee659d0aaa570b1b254039855e64b9323305378394482a34d91f72ab7607eaef81b84a473f9efc1f313628131fc1839c5273461360697fa9debc1a523de208166d5140db6f287222d9555d588740ac863cc0b668b8bc713c6ef6077416d9f63bebba776de78a2e88b12d64ae190326f27c9d2a74246ce2eb0ac93bd4e1ba19bb9e395d94d01e5a85c9f0f1f4a851be4321440c7ae45151651c0e881eebebe1406e78f48e735261bada00d957c49b92738594311107d40dc8d7b2b26c2d63d7610391fbecf47c0f5536095b6d65ae780f550854a63c1e61a847c6ee68a2ee5e97a67959d604026dac87de8a61d264d7054c82ab88e9f38861b3761931284fc54ff95fb447970d6130057c294c40b7c8f927ac1d5683c71133c464c54f7d22e63494e2e7586f94fc94ea29acb4eecfdae633907574fabfed94381872ca6e37df072544e5cc5fd01478bb8efc8a57dead11ffa8c0927fde72064c2e09754dfbaeb1d591e008c71567b4a7d6d1103c10b7e183433178c6f74164f64838574dcada2ffff76aa858a9974000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T588 : Nat := 8402256487427963005698048
private def S588 : Nat := 2898664604163
private def exps588 : List (Nat × Nat) := [(2, 18), (3, 9), (7, 18)]
private def certs588 : List (Nat × Gap) := [(1,⟨rootFrom (F588*1) (2326793704 <<< 2211) 16, 129188187731, 219043163924, 1704426055604, 2889914956245⟩), (7,⟨rootFrom (F588*7) (3078058746 <<< 2212) 16, 1841888283181, 2396183822159, 440575248241, 573161408278⟩), (3,⟨rootFrom (F588*3) (4030124913 <<< 2211) 16, 2219049378123, 2289564858857, 794832977201, 820090652872⟩), (21,⟨rootFrom (F588*21) (2665677069 <<< 2213) 16, 196171269841, 431017486944, 1248355478459, 2742822848495⟩), (2,⟨rootFrom (F588*2) (3290583213 <<< 2211) 16, 416540902587, 700400481470, 1437824348462, 2417656608697⟩), (14,⟨rootFrom (F588*14) (2176516212 <<< 2213) 16, 629016830824, 883764082003, 2007835247123, 2820993949657⟩), (6,⟨rootFrom (F588*6) (2849728655 <<< 2212) 16, 1637897181993, 2724711452030, 853371758687, 1419620125913⟩), (42,⟨rootFrom (F588*42) (3769836663 <<< 2213) 16, 1097968518751, 1717195786628, 1118017618787, 1748552086485⟩)]
private theorem check588 : (certs588.all fun (r,w) => w.check (F588*r) S588) = true := by decide +kernel
private theorem sBound588 : T588 < (S588+1)^2 := by decide +kernel
private theorem matches588 : (certs588.map Prod.fst) = cores (exps588.map Prod.fst) := by decide +kernel
private theorem T_eq_588 : divProd 588 = T588 := by decide +kernel
private theorem fact_588_checked : F588*T588 = factorial 588 := by
  change F588*T588 = factFrom 1 0 (500+88)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_588 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 588) : factorial 588/Q+1 ≠ y^2 := by
  rw [T_eq_588] at hd
  exact exclude exps588 certs588 fact_588_checked (by decide +kernel) (by decide +kernel)
    sBound588 matches588 check588 hQ hd
#print axioms exclude_588
theorem band_579_589 {n Q y : Nat} (lo : 579 ≤ n) (hi : n < 589) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn579 : n=579
  · subst n; exact exclude_579 hQ hd
  by_cases hn580 : n=580
  · subst n; exact exclude_580 hQ hd
  by_cases hn581 : n=581
  · subst n; exact exclude_581 hQ hd
  by_cases hn582 : n=582
  · subst n; exact exclude_582 hQ hd
  by_cases hn583 : n=583
  · subst n; exact exclude_583 hQ hd
  by_cases hn584 : n=584
  · subst n; exact exclude_584 hQ hd
  by_cases hn585 : n=585
  · subst n; exact exclude_585 hQ hd
  by_cases hn586 : n=586
  · subst n; exact exclude_586 hQ hd
  by_cases hn587 : n=587
  · subst n; exact exclude_587 hQ hd
  by_cases hn588 : n=588
  · subst n; exact exclude_588 hQ hd
  omega
end KihelFarey
