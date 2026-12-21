module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F299 : Nat := 0x1843f3c0240b9e93c13e58f181ffb5a289561fd6aa8964edf6aea838e892e6b89f79e84d7e6f4a8a21ab5e7f92f66a598d6b740f41ed37ca4dd08cdf840ab45cc7bf374c5926240cbe0f2f3d3e90decd0fb4194b8c71582ee3a9be231aa13cdca96326124992f7adc8c7aae13d1cf13b69a342ccef0f1a26039efb421b8590d73a4d78babd862d8245b3837e2733c767f6d8d0296e2e106d243dd9d1bf6fe2d93bcf1a2c270e4179b74a57fe7ca6529156f625726e9e93883fe2a3b330aa34c747ac8b459f4a7c6649daafe0cec5677d34f4bd95724196e40000000000000000000000000000000000000000000000000000000000000000000000000
private def T299 : Nat := 89401
private def S299 : Nat := 299
private def exps299 : List (Nat × Nat) := [(13, 2), (23, 2)]
private def certs299 : List (Nat × Gap) := [(1,⟨rootFrom (F299*1) (2644624047 <<< 977) 16, 199, 271, 47, 64⟩), (23,⟨rootFrom (F299*23) (3170792843 <<< 979) 16, 298, 299, 1, 1⟩), (13,⟨rootFrom (F299*13) (2383831902 <<< 979) 16, 242, 269, 251, 279⟩), (299,⟨rootFrom (F299*299) (2858114045 <<< 981) 16, 165, 266, 116, 187⟩)]
private theorem check299 : (certs299.all fun (r,w) => w.check (F299*r) S299) = true := by decide +kernel
private theorem sBound299 : T299 < (S299+1)^2 := by decide +kernel
private theorem matches299 : (certs299.map Prod.fst) = cores (exps299.map Prod.fst) := by decide +kernel
private theorem T_eq_299 : divProd 299 = T299 := by decide +kernel
private theorem fact_299_checked : F299*T299 = factorial 299 := by
  change F299*T299 = factFrom 1 0 (200+99)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_299 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 299) : factorial 299/Q+1 ≠ y^2 := by
  rw [T_eq_299] at hd
  exact exclude exps299 certs299 fact_299_checked (by decide +kernel) (by decide +kernel)
    sBound299 matches299 check299 hQ hd
#print axioms exclude_299
private def F300 : Nat := 0x94e8a48e7ff7ba966a42938686223f28e7bdd739f4e7d3c08eb02166f25097ed0df08168d4426020009e3ae98289c304243245f3b810f2c015e88fb1dca8e6ae6479c9ba404f9d6484835fc01470dabe6894b4747ba387982f24bdcd7ead5a9a22e5121886fbb30e87422cac350366defa50dccc7feb1e6e3dc93a218a25a8837e846be8b32f4f8297a55e0a449520cbec598eb46a3e4921dbbfb0d899d74b649e5e264077a8d41d74a82445a0f108200e1c1f72d8133e2a937d43550872f411695674ae2ff2c61933a4af713dd070eaf35ef44000000000000000000000000000000000000000000000000000000000000000000000
private def T300 : Nat := 19683000000000000000000
private def S300 : Nat := 140296115413
private def exps300 : List (Nat × Nat) := [(2, 18), (3, 9), (5, 18)]
private def certs300 : List (Nat × Gap) := [(1,⟨rootFrom (F300*1) (3275668947 <<< 952) 16, 73166354629, 136497542509, 23560581782, 43954103353⟩), (5,⟨rootFrom (F300*5) (3662309218 <<< 953) 16, 4734087515, 10856724782, 57028038068, 130782904245⟩), (3,⟨rootFrom (F300*3) (2836812522 <<< 953) 16, 12161266858, 14209515331, 110388443015, 128980499458⟩), (15,⟨rootFrom (F300*15) (3171652819 <<< 954) 16, 11486710350, 15637687849, 97057328149, 132131145890⟩), (2,⟨rootFrom (F300*2) (2316247725 <<< 953) 16, 52915638739, 66429646650, 77141931395, 96843038591⟩), (10,⟨rootFrom (F300*10) (2589643683 <<< 954) 16, 3350732037, 73496962931, 5348472626, 117316601265⟩), (6,⟨rootFrom (F300*6) (4011858743 <<< 953) 16, 104255993723, 126526027588, 67947166249, 82461302457⟩), (30,⟨rootFrom (F300*30) (2242697216 <<< 955) 16, 23800571052, 66875124295, 33306998071, 93586394672⟩)]
private theorem check300 : (certs300.all fun (r,w) => w.check (F300*r) S300) = true := by decide +kernel
private theorem sBound300 : T300 < (S300+1)^2 := by decide +kernel
private theorem matches300 : (certs300.map Prod.fst) = cores (exps300.map Prod.fst) := by decide +kernel
private theorem T_eq_300 : divProd 300 = T300 := by decide +kernel
private theorem fact_300_checked : F300*T300 = factorial 300 := by
  change F300*T300 = factFrom 1 0 (300+0)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_300 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 300) : factorial 300/Q+1 ≠ y^2 := by
  rw [T_eq_300] at hd
  exact exclude exps300 certs300 fact_300_checked (by decide +kernel) (by decide +kernel)
    sBound300 matches300 check300 hQ hd
#print axioms exclude_300
private def F301 : Nat := 0x20fde345dffcf172959784d73c6fd0fa6ac162cc60cdb65da6d860a5b65a785d79132534e9c9b8622b12b9ac06cceb5536c074a363f0ca85524e7503bfa8908f429d2dc88069c60ede5fa21b8bda137a7d468bf1d5554e75df21c22bb67c31c29110635a88589e21ce05327c78396ea99892ef5e2466578b914a22b623e48f77633f47885a5884dfbea8d14e9fddc3ec24f5d030ccebd67ec5ad21e69bd4d8f0d491d60354277aa07856090e930d5c4d2c2aa3ec7903ae92f213adc92be1d0a5ac81fa659960289675481be75bcf2f8f3b059f59e72cb1c1fa700000000000000000000000000000000000000000000000000000000000000000000000000
private def T301 : Nat := 90601
private def S301 : Nat := 301
private def exps301 : List (Nat × Nat) := [(7, 2), (43, 2)]
private def certs301 : List (Nat × Gap) := [(1,⟨rootFrom (F301*1) (3083703013 <<< 985) 16, 38, 73, 139, 267⟩), (43,⟨rootFrom (F301*43) (2527649117 <<< 988) 16, 100, 171, 131, 224⟩), (7,⟨rootFrom (F301*7) (4079355645 <<< 986) 16, 47, 66, 193, 271⟩), (301,⟨rootFrom (F301*301) (3343765483 <<< 989) 16, 155, 206, 76, 101⟩)]
private theorem check301 : (certs301.all fun (r,w) => w.check (F301*r) S301) = true := by decide +kernel
private theorem sBound301 : T301 < (S301+1)^2 := by decide +kernel
private theorem matches301 : (certs301.map Prod.fst) = cores (exps301.map Prod.fst) := by decide +kernel
private theorem T_eq_301 : divProd 301 = T301 := by decide +kernel
private theorem fact_301_checked : F301*T301 = factorial 301 := by
  change F301*T301 = factFrom 1 0 (300+1)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_301 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 301) : factorial 301/Q+1 ≠ y^2 := by
  rw [T_eq_301] at hd
  exact exclude exps301 certs301 fact_301_checked (by decide +kernel) (by decide +kernel)
    sBound301 matches301 check301 hQ hd
#print axioms exclude_301
private def F302 : Nat := 0x26a9a24d501180f9dc06d9ec3eed8355321e5e4ceb3b2358425ff9646be2f10211d2bb1bd385e15a025317cac3c54d25e260d0872bac122721c4be868095eed68f76fbebc6d489a440905467dd2c12f06d8b45a965f3f5af6c780fa7d7a9d39fdaccd3003923d99abc0efc0e0e7732bf37bae4b447f2a607bd588d00a2229cb22f0ee875eec69a18f8d508b3a39a87a10273c99500d55e7276a42744876e79f3bc7211a9dac2fe52f934b0fdbec257ae2206c712e0b748f6436dbe57cb1c3e13cb280aa8af700df990aa88914efa47556fae2ccc4b1975a65ed6c80000000000000000000000000000000000000000000000000000000000000000000000000
private def T302 : Nat := 91204
private def S302 : Nat := 302
private def exps302 : List (Nat × Nat) := [(2, 2), (151, 2)]
private def certs302 : List (Nat × Gap) := [(1,⟨rootFrom (F302*1) (3338224857 <<< 989) 16, 153, 191, 149, 186⟩), (151,⟨rootFrom (F302*151) (2563799613 <<< 993) 16, 20, 59, 99, 292⟩), (2,⟨rootFrom (F302*2) (2360481433 <<< 990) 16, 73, 109, 144, 215⟩), (302,⟨rootFrom (F302*302) (3625760183 <<< 993) 16, 205, 293, 7, 10⟩)]
private theorem check302 : (certs302.all fun (r,w) => w.check (F302*r) S302) = true := by decide +kernel
private theorem sBound302 : T302 < (S302+1)^2 := by decide +kernel
private theorem matches302 : (certs302.map Prod.fst) = cores (exps302.map Prod.fst) := by decide +kernel
private theorem T_eq_302 : divProd 302 = T302 := by decide +kernel
private theorem fact_302_checked : F302*T302 = factorial 302 := by
  change F302*T302 = factFrom 1 0 (300+2)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_302 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 302) : factorial 302/Q+1 ≠ y^2 := by
  rw [T_eq_302] at hd
  exact exclude exps302 certs302 fact_302_checked (by decide +kernel) (by decide +kernel)
    sBound302 matches302 check302 hQ hd
#print axioms exclude_302
private def F303 : Nat := 0x2d75947f42a54470fa604b15790a24f118c701dc86cd12781410220d6d95c0ffe978a25d45bcb74a5f976073261b5a247a6608322766fae379f657333e2259862e0b771269b7a80433e32777da1cc25c68eee9137e8ad8ad60af8b1ee4886842551aff02d631e000d3bec46e41c63644c4427e7782e7f54d9d74f65ee8e1c0b7af8ac1ab4c5aea124c9a0fca07cbe9be0a4a11cfa1ff1a349af1759dc39f5980b57b15d9e46675d4dc2b7c4da040fec6ec34c63dc983707e9913dfc3b7255da3133d60b44e625df32080103b6f0a28487497f9b755ecddac06d31ce00000000000000000000000000000000000000000000000000000000000000000000000000
private def T303 : Nat := 91809
private def S303 : Nat := 303
private def exps303 : List (Nat × Nat) := [(3, 2), (101, 2)]
private def certs303 : List (Nat × Gap) := [(1,⟨rootFrom (F303*1) (3619772136 <<< 993) 16, 89, 161, 157, 284⟩), (101,⟨rootFrom (F303*101) (2273641234 <<< 997) 16, 202, 271, 41, 55⟩), (3,⟨rootFrom (F303*3) (3134814626 <<< 994) 16, 33, 241, 10, 73⟩), (303,⟨rootFrom (F303*303) (3938062135 <<< 997) 16, 183, 199, 103, 112⟩)]
private theorem check303 : (certs303.all fun (r,w) => w.check (F303*r) S303) = true := by decide +kernel
private theorem sBound303 : T303 < (S303+1)^2 := by decide +kernel
private theorem matches303 : (certs303.map Prod.fst) = cores (exps303.map Prod.fst) := by decide +kernel
private theorem T_eq_303 : divProd 303 = T303 := by decide +kernel
private theorem fact_303_checked : F303*T303 = factorial 303 := by
  change F303*T303 = factFrom 1 0 (300+3)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_303 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 303) : factorial 303/Q+1 ≠ y^2 := by
  rw [T_eq_303] at hd
  exact exclude exps303 certs303 fact_303_checked (by decide +kernel) (by decide +kernel)
    sBound303 matches303 check303 hQ hd
#print axioms exclude_303
private def F304 : Nat := 0x20067bd0ca5ed9f3b590e1cad0e008211eb7ffc4f179f9d031aa7061f080f0ab23bf32e973845297c95dc4942f35db2043e165eda769747d509ed9efeb78f24d6163d8d15846a45956a4bc28b466cebdfb17d9949187d6ea19800ccc9f25ad8f3df90a16781e6aed5b78a44ad871c1a1aa7bc5e317b6221cf174f69b8eda1dac0f6147bd6711c2cea46afa6683d96d7af751cb385d3c92633e73a8d0ea54259dd0d9f934c29b69913be903e00c98d0bb5f8cd446e85690764a5a175af80908f9a2652acf46896425f05345c37d93364a7687c9915ff7675f1d615ae0000000000000000000000000000000000000000000000000000000000000000000000
private def T304 : Nat := 2596377985024
private def S304 : Nat := 1611328
private def exps304 : List (Nat × Nat) := [(2, 20), (19, 5)]
private def certs304 : List (Nat × Gap) := [(1,⟨rootFrom (F304*1) (3038202098 <<< 985) 16, 855460, 916229, 1362649, 1459447⟩), (19,⟨rootFrom (F304*19) (3310803978 <<< 987) 16, 10085, 895361, 10236, 908767⟩), (2,⟨rootFrom (F304*2) (2148333306 <<< 986) 16, 364123, 778353, 422142, 902375⟩), (38,⟨rootFrom (F304*38) (2341091944 <<< 988) 16, 99650, 163323, 932337, 1528069⟩)]
private theorem check304 : (certs304.all fun (r,w) => w.check (F304*r) S304) = true := by decide +kernel
private theorem sBound304 : T304 < (S304+1)^2 := by decide +kernel
private theorem matches304 : (certs304.map Prod.fst) = cores (exps304.map Prod.fst) := by decide +kernel
private theorem T_eq_304 : divProd 304 = T304 := by decide +kernel
private theorem fact_304_checked : F304*T304 = factorial 304 := by
  change F304*T304 = factFrom 1 0 (300+4)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_304 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 304) : factorial 304/Q+1 ≠ y^2 := by
  rw [T_eq_304] at hd
  exact exclude exps304 certs304 fact_304_checked (by decide +kernel) (by decide +kernel)
    sBound304 matches304 check304 hQ hd
#print axioms exclude_304
private def F305 : Nat := 0x3f7990c421dc25d703484e75995f19e71aecd6f29b7abba7c6655f233c70f7f29d8d89ff13b263ad572a68007969eb89d44080c90d2079601b6c27a22d711bdce6e9975524d30b87c8051e5235a30309540e92a8de3a3e70fcc8bcdb650db36b0812cafae35d18c01608a70421a2051c33f47465980a83a55fb102087bcb7e1e57c501186d5bf6047806a6d7bf47830db75b1f128df8e96b6ded470c4a113ba84e3707275253059ed538255f19ff349259f82b1e596bb7025be966d17870b23a2b45058deb4a30fae3c3264583e91cfe8ee229cfa4a841029a39a572aa000000000000000000000000000000000000000000000000000000000000000000000000000
private def T305 : Nat := 93025
private def S305 : Nat := 305
private def exps305 : List (Nat × Nat) := [(5, 2), (61, 2)]
private def certs305 : List (Nat × Gap) := [(1,⟨rootFrom (F305*1) (4277310402 <<< 1001) 16, 8, 9, 265, 298⟩), (61,⟨rootFrom (F305*61) (4175857773 <<< 1004) 16, 61, 290, 4, 19⟩), (5,⟨rootFrom (F305*5) (2391089205 <<< 1003) 16, 89, 253, 19, 54⟩), (305,⟨rootFrom (F305*305) (2334375461 <<< 1006) 16, 82, 109, 161, 214⟩)]
private theorem check305 : (certs305.all fun (r,w) => w.check (F305*r) S305) = true := by decide +kernel
private theorem sBound305 : T305 < (S305+1)^2 := by decide +kernel
private theorem matches305 : (certs305.map Prod.fst) = cores (exps305.map Prod.fst) := by decide +kernel
private theorem T_eq_305 : divProd 305 = T305 := by decide +kernel
private theorem fact_305_checked : F305*T305 = factorial 305 := by
  change F305*T305 = factFrom 1 0 (300+5)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_305 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 305) : factorial 305/Q+1 ≠ y^2 := by
  rw [T_eq_305] at hd
  exact exclude exps305 certs305 fact_305_checked (by decide +kernel) (by decide +kernel)
    sBound305 matches305 check305 hQ hd
#print axioms exclude_305
private def F306 : Nat := 0x24eca9d6a6222be4a5cf1ffdd09573aefaf1f637f284f066a8f0b2e48bc78bec0c7d1d1c0f2358003f2dc4ccfccec62283c04625e2afa5cad9604374e2ceb88216003bdebfb41e93e0fddc4698cad39d2d6e1839e5c767b1b680bf97e578ea92e5bb49d9d8f73a241972f40bca3a92696c4e6c8ef022da7d04d14b06e760311b061cf2beecf7acf2ec7365cc4d2402ae71c978a7e8fc150e9bc398d768e349e85ea3039a289ebf9e37fbf3808fe1abc84d0ad65d460816a9649e021e1e59c8788b39ad3575a06a1ff3ddd76d659ed379d2138753c9ce65f2c5d9d00000000000000000000000000000000000000000000000000000000000000000000000000
private def T306 : Nat := 820972403643456
private def S306 : Nat := 28652616
private def exps306 : List (Nat × Nat) := [(2, 6), (3, 12), (17, 6)]
private def certs306 : List (Nat × Gap) := [(1,⟨rootFrom (F306*1) (3262323234 <<< 989) 16, 17984669, 21690706, 7966134, 9607687⟩), (17,⟨rootFrom (F306*17) (3362725819 <<< 991) 16, 4953417, 12109051, 10244155, 25042712⟩), (3,⟨rootFrom (F306*3) (2825254796 <<< 990) 16, 16474359, 20288699, 8910050, 10973011⟩), (51,⟨rootFrom (F306*51) (2912205985 <<< 992) 16, 734381, 13651134, 1125038, 20912911⟩), (2,⟨rootFrom (F306*2) (2306810881 <<< 990) 16, 6859625, 13010244, 9905979, 18788083⟩), (34,⟨rootFrom (F306*34) (2377806230 <<< 992) 16, 10258949, 23862222, 2375597, 5525617⟩), (6,⟨rootFrom (F306*6) (3995513649 <<< 990) 16, 11432434, 24442619, 2177563, 4655644⟩), (102,⟨rootFrom (F306*102) (4118481201 <<< 992) 16, 2633197, 17981251, 1667800, 11388867⟩)]
private theorem check306 : (certs306.all fun (r,w) => w.check (F306*r) S306) = true := by decide +kernel
private theorem sBound306 : T306 < (S306+1)^2 := by decide +kernel
private theorem matches306 : (certs306.map Prod.fst) = cores (exps306.map Prod.fst) := by decide +kernel
private theorem T_eq_306 : divProd 306 = T306 := by decide +kernel
private theorem fact_306_checked : F306*T306 = factorial 306 := by
  change F306*T306 = factFrom 1 0 (300+6)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_306 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 306) : factorial 306/Q+1 ≠ y^2 := by
  rw [T_eq_306] at hd
  exact exclude exps306 certs306 fact_306_checked (by decide +kernel) (by decide +kernel)
    sBound306 matches306 check306 hQ hd
#print axioms exclude_306
private def F307 : Nat := 0x6bb264b0c07065b1c715fa40ff10b6f5b37a5831e91f76c7b1106e13a3a6d6c24cd613173585669f27430e750c5039e8ad686f6697e4ac77d3a3bdb6f5e2dc841b9b1c0cc61613bab4339243c02cb785f79dbf290c17a22e50db00eb5c1ec175c780d847aa8e0a414187e8fb3f5645c8bfb7266dc91bb890112aae716abe0a94a6912e5105ed036d09993aa00d00aedb6a8030af6582e176935d07dad60095255c8195322aff8a36b501756f4b76976ca31a596d09e8633c72a3df568033f12f1c0f0b50c67abc407fa73108a1f9c5e50023ba9459dbc65c10d1ce5167777eb4000000000000000000000000000000000000000000000000000000000000000000000000000
private def T307 : Nat := 307
private def S307 : Nat := 17
private def exps307 : List (Nat × Nat) := [(307, 1)]
private def certs307 : List (Nat × Gap) := [(1,⟨rootFrom (F307*1) (2785745111 <<< 1014) 16, 16, 17, 1, 1⟩), (307,⟨rootFrom (F307*307) (3050637342 <<< 1018) 16, 3, 4, 13, 17⟩)]
private theorem check307 : (certs307.all fun (r,w) => w.check (F307*r) S307) = true := by decide +kernel
private theorem sBound307 : T307 < (S307+1)^2 := by decide +kernel
private theorem matches307 : (certs307.map Prod.fst) = cores (exps307.map Prod.fst) := by decide +kernel
private theorem T_eq_307 : divProd 307 = T307 := by decide +kernel
private theorem fact_307_checked : F307*T307 = factorial 307 := by
  change F307*T307 = factFrom 1 0 (300+7)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_307 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 307) : factorial 307/Q+1 ≠ y^2 := by
  rw [T_eq_307] at hd
  exact exclude exps307 certs307 fact_307_checked (by decide +kernel) (by decide +kernel)
    sBound307 matches307 check307 hQ hd
#print axioms exclude_307
private def F308 : Nat := 0x333b955ef8d3aebe40b70909e2db8c410410c5db3adb9da76064d64520a06b712a72c4e17537df9c8dba2996e0c1d8e1f4977eca249a3f75fafe84c5db6742207a10380e8b8ac931239a44f963618bafc194d150ed92456330b761279f4ce9fe23ab7cf8b9e1735d8ad6ca95e245ebd9682e2376120e9d20f8bf9bd10442db64a594024ad064261c20682984057c481e6101045fff93983c92d784a41a93e650e805f47d732a4fd05fae9d5a0150a2a49f31f2514634d4e17895970f60c30147bb15073b0988f3e18fe1baa389278397a0f907d404dea67979fcb592230000000000000000000000000000000000000000000000000000000000000000000000000
private def T308 : Nat := 853698068844544
private def S308 : Nat := 29218112
private def exps308 : List (Nat × Nat) := [(2, 12), (7, 6), (11, 6)]
private def certs308 : List (Nat × Gap) := [(1,⟨rootFrom (F308*1) (3842763878 <<< 997) 16, 27814171, 28138681, 12895178, 13045627⟩), (11,⟨rootFrom (F308*11) (3186251485 <<< 999) 16, 19216401, 27062515, 5033632, 7088879⟩), (7,⟨rootFrom (F308*7) (2541749392 <<< 999) 16, 6032353, 28308074, 2179432, 10227439⟩), (77,⟨rootFrom (F308*77) (4215014522 <<< 1000) 16, 2157105, 3292312, 17823373, 27203175⟩), (2,⟨rootFrom (F308*2) (2717244397 <<< 998) 16, 2491139, 4317170, 15674724, 27164461⟩), (22,⟨rootFrom (F308*22) (2253020032 <<< 1000) 16, 667015, 786638, 24741387, 29178527⟩), (14,⟨rootFrom (F308*14) (3594576463 <<< 999) 16, 20739101, 23706476, 13539335, 15476559⟩), (154,⟨rootFrom (F308*154) (2980465352 <<< 1001) 16, 15380878, 16912435, 20547325, 22593333⟩)]
private theorem check308 : (certs308.all fun (r,w) => w.check (F308*r) S308) = true := by decide +kernel
private theorem sBound308 : T308 < (S308+1)^2 := by decide +kernel
private theorem matches308 : (certs308.map Prod.fst) = cores (exps308.map Prod.fst) := by decide +kernel
private theorem T_eq_308 : divProd 308 = T308 := by decide +kernel
private theorem fact_308_checked : F308*T308 = factorial 308 := by
  change F308*T308 = factFrom 1 0 (300+8)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_308 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 308) : factorial 308/Q+1 ≠ y^2 := by
  rw [T_eq_308] at hd
  exact exclude exps308 certs308 fact_308_checked (by decide +kernel) (by decide +kernel)
    sBound308 matches308 check308 hQ hd
#print axioms exclude_308
theorem band_299_309 {n Q y : Nat} (lo : 299 ≤ n) (hi : n < 309) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn299 : n=299
  · subst n; exact exclude_299 hQ hd
  by_cases hn300 : n=300
  · subst n; exact exclude_300 hQ hd
  by_cases hn301 : n=301
  · subst n; exact exclude_301 hQ hd
  by_cases hn302 : n=302
  · subst n; exact exclude_302 hQ hd
  by_cases hn303 : n=303
  · subst n; exact exclude_303 hQ hd
  by_cases hn304 : n=304
  · subst n; exact exclude_304 hQ hd
  by_cases hn305 : n=305
  · subst n; exact exclude_305 hQ hd
  by_cases hn306 : n=306
  · subst n; exact exclude_306 hQ hd
  by_cases hn307 : n=307
  · subst n; exact exclude_307 hQ hd
  by_cases hn308 : n=308
  · subst n; exact exclude_308 hQ hd
  omega
end KihelFarey
