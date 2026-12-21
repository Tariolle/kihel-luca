module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F399 : Nat := 0x780f1ddd83b07783101f02a29739f4eaaeb73fbe30f7d8281050677aa891385511d8c7d44a875c57230a819783ef77e8e8cf87cea6d92fc689f03540223af576d828f64a93f9036de3b6ab9538cf37c362be1eb43e32b72fa060dfe67d7995f0e15157fcd0c96a88ab21bd09d60924c4d9ce5660f322ddea2871729205c585948451ccc4c5e7f11d60da6edb31d396af5fe69321e247b57b17e55676cc5731b1f3d99ccf9b8cff7d4597a323cd0d27ddfa430c97d10634e691936bb35d8b04c8321efbfd6b438338b97a77bb6f8aa23edc6f8968c5578fba4bbbddb4db299c3672b667a9823d5e48ad80c1f26e5846bf026fcaea67c6aad801fe097f1aa798cad5a40829694ff216dc41a40448021baacf1e58ffea30cd619ba7aefbfc656cbd69f3c78d66caed3c4216a604bd708ffc7e7da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T399 : Nat := 25344958401
private def S399 : Nat := 159201
private def exps399 : List (Nat × Nat) := [(3, 4), (7, 4), (19, 4)]
private def certs399 : List (Nat × Gap) := [(1,⟨rootFrom (F399*1) (2941286496 <<< 1390) 16, 84873, 105644, 88526, 110191⟩), (19,⟨rootFrom (F399*19) (3205192650 <<< 1392) 16, 28040, 102769, 32889, 120541⟩), (7,⟨rootFrom (F399*7) (3890956301 <<< 1391) 16, 54866, 82669, 54347, 81887⟩), (133,⟨rootFrom (F399*133) (4240071327 <<< 1393) 16, 8806, 142725, 1117, 18104⟩), (3,⟨rootFrom (F399*3) (2547228825 <<< 1391) 16, 27284, 27601, 142617, 144274⟩), (57,⟨rootFrom (F399*57) (2775778259 <<< 1393) 16, 4073, 114665, 4296, 120943⟩), (21,⟨rootFrom (F399*21) (3369667002 <<< 1392) 16, 144533, 145342, 46272, 46531⟩), (399,⟨rootFrom (F399*399) (3672009483 <<< 1394) 16, 13443, 16861, 122572, 153737⟩)]
private theorem check399 : (certs399.all fun (r,w) => w.check (F399*r) S399) = true := by decide +kernel
private theorem sBound399 : T399 < (S399+1)^2 := by decide +kernel
private theorem matches399 : (certs399.map Prod.fst) = cores (exps399.map Prod.fst) := by decide +kernel
private theorem T_eq_399 : divProd 399 = T399 := by decide +kernel
private theorem fact_399_checked : F399*T399 = factorial 399 := by
  change F399*T399 = factFrom 1 0 (300+99)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_399 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 399) : factorial 399/Q+1 ≠ y^2 := by
  rw [T_eq_399] at hd
  exact exclude exps399 certs399 fact_399_checked (by decide +kernel) (by decide +kernel)
    sBound399 matches399 check399 hQ hd
#print axioms exclude_399
private def F400 : Nat := 0x26f2f27e68b377ff0d54318e5483e9ac317913b61995665ae11a9d65a39e3e32d4578d4d48ec0f08dd86ec67487e5872893ecb400c8ac8c4ca2caa1e4101e786a065df3b1ea462edefa93e1f87533304b3f68bd421d65f001284264ace311bb3e05aa9f76bc23e5928c4ddabdf4f966a48a2cf168b234341df698067f6c5c6ba6781a982874759536099c6231a99519fc50db2782fa7997dc66a88bb382a9997407875fad9ed37382edcdcc7fda2220f1848dd4d0e1bd013ed64561e0e38922a55991fe8c5819a9783ae414e07cc2757017e9f1c405e3001bd8c4d04521a4339f97131daab944fca74d5cd4af1d0265da82ede2e63c25e82cf90249f45a00bda7489bb04c049ae320e05030169859c022946629204a4c9e80f55460dd1de445721d02c6d636c782eb4347fd0bdb9997850c55c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T400 : Nat := 32768000000000000000
private def S400 : Nat := 5724334022
private def exps400 : List (Nat × Nat) := [(2, 30), (5, 15)]
private def certs400 : List (Nat × Gap) := [(1,⟨rootFrom (F400*1) (3350565411 <<< 1379) 16, 1254194528, 3151248977, 1316465969, 3307710204⟩), (5,⟨rootFrom (F400*5) (3746046011 <<< 1380) 16, 466557483, 5675084059, 52448572, 637970809⟩), (2,⟨rootFrom (F400*2) (2369207523 <<< 1380) 16, 4015768129, 5182850867, 504033243, 650517920⟩), (10,⟨rootFrom (F400*10) (2648854537 <<< 1381) 16, 3859790254, 4186586635, 3170379435, 3438805556⟩)]
private theorem check400 : (certs400.all fun (r,w) => w.check (F400*r) S400) = true := by decide +kernel
private theorem sBound400 : T400 < (S400+1)^2 := by decide +kernel
private theorem matches400 : (certs400.map Prod.fst) = cores (exps400.map Prod.fst) := by decide +kernel
private theorem T_eq_400 : divProd 400 = T400 := by decide +kernel
private theorem fact_400_checked : F400*T400 = factorial 400 := by
  change F400*T400 = factFrom 1 0 (400+0)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_400 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 400) : factorial 400/Q+1 ≠ y^2 := by
  rw [T_eq_400] at hd
  exact exclude exps400 certs400 fact_400_checked (by decide +kernel) (by decide +kernel)
    sBound400 matches400 check400 hQ hd
#print axioms exclude_400
private def F401 : Nat := 0x452ff5d8055b65c06cf2399a45d6cc533c3322259cbd4287cef830d3fafbc96eeb8597225a30545b12d03a0ea5e76362702a3cab0dba4c321a7b6c12442a8611ce0c7836b6731f940f7784f4a3c6f29f45028a244567143fcaae8736bd7abc50d67ec86b5e4b862f61d9c7204e96bf8b87e608b34c065aa4bd51b648d5fc31579e782d471d9c3dd54f8bdea18a720ec669c06208d4e8b89cbb9c838955e3eebdffe539a539215f38ceee4dde4edc6c253258e0f544a5546836ccdc597a60f32143a3a62a58c5621d2095fe3eb945af159110ca9ab3894bbb0757e7a6cd24130a36d6fbfe3589a8251a0f1e415b676719a46078ac80dda110ef138830ecabfe7b44c1c632c1db6914e2922a7749988b742fd50b618b4a319d44e446fd08bf981c524950b7ae1fce5208ba1babbb801e17e15f8f0f8ba51ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T401 : Nat := 401
private def S401 : Nat := 20
private def exps401 : List (Nat × Nat) := [(401, 1)]
private def certs401 : List (Nat × Gap) := [(1,⟨rootFrom (F401*1) (2232817418 <<< 1412) 16, 11, 14, 15, 19⟩), (401,⟨rootFrom (F401*401) (2794508372 <<< 1416) 16, 5, 16, 6, 19⟩)]
private theorem check401 : (certs401.all fun (r,w) => w.check (F401*r) S401) = true := by decide +kernel
private theorem sBound401 : T401 < (S401+1)^2 := by decide +kernel
private theorem matches401 : (certs401.map Prod.fst) = cores (exps401.map Prod.fst) := by decide +kernel
private theorem T_eq_401 : divProd 401 = T401 := by decide +kernel
private theorem fact_401_checked : F401*T401 = factorial 401 := by
  change F401*T401 = factFrom 1 0 (400+1)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_401 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 401) : factorial 401/Q+1 ≠ y^2 := by
  rw [T_eq_401] at hd
  exact exclude exps401 certs401 fact_401_checked (by decide +kernel) (by decide +kernel)
    sBound401 matches401 check401 hQ hd
#print axioms exclude_401
private def F402 : Nat := 0x1bfcf18e4ad34c55bb00bc8edd9e3a7d1c43c910a374e37da833ff999560f9af151552bbc592d791422f0886cb611d5019e6c2bfe7d0e7d83c5410ec278f1bdc6a6de42a483d37bfc8e87608e2c3c9b483f03399deb53eb585aabefe18d4cc01cef18730af812353cc9ee600b7b93172b06e970a115fa1d82bbcc94dc077212ca68e3674c1be64bb8ee4b6d59e147cffa59c4c85592d8959f99c336eb9887c6af1ef9651b8b84f0c98a0cf90b79533ed2ac6e28e5c5952e88746d43a286fde5cc83c964b9e7293ef98f304c17fe3d88af24da7318114afe8d5c96827b020481c49436f78efec05d41b48266f63aabb2f9124b73b278aacec404f4a15a965bd8625f318e9acf12498ad6e89699da2c53bc413579fe9b85407285d28ef397653fae931a880865189405faad609632828e9a94aca7967f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T402 : Nat := 26115852816
private def S402 : Nat := 161604
private def exps402 : List (Nat × Nat) := [(2, 4), (3, 4), (67, 4)]
private def certs402 : List (Nat × Gap) := [(1,⟨rootFrom (F402*1) (2840248107 <<< 1403) 16, 21223, 92640, 25455, 111113⟩), (67,⟨rootFrom (F402*67) (2906054089 <<< 1406) 16, 118819, 146418, 129681, 159803⟩), (3,⟨rootFrom (F402*3) (2459727014 <<< 1404) 16, 2050, 3809, 86889, 161444⟩), (201,⟨rootFrom (F402*201) (2516716666 <<< 1407) 16, 108457, 128932, 105051, 124883⟩), (2,⟨rootFrom (F402*2) (4016717393 <<< 1403) 16, 54447, 149213, 21146, 57951⟩), (134,⟨rootFrom (F402*134) (4109781106 <<< 1406) 16, 71751, 110258, 34928, 53673⟩), (6,⟨rootFrom (F402*6) (3478579302 <<< 1404) 16, 28068, 141259, 5467, 27514⟩), (402,⟨rootFrom (F402*402) (3559174842 <<< 1407) 16, 22343, 91358, 33492, 136945⟩)]
private theorem check402 : (certs402.all fun (r,w) => w.check (F402*r) S402) = true := by decide +kernel
private theorem sBound402 : T402 < (S402+1)^2 := by decide +kernel
private theorem matches402 : (certs402.map Prod.fst) = cores (exps402.map Prod.fst) := by decide +kernel
private theorem T_eq_402 : divProd 402 = T402 := by decide +kernel
private theorem fact_402_checked : F402*T402 = factorial 402 := by
  change F402*T402 = factFrom 1 0 (400+2)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_402 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 402) : factorial 402/Q+1 ≠ y^2 := by
  rw [T_eq_402] at hd
  exact exclude exps402 certs402 fact_402_checked (by decide +kernel) (by decide +kernel)
    sBound402 matches402 check402 hQ hd
#print axioms exclude_402
private def F403 : Nat := 0x6c1b480812a740833464f15c2d0404b0f6f8b0e23e6bfd7fa5c56189145ec079b4ebaba8a61a55ac6b1198bafcb4f7ca9ed54a98c0e622c784b431c592dbb6ef7690c637e956d9a78a733e1ceca128500ecd52b29c1b03723a0776851742e5faa366afb33d32e6b94fa3558e2fff6361d606cad85a7f5904512004e33a116cffbd7b87d1c3c7c4a53a4af0ec1f6f7ce48b9ef31110af396ed2dd112939816f37cbd114f9ac4f39e9a1f1a52cb21497ced3424f1ab5ce6b9336b2c9e889264dffdca16d4c997226f2863c78ae9f566a7d9aa2102fa1277ec09925896636a4106e1bda1c5ab86877548876f51b1312d07ed9b358077726d88482587091688397bb478ee00e4e84b1b4a5eea3df5c9914247cb439de113101953990b297ddf8e8784855fb1c398444a34446ba5f683e5ada4431dd0769662263c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T403 : Nat := 162409
private def S403 : Nat := 403
private def exps403 : List (Nat × Nat) := [(13, 2), (31, 2)]
private def certs403 : List (Nat × Gap) := [(1,⟨rootFrom (F403*1) (2791039087 <<< 1416) 16, 181, 394, 17, 37⟩), (31,⟨rootFrom (F403*31) (3884961990 <<< 1418) 16, 105, 338, 32, 103⟩), (13,⟨rootFrom (F403*13) (2515808635 <<< 1418) 16, 244, 285, 125, 146⟩), (403,⟨rootFrom (F403*403) (3501857415 <<< 1420) 16, 14, 359, 11, 282⟩)]
private theorem check403 : (certs403.all fun (r,w) => w.check (F403*r) S403) = true := by decide +kernel
private theorem sBound403 : T403 < (S403+1)^2 := by decide +kernel
private theorem matches403 : (certs403.map Prod.fst) = cores (exps403.map Prod.fst) := by decide +kernel
private theorem T_eq_403 : divProd 403 = T403 := by decide +kernel
private theorem fact_403_checked : F403*T403 = factorial 403 := by
  change F403*T403 = factFrom 1 0 (400+3)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_403 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 403) : factorial 403/Q+1 ≠ y^2 := by
  rw [T_eq_403] at hd
  exact exclude exps403 certs403 fact_403_checked (by decide +kernel) (by decide +kernel)
    sBound403 matches403 check403 hQ hd
#print axioms exclude_403
private def F404 : Nat := 0x6b9271d0c8f7e3704fbb881a02466254bf84cf1d7ae5d8232ca777151a0aff56b2ec64cc4f03faaba9527c9c2fb26f8884e4854c535e82c20afc2ff37072fc944bbab48cbe5982558e0e2e438d04c304768c9cb47d85f4da74046e2716301eea90169e26fba3d03ad9dfb20db16d0f1521127ce22a74cbc0569a441ab33c58124b8045e10358e1088c637b271c02e940501ce03832852d16c4de560bf2faf61910b2d773a39aaac4a47b84e6f4866da17b74b770b128a4756e082ae951e6b349102d151d330b3974421e64b4928d08c741aa564d2eb5e833fc653222ade90d9ea6bd9b8a2c481da9d70c4d8503d37f701e9666de89080918751bfa198f8307a7141d498d0b3f4c5353a864788313086cdd43872208a565ab9d3b49432cb3c6cf2225890f30d1a9b7451c3fc5aad83f1238544e2296261055fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T404 : Nat := 65939264
private def S404 : Nat := 8120
private def exps404 : List (Nat × Nat) := [(2, 6), (101, 3)]
private def certs404 : List (Nat × Gap) := [(1,⟨rootFrom (F404*1) (2784130574 <<< 1416) 16, 2226, 3511, 3229, 5093⟩), (101,⟨rootFrom (F404*101) (3497520748 <<< 1419) 16, 4343, 7527, 667, 1156⟩), (2,⟨rootFrom (F404*2) (3937355217 <<< 1416) 16, 3072, 4055, 6119, 8077⟩), (202,⟨rootFrom (F404*202) (2473120638 <<< 1420) 16, 217, 662, 2466, 7523⟩)]
private theorem check404 : (certs404.all fun (r,w) => w.check (F404*r) S404) = true := by decide +kernel
private theorem sBound404 : T404 < (S404+1)^2 := by decide +kernel
private theorem matches404 : (certs404.map Prod.fst) = cores (exps404.map Prod.fst) := by decide +kernel
private theorem T_eq_404 : divProd 404 = T404 := by decide +kernel
private theorem fact_404_checked : F404*T404 = factorial 404 := by
  change F404*T404 = factFrom 1 0 (400+4)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_404 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 404) : factorial 404/Q+1 ≠ y^2 := by
  rw [T_eq_404] at hd
  exact exclude exps404 certs404 fact_404_checked (by decide +kernel) (by decide +kernel)
    sBound404 matches404 check404 hQ hd
#print axioms exclude_404
private def F405 : Nat := 0x437e64e2027d90152f366442d3011de4fac9fe5391d5c6e5c4670fbc1e4465b48b25c220a66223f77be8c055bb00870ce2b0fed28ccde505f4e381505b618590908164d9b735ef7cdd6f3b3b0ffd1168008efc00cf8e67d8b96cd9733430b74ad9cfa7a2ffa27ce22a85fe7fb908d1bfdef9dace5f43e1b36d20c95eaf0b64b933899c79824e8a6e14d7b7f8560bbcd66998852c719628ed504a082646ca8b094f0c7b469f494e1786d71190864916fb860e61eb0a6b6d11361f689eabcbd1b7f214428451622475592273feb38d0607446e8ea1e7e4e6240d3be9520fda33897ac982b17b1c0b9e72779e3ea4b4c780327239a315e80e7ef27c1ee63350ecbfec7a4009fb130c5b00a8a81d8331f6d40cfe5274070b5de8fb089bf0b6cbf399111686fff1961104f48c61fea1d2a29b6cd4a494b826d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T405 : Nat := 10896201253125
private def S405 : Nat := 3300939
private def exps405 : List (Nat × Nat) := [(3, 20), (5, 5)]
private def certs405 : List (Nat × Gap) := [(1,⟨rootFrom (F405*1) (2205319834 <<< 1412) 16, 1859069, 2032293, 2083704, 2277859⟩), (5,⟨rootFrom (F405*5) (2465622531 <<< 1413) 16, 545933, 862943, 1740426, 2751049⟩), (3,⟨rootFrom (F405*3) (3819726000 <<< 1412) 16, 14337, 19990, 2353231, 3281097⟩), (15,⟨rootFrom (F405*15) (4270583495 <<< 1413) 16, 629106, 1763977, 590551, 1655871⟩)]
private theorem check405 : (certs405.all fun (r,w) => w.check (F405*r) S405) = true := by decide +kernel
private theorem sBound405 : T405 < (S405+1)^2 := by decide +kernel
private theorem matches405 : (certs405.map Prod.fst) = cores (exps405.map Prod.fst) := by decide +kernel
private theorem T_eq_405 : divProd 405 = T405 := by decide +kernel
private theorem fact_405_checked : F405*T405 = factorial 405 := by
  change F405*T405 = factFrom 1 0 (400+5)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_405 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 405) : factorial 405/Q+1 ≠ y^2 := by
  rw [T_eq_405] at hd
  exact exclude exps405 certs405 fact_405_checked (by decide +kernel) (by decide +kernel)
    sBound405 matches405 check405 hQ hd
#print axioms exclude_405
private def F406 : Nat := 0xa7ae00f870c8981c92da75de5d1cd3441615eabdf9a7941ed5a340b0dd20d0eac1f6011a37a8a900d811dd2b3919d3e24de5b8d385df4df43c4792e2616bc0dfc9f79e637a01f46a6085ec432abca729c96f9ed2c22da0060a345768c90716a3199dd3c7a3b7c30569073642cff169e0fd2d18c3e3da31779d0a2f0ad7c5db0fe09e5bd0746214f52d1076ad45ec88e6f4a0b342fadf988f9c257722162bb98237dabfc6336a88088fbc2c2bcae94c49b24c6878873ec69dc24aacaef86c6e9cd49b4e8785c0cb955a4db5b70c658f2b4591c6510e378efd23a9316d411c365275a320d055e05bea8abf47c92a42dcb3dfc81e0ef57129ba3d4401c4372371d76fbba08d7c1dc6b0c415356990a903c73b40398c9e19f11a5e3da4fe4685b780b57c05c04315fb04a8936eecf517280203fd2964aae31ec8d4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T406 : Nat := 27170906896
private def S406 : Nat := 164836
private def exps406 : List (Nat × Nat) := [(2, 4), (7, 4), (29, 4)]
private def certs406 : List (Nat × Gap) := [(1,⟨rootFrom (F406*1) (3476002865 <<< 1420) 16, 1200, 1393, 141457, 164208⟩), (29,⟨rootFrom (F406*29) (2339856038 <<< 1423) 16, 623, 67657, 1089, 118264⟩), (7,⟨rootFrom (F406*7) (2299159785 <<< 1422) 16, 48003, 80990, 65531, 110563⟩), (203,⟨rootFrom (F406*203) (3095338590 <<< 1424) 16, 82071, 86179, 99592, 104577⟩), (2,⟨rootFrom (F406*2) (2457905198 <<< 1421) 16, 127673, 163357, 1585, 2028⟩), (58,⟨rootFrom (F406*58) (3309056142 <<< 1423) 16, 97157, 99534, 92947, 95221⟩), (14,⟨rootFrom (F406*14) (3251502950 <<< 1422) 16, 6625, 24362, 43298, 159219⟩), (406,⟨rootFrom (F406*406) (2188734907 <<< 1425) 16, 45527, 64799, 109596, 155989⟩)]
private theorem check406 : (certs406.all fun (r,w) => w.check (F406*r) S406) = true := by decide +kernel
private theorem sBound406 : T406 < (S406+1)^2 := by decide +kernel
private theorem matches406 : (certs406.map Prod.fst) = cores (exps406.map Prod.fst) := by decide +kernel
private theorem T_eq_406 : divProd 406 = T406 := by decide +kernel
private theorem fact_406_checked : F406*T406 = factorial 406 := by
  change F406*T406 = factFrom 1 0 (400+6)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_406 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 406) : factorial 406/Q+1 ≠ y^2 := by
  rw [T_eq_406] at hd
  exact exclude exps406 certs406 fact_406_checked (by decide +kernel) (by decide +kernel)
    sBound406 matches406 check406 hQ hd
#print axioms exclude_406
private def F407 : Nat := 0x29b38d18b9c3f1d4cbfa58565ab59c3e9a58d28ea942861cfc3fda2c79473ae6dfe5c9519ddff3b5b6dcaaca15224094320b97664ffb03ec47d0daf86da94b7e89b4d5d166ab372e05f3bdc7e70ca793dd02addd9019d06f9ff9842440fd76c133ee6d012501c97bed0e988d5c3b3b1d7c88bb8878e6cb514a90cb6323a001362c8017217e46b9c69a473bd9bbf4c9a3f231341eb9cdfcce225a1077f5151c0eee772b9e3b1adadc02db22c8c6efebf6abba45bb1901302aab117b092b97ce8ae185b6b8b7f7b621283b78b6adca1a847713de08e63234bf0a11360c723dbffd1972d9e064b18c429bf42fe6d4cb9379037c167fef31b2a53a5224995a994a379678f9fd77a08eec5c2b48dd68d3726d86a23d4d55f6c0d80ab22704b61323480ad021028fa74fb8d97b483a61203e5120df2b5262bdafc94ced9ab660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T407 : Nat := 165649
private def S407 : Nat := 407
private def exps407 : List (Nat × Nat) := [(11, 2), (37, 2)]
private def certs407 : List (Nat × Gap) := [(1,⟨rootFrom (F407*1) (3466929774 <<< 1433) 16, 227, 324, 110, 157⟩), (37,⟨rootFrom (F407*37) (2636063816 <<< 1436) 16, 132, 283, 139, 298⟩), (11,⟨rootFrom (F407*11) (2874626309 <<< 1435) 16, 271, 295, 192, 209⟩), (407,⟨rootFrom (F407*407) (2185708650 <<< 1438) 16, 105, 106, 316, 319⟩)]
private theorem check407 : (certs407.all fun (r,w) => w.check (F407*r) S407) = true := by decide +kernel
private theorem sBound407 : T407 < (S407+1)^2 := by decide +kernel
private theorem matches407 : (certs407.map Prod.fst) = cores (exps407.map Prod.fst) := by decide +kernel
private theorem T_eq_407 : divProd 407 = T407 := by decide +kernel
private theorem fact_407_checked : F407*T407 = factorial 407 := by
  change F407*T407 = factFrom 1 0 (400+7)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_407 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 407) : factorial 407/Q+1 ≠ y^2 := by
  rw [T_eq_407] at hd
  exact exclude exps407 certs407 fact_407_checked (by decide +kernel) (by decide +kernel)
    sBound407 matches407 check407 hQ hd
#print axioms exclude_407
private def F408 : Nat := 0x4092301ed7a626a4c00845440fb9f8aea35734a716a597c36e8f929ccce130165f3584e547333033a58e26a59ac1d208a1b34b714a0aa572e456953552cb8ec3913eccdad9323a2a09bf79ba7ffb5b2fa13eca8879e8dbee9c9e301f4322e8aa289b6b14755571b07d606f46b64c06f5bcf1e7c0541fdb46dfc718a48f402714eea3c3e47784806d2f37d4be9afeecc4105fb61b7c59dbd48cd0b80c8ee4257950eb302bb85020c9efcfa129342908b111dc000a67788838c65e94d159ebadf363136d0534dc55639669e0e82b285c3e71cace9e4d58d874f451f359c87528d765acade44d74f24c9c0a48440798d48d4cf8bb6ae1f7fd0e86365dc7aa8124ae7e0760ddaf8b5d365442b7af4d2fcd0fe6f022d8b1c130715e4ecab01134e0226e2ddd3863084b2c925f6e973f7b62441a1f94e9167633de31900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T408 : Nat := 767858691933644783616
private def S408 : Nat := 27710263296
private def exps408 : List (Nat × Nat) := [(2, 24), (3, 8), (17, 8)]
private def certs408 : List (Nat × Gap) := [(1,⟨rootFrom (F408*1) (2157042947 <<< 1412) 16, 8381886841, 16186508488, 7581408967, 14640682095⟩), (17,⟨rootFrom (F408*17) (2223428978 <<< 1414) 16, 5363691587, 8841782847, 15399841820, 25385884897⟩), (3,⟨rootFrom (F408*3) (3736107978 <<< 1412) 16, 2281570336, 17008916915, 2591733947, 19321160814⟩), (51,⟨rootFrom (F408*51) (3851091956 <<< 1414) 16, 8353800500, 27156964027, 324466963, 1054793880⟩), (2,⟨rootFrom (F408*2) (3050519390 <<< 1412) 16, 12994057476, 21995120545, 16073949073, 27208471884⟩), (34,⟨rootFrom (F408*34) (3144403415 <<< 1414) 16, 2242019189, 2695144198, 21533683300, 25885764891⟩), (6,⟨rootFrom (F408*6) (2641827287 <<< 1413) 16, 13535174929, 27011959278, 9922491817, 19802178125⟩), (102,⟨rootFrom (F408*102) (2723133237 <<< 1415) 16, 745579892, 24375526773, 427345049, 13971354103⟩)]
private theorem check408 : (certs408.all fun (r,w) => w.check (F408*r) S408) = true := by decide +kernel
private theorem sBound408 : T408 < (S408+1)^2 := by decide +kernel
private theorem matches408 : (certs408.map Prod.fst) = cores (exps408.map Prod.fst) := by decide +kernel
private theorem T_eq_408 : divProd 408 = T408 := by decide +kernel
private theorem fact_408_checked : F408*T408 = factorial 408 := by
  change F408*T408 = factFrom 1 0 (400+8)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_408 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 408) : factorial 408/Q+1 ≠ y^2 := by
  rw [T_eq_408] at hd
  exact exclude exps408 certs408 fact_408_checked (by decide +kernel) (by decide +kernel)
    sBound408 matches408 check408 hQ hd
#print axioms exclude_408
theorem band_399_409 {n Q y : Nat} (lo : 399 ≤ n) (hi : n < 409) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn399 : n=399
  · subst n; exact exclude_399 hQ hd
  by_cases hn400 : n=400
  · subst n; exact exclude_400 hQ hd
  by_cases hn401 : n=401
  · subst n; exact exclude_401 hQ hd
  by_cases hn402 : n=402
  · subst n; exact exclude_402 hQ hd
  by_cases hn403 : n=403
  · subst n; exact exclude_403 hQ hd
  by_cases hn404 : n=404
  · subst n; exact exclude_404 hQ hd
  by_cases hn405 : n=405
  · subst n; exact exclude_405 hQ hd
  by_cases hn406 : n=406
  · subst n; exact exclude_406 hQ hd
  by_cases hn407 : n=407
  · subst n; exact exclude_407 hQ hd
  by_cases hn408 : n=408
  · subst n; exact exclude_408 hQ hd
  omega
end KihelFarey
