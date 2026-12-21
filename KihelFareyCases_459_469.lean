module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F459 : Nat := 0x70f3beb38e916d9cc9637c50f75c31265e76e4326001d4eee38e539aba3ab57482b96cba373ec678ad10f9bb62a497f10e7e0aa05c438126dd373e9e698ffc81e8258f9ac5e1a5c44f8042c90586012a892c8e20e732d0d11468d204f2d3b8f599434e3246165b88f0b922fb3a0d2499e2357e4069c9c15f0d0c69f5f54758cb482fcdab1dfde869079b8ea3e15dc0f00846dfb339d56548aaf5b910668a5e07daeb09c66ffcfef59f0cbb67f4312e42055eb62fcf09748acf9789d25587e97260d67f791220d4c991d98e8485f51fb0acd70bd37b6d4082084b8524eebdf00b801206e390b4d9a5d0099c524af4c0fec5eada8f5aabeb0340ff83f40d97245d16a758ebbb8badd246d3ded1e5e03a87f672229f2ba688645059affa298644365f50ed5fb37f019f41d77f5d27134747c4379018e9b522c20d37a2a97811c12f17693c29cfe374d9a4fe22e6b8b95b7415950194d36639f53f1c24527b29bb767bef701529882861592cf59c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T459 : Nat := 44386483761
private def S459 : Nat := 210681
private def exps459 : List (Nat × Nat) := [(3, 12), (17, 4)]
private def certs459 : List (Nat × Gap) := [(1,⟨rootFrom (F459*1) (2852903544 <<< 1652) 16, 25042, 64083, 69611, 178136⟩), (17,⟨rootFrom (F459*17) (2940705663 <<< 1654) 16, 12967, 206634, 294, 4685⟩), (3,⟨rootFrom (F459*3) (2470686944 <<< 1653) 16, 31712, 55585, 90593, 158792⟩), (51,⟨rootFrom (F459*51) (2546725809 <<< 1655) 16, 23995, 41199, 108004, 185441⟩)]
private theorem check459 : (certs459.all fun (r,w) => w.check (F459*r) S459) = true := by decide +kernel
private theorem sBound459 : T459 < (S459+1)^2 := by decide +kernel
private theorem matches459 : (certs459.map Prod.fst) = cores (exps459.map Prod.fst) := by decide +kernel
private theorem T_eq_459 : divProd 459 = T459 := by decide +kernel
private theorem fact_459_checked : F459*T459 = factorial 459 := by
  change F459*T459 = factFrom 1 0 (400+59)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_459 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 459) : factorial 459/Q+1 ≠ y^2 := by
  rw [T_eq_459] at hd
  exact exclude exps459 certs459 fact_459_checked (by decide +kernel) (by decide +kernel)
    sBound459 matches459 check459 hQ hd
#print axioms exclude_459
private def F460 : Nat := 0x3e50c38655c7a666ea1903354ef6f93cf01cb715f4edb7ba3f541a11cb82bfe2accedf4d4669f495a1ced24e382e1ef5f533fba8e29f6a39a5bccdb19c03712eec291029a299a143b59c081dd8203bfbe4f3e7bfc073cb8ddcea6c61d287f31621670c24defd6b51a9d6f8b15d5bdeca172b855456dae5a3279acd566ab7a0767a55a0bcbbf3bc73050e701ee57c2a17f382a785ab411ec9bc6535752d24bc757ccfd0a188c6cb06eab650c09e27f51dd1952d2efc249dd90f102ad1e6b4f93fc5b82fbaa3ec466315836719654a40e55a70ed0f97d715820cc797183d5444ebc8440b57345e9bd568bf8a9406c17f201e55daeeb75289d1722bfd298e8b3f78dff5ef2eb290a7eff6f9d2334c2b80e3ea4e82897d3e006cfa25f389ca94a7d0114ce54a87fae5d107fb2b2e67eb432001bab8a1a8bb1ea03f35d4d5aabe03ee98862017e28b758ba8cd8c18964e475e28782a4dd0b77dcb0a4a0c4dcc001b97ebf58b1e5dae73028b72bcb38800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T460 : Nat := 9474296896000000
private def S460 : Nat := 97336000
private def exps460 : List (Nat × Nat) := [(2, 12), (5, 6), (23, 6)]
private def certs460 : List (Nat × Gap) := [(1,⟨rootFrom (F460*1) (4238067395 <<< 1647) 16, 12942087, 84658432, 4614316, 30183753⟩), (23,⟨rootFrom (F460*23) (2540632152 <<< 1650) 16, 37538668, 94504633, 1514953, 3813936⟩), (5,⟨rootFrom (F460*5) (2369151697 <<< 1649) 16, 43844244, 91683901, 18049177, 37743129⟩), (115,⟨rootFrom (F460*115) (2840513098 <<< 1651) 16, 272173, 835095, 31703041, 97272878⟩), (2,⟨rootFrom (F460*2) (2996766194 <<< 1648) 16, 12509633, 57718732, 15481087, 71428851⟩), (46,⟨rootFrom (F460*46) (3592996446 <<< 1650) 16, 32066750, 92379661, 10267441, 29579010⟩), (10,⟨rootFrom (F460*10) (3350486462 <<< 1649) 16, 11921496, 16958783, 63789791, 90743412⟩), (230,⟨rootFrom (F460*230) (4017092148 <<< 1651) 16, 27264672, 31246903, 64878535, 74354582⟩)]
private theorem check460 : (certs460.all fun (r,w) => w.check (F460*r) S460) = true := by decide +kernel
private theorem sBound460 : T460 < (S460+1)^2 := by decide +kernel
private theorem matches460 : (certs460.map Prod.fst) = cores (exps460.map Prod.fst) := by decide +kernel
private theorem T_eq_460 : divProd 460 = T460 := by decide +kernel
private theorem fact_460_checked : F460*T460 = factorial 460 := by
  change F460*T460 = factFrom 1 0 (400+60)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_460 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 460) : factorial 460/Q+1 ≠ y^2 := by
  rw [T_eq_460] at hd
  exact exclude exps460 certs460 fact_460_checked (by decide +kernel) (by decide +kernel)
    sBound460 matches460 check460 hQ hd
#print axioms exclude_460
private def F461 : Nat := 0x831817b0a94b907e3c8e03ef83ba558ac057fbe4d43e55500e2baabeb07c9bfe2be9d33176e58a23212c5d5b36680fcd60b0890378cec633ca738203547a37cf02867b99eca1e9ba9653d539c35cf058f5ded10452ce95c8349c1a026d1790ca5c5cd94161dda8dac3dcf8aa69c3af93785e855603084bca0615f5963af317ece075fc8d96253184e4ef4a16bbcc700f090158c8124d38fa0bf11e80398eed7d57e375d5e5f82c38ea91de7b9d975ae13ab658d753ad4869df9e0e6add5abb0ee01b23fdd7d8490a39b4b903f4ddc73d892672e884c9f6b3911de53cd4dab6fcbd5e26bbddaba64d0648b3626244d5ab51e47824eb14330cb1dbde399411e13ed9a33f06aff78d28616fc6473163320fae8ea67dbae5db5a6f6f59b0e3112c4c2cc27a8a3cabba2bdb4cc4fb09501a386ff95686b9cc9c6b3acde8e366b801acdc9f8dd05e219b924bb4e95e92d219962e64dd5c14c23c40bb8c03e452dfa86aa98a812453b7920f2adce889ecd58214b54800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T461 : Nat := 461
private def S461 : Nat := 21
private def exps461 : List (Nat × Nat) := [(461, 1)]
private def certs461 : List (Nat × Gap) := [(1,⟨rootFrom (F461*1) (3073487639 <<< 1674) 16, 3, 5, 11, 18⟩), (461,⟨rootFrom (F461*461) (4124411137 <<< 1678) 16, 0, 1, 1, 21⟩)]
private theorem check461 : (certs461.all fun (r,w) => w.check (F461*r) S461) = true := by decide +kernel
private theorem sBound461 : T461 < (S461+1)^2 := by decide +kernel
private theorem matches461 : (certs461.map Prod.fst) = cores (exps461.map Prod.fst) := by decide +kernel
private theorem T_eq_461 : divProd 461 = T461 := by decide +kernel
private theorem fact_461_checked : F461*T461 = factorial 461 := by
  change F461*T461 = factFrom 1 0 (400+61)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_461 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 461) : factorial 461/Q+1 ≠ y^2 := by
  rw [T_eq_461] at hd
  exact exclude exps461 certs461 fact_461_checked (by decide +kernel) (by decide +kernel)
    sBound461 matches461 check461 hQ hd
#print axioms exclude_461
private def F462 : Nat := 0x3c9538e81ff808792c87d2eca691da42809d9595d624fc7ca3e8ded205cdc08e4149cbaf19e0045bf012b1db904ed87763faa667d5d90f34583e5b252f23e00512991648e0900c969833a74ecbfcdd741ffce05de2d27d5be5be95774959c431c43aa2a4ff6b395db225f515d59cca19d4846868a9337a63efca41d9806db47a8f6e4fcc52ff8dbb2c59e1972cc06afde4cadb06093a710502eaf588ab7d3b3000dc563599dd30d8d37d2c13f0552bd31c79ec17725a1190416825c7ba4ac619e99f9fda7c61d025164a18813c14913ba0c1515721c843b261d14ada88d4c94436b0867152b394dba6aea4327405ccb6ae0a37eb64c6fa41ac51bb6314b0fc623c1f0a9dc36c9022c2ee29d7a1c205016d515501043dd56d923764458c926e846e12467739a9c720796191a61471aca24fbf9034a5f987ef0adac921c9cfb9eb911b017c165559cdb1b01c0f21ecb3d15e0fed21988585d5eca1f1df4913d632430bfe1d240bc2e17f9393730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T462 : Nat := 2075562447064149770496
private def S462 : Nat := 45558341136
private def exps462 : List (Nat × Nat) := [(2, 8), (3, 8), (7, 8), (11, 8)]
private def certs462 : List (Nat × Gap) := [(1,⟨rootFrom (F462*1) (4178735687 <<< 1647) 16, 14454410582, 28014281121, 13198321975, 25579839457⟩), (11,⟨rootFrom (F462*11) (3464824593 <<< 1649) 16, 7067137225, 45180785519, 6676751529, 42685017878⟩), (7,⟨rootFrom (F462*7) (2763973855 <<< 1649) 16, 2661515316, 43597116547, 440826151, 7220980081⟩), (77,⟨rootFrom (F462*77) (2291766052 <<< 1651) 16, 8320293193, 22596047040, 13878014520, 37689569543⟩), (3,⟨rootFrom (F462*3) (3618891260 <<< 1648) 16, 2681068211, 4587820155, 25401960868, 43467610249⟩), (33,⟨rootFrom (F462*33) (3000626117 <<< 1650) 16, 17185277951, 43523314173, 16084418916, 40735286317⟩), (21,⟨rootFrom (F462*21) (2393671574 <<< 1650) 16, 37531379857, 42724766103, 2916150460, 3319671347⟩), (231,⟨rootFrom (F462*231) (3969455241 <<< 1651) 16, 16263175400, 29832686819, 14353513579, 26329659788⟩), (2,⟨rootFrom (F462*2) (2954812341 <<< 1648) 16, 34806045200, 39996797823, 7389700287, 8491753276⟩), (22,⟨rootFrom (F462*22) (2450000965 <<< 1650) 16, 16113549521, 41818395355, 2397848581, 6222972774⟩), (14,⟨rootFrom (F462*14) (3908849312 <<< 1649) 16, 27609555143, 38567648630, 7606821974, 10625931333⟩), (154,⟨rootFrom (F462*154) (3241046633 <<< 1651) 16, 372104839, 454926109, 37184757621, 45461158592⟩), (6,⟨rootFrom (F462*6) (2558942551 <<< 1649) 16, 16122013257, 41854749826, 2592936004, 6731584079⟩), (66,⟨rootFrom (F462*66) (4243526150 <<< 1650) 16, 15533523613, 24699122987, 22552592259, 35859812864⟩), (42,⟨rootFrom (F462*42) (3385162804 <<< 1650) 16, 6941063005, 43276340728, 2148643237, 13396423107⟩), (462,⟨rootFrom (F462*462) (2806828719 <<< 1652) 16, 4384206137, 11632825684, 16265897914, 43159091775⟩)]
private theorem check462 : (certs462.all fun (r,w) => w.check (F462*r) S462) = true := by decide +kernel
private theorem sBound462 : T462 < (S462+1)^2 := by decide +kernel
private theorem matches462 : (certs462.map Prod.fst) = cores (exps462.map Prod.fst) := by decide +kernel
private theorem T_eq_462 : divProd 462 = T462 := by decide +kernel
private theorem fact_462_checked : F462*T462 = factorial 462 := by
  change F462*T462 = factFrom 1 0 (400+62)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_462 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 462) : factorial 462/Q+1 ≠ y^2 := by
  rw [T_eq_462] at hd
  exact exclude exps462 certs462 fact_462_checked (by decide +kernel) (by decide +kernel)
    sBound462 matches462 check462 hQ hd
#print axioms exclude_462
private def F463 : Nat := 0x1aa092e0d394ef8a69fdf2f3e44c270bb99b26f37dada4ad4d8ed5d371222161bf6ca373e827b5bfac670e3accb42134adc37f665ee7d4c1493f17e07be6be89a9a1ef8736d0af94b474695b566ac6b7fbb9a8c99e2f42ab8d129466ede7453a6044626740182921e640281882113d8fa6b707da6547ed7fd9de3214ca7b7c042ea3eb0304a71037bf8d8bf70fd7516347cae067cc3aa42286d0b2bb58a0e444216bdd014910b94074020e95f0f57bf727204559c5789e693429ef2aebf3a3a6509c373e995947eee6125183da1a936de355599f3327b31e3f49d7ddabf66822a419298350d1733c5d56a0828bd87dfbc7175538b4a90771f438b9fa472fa535976de0c7545a1ab17b9177609a1ba74d302b2cb861e81bbeb58a18925610ef14bd67e4ea87bc7be594302ef302c75f81665b5f9787a95ba5e62ece8d7f4f40241bc45eea9a7c98c4b625501623f7916f316e9ff7a9dde743c06ffb92de66ba69e12d7844d04a9558596b6471f2c52a66c385aeb3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T463 : Nat := 463
private def S463 : Nat := 21
private def exps463 : List (Nat × Nat) := [(463, 1)]
private def certs463 : List (Nat × Gap) := [(1,⟨rootFrom (F463*1) (2770339283 <<< 1683) 16, 15, 17, 8, 9⟩), (463,⟨rootFrom (F463*463) (3725662180 <<< 1687) 16, 5, 19, 4, 15⟩)]
private theorem check463 : (certs463.all fun (r,w) => w.check (F463*r) S463) = true := by decide +kernel
private theorem sBound463 : T463 < (S463+1)^2 := by decide +kernel
private theorem matches463 : (certs463.map Prod.fst) = cores (exps463.map Prod.fst) := by decide +kernel
private theorem T_eq_463 : divProd 463 = T463 := by decide +kernel
private theorem fact_463_checked : F463*T463 = factorial 463 := by
  change F463*T463 = factFrom 1 0 (400+63)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_463 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 463) : factorial 463/Q+1 ≠ y^2 := by
  rw [T_eq_463] at hd
  exact exclude exps463 certs463 fact_463_checked (by decide +kernel) (by decide +kernel)
    sBound463 matches463 check463 hQ hd
#print axioms exclude_463
private def F464 : Nat := 0x47656d999f41b26d9e761bcec695bd0c0b819b00c90d97ef7e68188672ef1d2cd673bb8b65235d025fd58b11e2e5b391386bb7367a9c51194dd92ef520008f38c9a0d92ac573157ed9c0af382bbb9c1b94a61bde6843263a65a41df98422ce07b2a5e9353d9181ce22417d3388519ec0a15f2963d38a42ce0e4ddddbfe075113d1b35d5b078979fb3d13629065137c98066e3fed99042bdd15d91b0be31485a033d7dd28bfae628efb93036f246d46131298b729bac96649c3214a37a76e2b4103348aba518298ed7d1be4d9688a2ac4c5383e25d374e4d2ff5d7604f01204b31feac812c76686f1f858e348dcfdfd9dea6e00366232863a637f904638f77e7cfdc5170b558526a01a9af1e901b192910d4bf529bf5037175388b555b1bbc68b50608ffb49eff48a5c9da1a2dd8fe4ad662d34061062023aa8f84354adde92f1417cc1e176f3e545582a855b2fc420034aaebc604c750df6bf23a22f53850d69d7a6882fa6b2fe1a9d8d892eef4d4f9b21f2d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T464 : Nat := 21507498573824
private def S464 : Nat := 4637617
private def exps464 : List (Nat × Nat) := [(2, 20), (29, 5)]
private def certs464 : List (Nat × Gap) := [(1,⟨rootFrom (F464*1) (2268179591 <<< 1670) 16, 2077614, 4405993, 2102809, 4459424⟩), (29,⟨rootFrom (F464*29) (3053630228 <<< 1672) 16, 3728617, 4408701, 1258664, 1488239⟩), (2,⟨rootFrom (F464*2) (3207690340 <<< 1670) 16, 1887484, 2425043, 2184659, 2806854⟩), (58,⟨rootFrom (F464*58) (2159242641 <<< 1673) 16, 980960, 3699871, 415551, 1567327⟩)]
private theorem check464 : (certs464.all fun (r,w) => w.check (F464*r) S464) = true := by decide +kernel
private theorem sBound464 : T464 < (S464+1)^2 := by decide +kernel
private theorem matches464 : (certs464.map Prod.fst) = cores (exps464.map Prod.fst) := by decide +kernel
private theorem T_eq_464 : divProd 464 = T464 := by decide +kernel
private theorem fact_464_checked : F464*T464 = factorial 464 := by
  change F464*T464 = factFrom 1 0 (400+64)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_464 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 464) : factorial 464/Q+1 ≠ y^2 := by
  rw [T_eq_464] at hd
  exact exclude exps464 certs464 fact_464_checked (by decide +kernel) (by decide +kernel)
    sBound464 matches464 check464 hQ hd
#print axioms exclude_464
private def F465 : Nat := 0xe909a861a67e89c36cc40d007e5cfe1d958ec54914043f01a7ac766e150018f5aa37d9027bd8302027671175862451df63161d6521575bbe1249bd7bfbc4a8fa75e942779065b9c961c8d6f4ec6cca3e63442d96b4c827210c766a487d0d9a3c3888c404b81f2416c6f841dade4294bbee57247035bbe715ee756b36d3d93d4c982b651c91876acd75acef6d4e0c1407311becf8b74f062d5e3e24100419d590d8b2b22111166b668c2a474b7a12bba8f917e9cbf09bbd99cb2b211bb2584919449441d45b7a217877c648a748402aa8ec4ce11b29a6f423353f2a29d76bcdda91da6fa48e78ae7aaccf43ab08fcf0897a5cfb62f5fb6f1b32ea16ddaae3a460e19059169276bbc41fc66fa5e96131ff5cdd2de80c68a93cae7b14ce19944281d0afda2e75b19bb5826f69a2ab5372a2a4c9e4518e65a1b415a7f510be93c6cfd461f32e0ca36e3429622b30888ece946593a1d1a5fd7ef94b7fb37f0520b4e09e1c8c28c6cb068b8429447464a45ebc81790000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T465 : Nat := 46753250625
private def S465 : Nat := 216225
private def exps465 : List (Nat × Nat) := [(3, 4), (5, 4), (31, 4)]
private def certs465 : List (Nat × Gap) := [(1,⟨rootFrom (F465*1) (4097821107 <<< 1678) 16, 145860, 205559, 141059, 198793⟩), (31,⟨rootFrom (F465*31) (2851962791 <<< 1681) 16, 44475, 101692, 68353, 156289⟩), (5,⟨rootFrom (F465*5) (2290751639 <<< 1680) 16, 71874, 186833, 53267, 138465⟩), (155,⟨rootFrom (F465*155) (3188591335 <<< 1682) 16, 82707, 87992, 147605, 157037⟩), (3,⟨rootFrom (F465*3) (3548817179 <<< 1679) 16, 62611, 93462, 84239, 125747⟩), (93,⟨rootFrom (F465*93) (2469872228 <<< 1682) 16, 115561, 159892, 91941, 127211⟩), (15,⟨rootFrom (F465*15) (3967698226 <<< 1680) 16, 92681, 93189, 132636, 133363⟩), (465,⟨rootFrom (F465*465) (2761401098 <<< 1683) 16, 84667, 190942, 20771, 46843⟩)]
private theorem check465 : (certs465.all fun (r,w) => w.check (F465*r) S465) = true := by decide +kernel
private theorem sBound465 : T465 < (S465+1)^2 := by decide +kernel
private theorem matches465 : (certs465.map Prod.fst) = cores (exps465.map Prod.fst) := by decide +kernel
private theorem T_eq_465 : divProd 465 = T465 := by decide +kernel
private theorem fact_465_checked : F465*T465 = factorial 465 := by
  change F465*T465 = factFrom 1 0 (400+65)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_465 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 465) : factorial 465/Q+1 ≠ y^2 := by
  rw [T_eq_465] at hd
  exact exclude exps465 certs465 fact_465_checked (by decide +kernel) (by decide +kernel)
    sBound465 matches465 check465 hQ hd
#print axioms exclude_465
private def F466 : Nat := 0x57194bfa1c5ac88d22194a7ad02d6554966e15f315cb14395e27cbceed54371f0661736414e1b62ac86975cd4b6089db770d89a77f7c47f588b2146180cf609815b506173b913e2431b76ada76ae349789445db58f419074b483b626274122b778c79fb1b2ccc18220468f9c18e1b55abbc3349d94d98bf58ab3b37823c741da8dd599adc3f2025faa8040f964fc22a83654bb6f2747d925a807aac8737b05c9c84051bebe83e1074b40a5788e37723e2629f5065f8c1e1d35ff97d0e4d8a417f8fda5ae06c6d88c010e40d16a7f1ced5da5e38584db9e36fb5db1af62bc5895822f670a7edab6ed2df4b72c1de12d2544f8bbc153e9fc898723f86e8d22334bfaefafcc354ed1f3b260160fc8a5bc9657b32f788386234b6bb1898e0772865c029579ebe6f7fac143c53d81a7c449844b15a5f64ba5e19509e8dd6bb523c4974566515a4b3cde25e1bd421470008087838766e241344e1f891fda8feb120c7e8eae3a426069ae102ca221c1f8beac81752386cf9a88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T466 : Nat := 217156
private def S466 : Nat := 466
private def exps466 : List (Nat × Nat) := [(2, 2), (233, 2)]
private def certs466 : List (Nat × Gap) := [(1,⟨rootFrom (F466*1) (2505220768 <<< 1692) 16, 17, 260, 24, 367⟩), (233,⟨rootFrom (F466*233) (2390033461 <<< 1696) 16, 69, 134, 224, 435⟩), (2,⟨rootFrom (F466*2) (3542917186 <<< 1692) 16, 77, 310, 39, 157⟩), (466,⟨rootFrom (F466*466) (3380017734 <<< 1696) 16, 155, 441, 71, 202⟩)]
private theorem check466 : (certs466.all fun (r,w) => w.check (F466*r) S466) = true := by decide +kernel
private theorem sBound466 : T466 < (S466+1)^2 := by decide +kernel
private theorem matches466 : (certs466.map Prod.fst) = cores (exps466.map Prod.fst) := by decide +kernel
private theorem T_eq_466 : divProd 466 = T466 := by decide +kernel
private theorem fact_466_checked : F466*T466 = factorial 466 := by
  change F466*T466 = factFrom 1 0 (400+66)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_466 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 466) : factorial 466/Q+1 ≠ y^2 := by
  rw [T_eq_466] at hd
  exact exclude exps466 certs466 fact_466_checked (by decide +kernel) (by decide +kernel)
    sBound466 matches466 check466 hQ hd
#print axioms exclude_466
private def F467 : Nat := 0x1209aee64ac5c4070c670d56e9a35abb71cc49df30cc27cef6720d5af951e00f56960801e2bc137621b3a923b5437ce4b98a8779366c98b60720632d06495270d704d6842937cf06c664cc6ac0b28947beef2ec924ec33becf4f43e5ac42a304cf8d156030b79bf62717a4e7337e244b0ba107e23f6ec296688ac1a39a26d8b1173e139cc6b39b4258632214b60c205c668a71b61fba46e626a9a07c15bc62fd9f0ee3fdd8dbf746fef36214b4b1d712836ed1eca323184f8c2a0fec8498a691aff26583078ac7a2148af7e7ee8655995f54261bab78ec66c2741217829a61f76c6f399ea22fe300a3f3ad3c2cab1d55b725e400245515eaea42f0c7c30dec7014f689dff22d340670399aa9a24d64cb81a70d8d7cfaf448b34c4b2cf0265577c78ffd391cfbec87ecbd35c21d22ac3a9bfdba77ff001934d9c69ff4f98a298b54e115ca8b5359c087dd2e129406f69e307af74c4cc1694ad3699f072c8e63a2e8a3f074358ffaca7d024eae37f7dae12a668cbff7f078c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T467 : Nat := 467
private def S467 : Nat := 21
private def exps467 : List (Nat × Nat) := [(467, 1)]
private def certs467 : List (Nat × Gap) := [(1,⟨rootFrom (F467*1) (2280142340 <<< 1701) 16, 8, 17, 9, 19⟩), (467,⟨rootFrom (F467*467) (3079643296 <<< 1705) 16, 11, 13, 17, 20⟩)]
private theorem check467 : (certs467.all fun (r,w) => w.check (F467*r) S467) = true := by decide +kernel
private theorem sBound467 : T467 < (S467+1)^2 := by decide +kernel
private theorem matches467 : (certs467.map Prod.fst) = cores (exps467.map Prod.fst) := by decide +kernel
private theorem T_eq_467 : divProd 467 = T467 := by decide +kernel
private theorem fact_467_checked : F467*T467 = factorial 467 := by
  change F467*T467 = factFrom 1 0 (400+67)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_467 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 467) : factorial 467/Q+1 ≠ y^2 := by
  rw [T_eq_467] at hd
  exact exclude exps467 certs467 fact_467_checked (by decide +kernel) (by decide +kernel)
    sBound467 matches467 check467 hQ hd
#print axioms exclude_467
private def F468 : Nat := 0x4385f9ee6948adc7f13e7e00dbb0019a32ac84c95869ed4dd239bf70155bd81d97224e05b9185ba8adf68627994668beb0523e7a90d48307c7492b7586bf7c4db43e05c72bafbccdcca0acab3aaeda81c30a8fa9d392722f6231225e73dc64d8d58bbc11ca378b7e002a0e83a809315adf8acfe0009f0f7844a364b28add155b5eb7aac1d15b421c60b520929bd920a0b89aa32217483f8253a99845fbda668e93b466da4f41951bc821ea8a87a27c9afad23c0f3a75f201e5bc0d6a8c660ae3ad45eb02ad7ac89ee79526b9715cbe4ff12b03cf66a210a8d2a2fc5f61a9485bb5f5ad4416f42ff810aaccdd808aaa60df95058e6d1e3f44001c50f182d73bf3303b6f79d71adf9b426f18b7352a80afc4423fc4fb738f02eacd3ae6fb4c8f42f1f1db2009d7898e93ec72d7e92a77ce44cb756a8138a57f94b6a2971cb14d430eaa341b1bf04cb5939d8e034d845750a28ff6e2d542ee81b245fd4dfb6cc059126acf7b2cd5531edc97414edac75ee871a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T468 : Nat := 1076992496812124640903168
private def S468 : Nat := 1037782490126
private def exps468 : List (Nat × Nat) := [(2, 18), (3, 18), (13, 9)]
private def certs468 : List (Nat × Gap) := [(1,⟨rootFrom (F468*1) (2205803658 <<< 1670) 16, 244367499842, 442391004351, 535845294883, 970068189646⟩), (13,⟨rootFrom (F468*13) (3976569096 <<< 1671) 16, 661232900737, 798814523452, 590696735218, 713602016055⟩), (3,⟨rootFrom (F468*3) (3820564007 <<< 1670) 16, 135372523837, 282080068551, 456856688754, 951966931169⟩), (39,⟨rootFrom (F468*39) (3443809857 <<< 1672) 16, 187139326555, 194818787342, 935927008323, 974333765963⟩), (2,⟨rootFrom (F468*2) (3119477449 <<< 1670) 16, 148568737491, 816818929573, 49204782106, 270523921307⟩), (26,⟨rootFrom (F468*26) (2811858974 <<< 1672) 16, 73970406609, 206252721304, 343581571018, 958013309119⟩), (6,⟨rootFrom (F468*6) (2701546717 <<< 1671) 16, 104822323305, 365864105681, 271341472901, 947070263156⟩), (78,⟨rootFrom (F468*78) (2435141303 <<< 1673) 16, 339444798688, 650901519783, 310722628759, 595825395092⟩)]
private theorem check468 : (certs468.all fun (r,w) => w.check (F468*r) S468) = true := by decide +kernel
private theorem sBound468 : T468 < (S468+1)^2 := by decide +kernel
private theorem matches468 : (certs468.map Prod.fst) = cores (exps468.map Prod.fst) := by decide +kernel
private theorem T_eq_468 : divProd 468 = T468 := by decide +kernel
private theorem fact_468_checked : F468*T468 = factorial 468 := by
  change F468*T468 = factFrom 1 0 (400+68)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_468 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 468) : factorial 468/Q+1 ≠ y^2 := by
  rw [T_eq_468] at hd
  exact exclude exps468 certs468 fact_468_checked (by decide +kernel) (by decide +kernel)
    sBound468 matches468 check468 hQ hd
#print axioms exclude_468
theorem band_459_469 {n Q y : Nat} (lo : 459 ≤ n) (hi : n < 469) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn459 : n=459
  · subst n; exact exclude_459 hQ hd
  by_cases hn460 : n=460
  · subst n; exact exclude_460 hQ hd
  by_cases hn461 : n=461
  · subst n; exact exclude_461 hQ hd
  by_cases hn462 : n=462
  · subst n; exact exclude_462 hQ hd
  by_cases hn463 : n=463
  · subst n; exact exclude_463 hQ hd
  by_cases hn464 : n=464
  · subst n; exact exclude_464 hQ hd
  by_cases hn465 : n=465
  · subst n; exact exclude_465 hQ hd
  by_cases hn466 : n=466
  · subst n; exact exclude_466 hQ hd
  by_cases hn467 : n=467
  · subst n; exact exclude_467 hQ hd
  by_cases hn468 : n=468
  · subst n; exact exclude_468 hQ hd
  omega
end KihelFarey
