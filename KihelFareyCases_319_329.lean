module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F319 : Nat := 0x3b17c5461e23225a68021c3e7c67173598de55f5e69fd4dbe696e4649bf4f1e44daf924b19bc20e2fc8662a6bd4a5495195dca71123e09d49b01f0ef7b90a564ebe34bb6f402c465f706bbf20bc67a34be1707b753a78897bb562be7cb73691953c7d10652f98f939f976c6f599d329c51ec859aa9716ba37e312d8049c66edafe09b18324c3c759f1c7c7858e2198a6445eb58dd6e106c19b8c84d7db84c8b5ae139bba79fdd325a70b3bc1b58bc84752e832fbe6e444ee12b3ffaf87d6ac7be39f1e030370e263ee3c62f2fd83ac17365e9e3095b4c43f7593acd4ad8f56d3bab31662b9915a357001000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T319 : Nat := 101761
private def S319 : Nat := 319
private def exps319 : List (Nat × Nat) := [(11, 2), (29, 2)]
private def certs319 : List (Nat × Gap) := [(1,⟨rootFrom (F319*1) (4127027443 <<< 1059) 16, 135, 283, 52, 109⟩), (29,⟨rootFrom (F319*29) (2778090368 <<< 1062) 16, 5, 31, 51, 316⟩), (11,⟨rootFrom (F319*11) (3421950382 <<< 1061) 16, 44, 183, 63, 262⟩), (319,⟨rootFrom (F319*319) (2303470846 <<< 1064) 16, 6, 307, 1, 51⟩)]
private theorem check319 : (certs319.all fun (r,w) => w.check (F319*r) S319) = true := by decide +kernel
private theorem sBound319 : T319 < (S319+1)^2 := by decide +kernel
private theorem matches319 : (certs319.map Prod.fst) = cores (exps319.map Prod.fst) := by decide +kernel
private theorem T_eq_319 : divProd 319 = T319 := by decide +kernel
private theorem fact_319_checked : F319*T319 = factorial 319 := by
  change F319*T319 = factFrom 1 0 (300+19)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_319 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 319) : factorial 319/Q+1 ≠ y^2 := by
  rw [T_eq_319] at hd
  exact exclude exps319 certs319 fact_319_checked (by decide +kernel) (by decide +kernel)
    sBound319 matches319 check319 hQ hd
#print axioms exclude_319
private def F320 : Nat := 0x180dab12dcf9042c1bd045b1d169a49830e8bcf6ea248e7223765c3c2031231fc915d9fae73e98060cbe8d8353dae1b4b0be1d724eae338bb71009dc648b8c08f06dee31ce9435aa34630117b9acaa55eac386f93ff9b2d499ce8fd2475a0fdd326e17525d844150edbbad5964ab1909a98af09534668128b093494f616ac816cc74780a4f0785ebb3542358989fb426687282d966edbb0e03a54f6e6da9243412279589d8d0d2dacd5cdf7faf09639ae2b987cb00ffae30c62c5a098c85545ed75cef548122239c121a5d209a8eb083c8a0129c7b7122d4620efa3b94abd5910a657f2d9925b603652b9000000000000000000000000000000000000000000000000000000000000000000000
private def T320 : Nat := 343597383680000000
private def S320 : Nat := 586171803
private def exps320 : List (Nat × Nat) := [(2, 42), (5, 7)]
private def certs320 : List (Nat × Gap) := [(1,⟨rootFrom (F320*1) (2633043509 <<< 1043) 16, 380133704, 439458601, 155988753, 180332863⟩), (5,⟨rootFrom (F320*5) (2943832137 <<< 1044) 16, 67948033, 122480670, 322404720, 581155103⟩), (2,⟨rootFrom (F320*2) (3723685840 <<< 1043) 16, 161014776, 162838919, 574117703, 580621906⟩), (10,⟨rootFrom (F320*10) (4163207333 <<< 1044) 16, 50735809, 226678082, 90622171, 404882869⟩)]
private theorem check320 : (certs320.all fun (r,w) => w.check (F320*r) S320) = true := by decide +kernel
private theorem sBound320 : T320 < (S320+1)^2 := by decide +kernel
private theorem matches320 : (certs320.map Prod.fst) = cores (exps320.map Prod.fst) := by decide +kernel
private theorem T_eq_320 : divProd 320 = T320 := by decide +kernel
private theorem fact_320_checked : F320*T320 = factorial 320 := by
  change F320*T320 = factFrom 1 0 (300+20)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_320 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 320) : factorial 320/Q+1 ≠ y^2 := by
  rw [T_eq_320] at hd
  exact exclude exps320 certs320 fact_320_checked (by decide +kernel) (by decide +kernel)
    sBound320 matches320 check320 hQ hd
#print axioms exclude_320
private def F321 : Nat := 0x5b7876bc5b2f1fe1020b3f77297a9347c9d7c05761a75a8e08f99dbaed691d755f6b48b69ca9c892852cb622944e35db2824ea78c870d9073c53db87c5155020bf7793e3f607a043ae1ed3321c574186273e1baf3d84592aff93f8888f7653ae17d03d0cb24e2e774ed5608f78e769c4b4d9fe9481b2ea2543de8eb28470bfe78bdf257343afc96009d7602f1ba09e8f512800133027529c8eef8c2e57ec329bff4e7b324cb5881f178c5b3eb7605a57dad3ce3a27795d3af302f4407325a4f1e2830be27d10577ddb526fed8b279e54a67def72b2e275a8c64b39752435c70ea7198656b5c1507c89975140000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T321 : Nat := 103041
private def S321 : Nat := 321
private def exps321 : List (Nat × Nat) := [(3, 2), (107, 2)]
private def certs321 : List (Nat × Gap) := [(1,⟨rootFrom (F321*1) (2567323238 <<< 1068) 16, 5, 8, 197, 315⟩), (107,⟨rootFrom (F321*107) (3319574759 <<< 1071) 16, 28, 299, 3, 32⟩), (3,⟨rootFrom (F321*3) (2223367144 <<< 1069) 16, 65, 303, 62, 289⟩), (321,⟨rootFrom (F321*321) (2874836071 <<< 1072) 16, 9, 16, 175, 311⟩)]
private theorem check321 : (certs321.all fun (r,w) => w.check (F321*r) S321) = true := by decide +kernel
private theorem sBound321 : T321 < (S321+1)^2 := by decide +kernel
private theorem matches321 : (certs321.map Prod.fst) = cores (exps321.map Prod.fst) := by decide +kernel
private theorem T_eq_321 : divProd 321 = T321 := by decide +kernel
private theorem fact_321_checked : F321*T321 = factorial 321 := by
  change F321*T321 = factFrom 1 0 (300+21)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_321 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 321) : factorial 321/Q+1 ≠ y^2 := by
  rw [T_eq_321] at hd
  exact exclude exps321 certs321 fact_321_checked (by decide +kernel) (by decide +kernel)
    sBound321 matches321 check321 hQ hd
#print axioms exclude_321
private def F322 : Nat := 0x48455cf48057d81ea6c057dfce680e52395a100cc1ceffdbeb898e10a827dda45df1c1e0b4d44eddf611724ff3f714bbe3027682f1fc93a8e49b4023ca5f84300826d67454077c0b93ae659129903757198387c43a2170dc0693932f67131361d8d0b04d5229078bece430b063a8c8e0b948f90db06cd44ffe01889ce5287ff8bb557258543e4b8594271b2672f981d5ae7f6e6e4c73e34893c08eb34f9268e0863b2ed93969a2c4ec790013f0de1ffa4e244ba39ce9877dfd34fe90f9b3b8b5b00c0708289e55da8e054fbf758b01d58988793549d64ac3bfbb7f2ab3c0d6fc036a96a10cdc0f951e0328000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T322 : Nat := 10750371856
private def S322 : Nat := 103684
private def exps322 : List (Nat × Nat) := [(2, 4), (7, 4), (23, 4)]
private def certs322 : List (Nat × Gap) := [(1,⟨rootFrom (F322*1) (2282032154 <<< 1064) 16, 48163, 62388, 33428, 43301⟩), (23,⟨rootFrom (F322*23) (2736060435 <<< 1066) 16, 21085, 83106, 24041, 94757⟩), (7,⟨rootFrom (F322*7) (3018844781 <<< 1065) 16, 8573, 84683, 2350, 23213⟩), (161,⟨rootFrom (F322*161) (3619467742 <<< 1067) 16, 47795, 86384, 20824, 37637⟩), (2,⟨rootFrom (F322*2) (3227280822 <<< 1064) 16, 379, 102721, 158, 42823⟩), (46,⟨rootFrom (F322*46) (3869373775 <<< 1066) 16, 82103, 87195, 76508, 81253⟩), (14,⟨rootFrom (F322*14) (4269291232 <<< 1065) 16, 71653, 101118, 3120, 4403⟩), (322,⟨rootFrom (F322*322) (2559350185 <<< 1068) 16, 745, 10124, 7394, 100479⟩)]
private theorem check322 : (certs322.all fun (r,w) => w.check (F322*r) S322) = true := by decide +kernel
private theorem sBound322 : T322 < (S322+1)^2 := by decide +kernel
private theorem matches322 : (certs322.map Prod.fst) = cores (exps322.map Prod.fst) := by decide +kernel
private theorem T_eq_322 : divProd 322 = T322 := by decide +kernel
private theorem fact_322_checked : F322*T322 = factorial 322 := by
  change F322*T322 = factFrom 1 0 (300+22)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_322 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 322) : factorial 322/Q+1 ≠ y^2 := by
  rw [T_eq_322] at hd
  exact exclude exps322 certs322 fact_322_checked (by decide +kernel) (by decide +kernel)
    sBound322 matches322 check322 hQ hd
#print axioms exclude_322
private def F323 : Nat := 0x8f5f45e9aaad493cb7b48c5241ba86328a58e20bd598fa6460a20b5be77533a824b04579a5e96a68cbb130caa47edace1f091224bf88520882e91a78797a123ded067598d82d452e6a312119288dfa32632ed2ae54866a7024636c4298f2c6baa50cac94964e1d79cd9c30c3c30d09e9520bec8637f46b2057bd799533066a6e550196aae043e7dd4b001f57224e9a1c90a042953574610d9ca26b5624ee71904def79e2f1d761db209b3f3f7bbe067e2c41e36e1efbc6a5e243c0c8789eea9a7a5b660550336de2988c9215b3020f94dd2a37fd58820ebe55eee5424ad4b90e782926828995ea7221e41dad5b80000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T323 : Nat := 104329
private def S323 : Nat := 323
private def exps323 : List (Nat × Nat) := [(17, 2), (19, 2)]
private def certs323 : List (Nat × Gap) := [(1,⟨rootFrom (F323*1) (3214195536 <<< 1076) 16, 181, 308, 124, 211⟩), (19,⟨rootFrom (F323*19) (3502588381 <<< 1078) 16, 18, 31, 187, 322⟩), (17,⟨rootFrom (F323*17) (3313116924 <<< 1078) 16, 146, 229, 95, 149⟩), (323,⟨rootFrom (F323*323) (3610385465 <<< 1080) 16, 25, 159, 39, 248⟩)]
private theorem check323 : (certs323.all fun (r,w) => w.check (F323*r) S323) = true := by decide +kernel
private theorem sBound323 : T323 < (S323+1)^2 := by decide +kernel
private theorem matches323 : (certs323.map Prod.fst) = cores (exps323.map Prod.fst) := by decide +kernel
private theorem T_eq_323 : divProd 323 = T323 := by decide +kernel
private theorem fact_323_checked : F323*T323 = factorial 323 := by
  change F323*T323 = factFrom 1 0 (300+23)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_323 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 323) : factorial 323/Q+1 ≠ y^2 := by
  rw [T_eq_323] at hd
  exact exclude exps323 certs323 fact_323_checked (by decide +kernel) (by decide +kernel)
    sBound323 matches323 check323 hQ hd
#print axioms exclude_323
private def F324 : Nat := 0x315d17546513c5e9509f4903f7c7373db5de06ffffe23e375c042a14b98c7de04262d41391a1656ce198d7c5c6e158d5df886addb91fe3edca660826fc00eb49104a80fcf672c1b683bf6b1f71a346f57e7c01b45dca4e6ec37ca38cb5aa73d029e9e5b425973622225417829cdcef0ab08ecb7c761e1d9cf58a906b24be1a880cfef01d3a5c0cd44bcaacc00c4f6ba1e0b34e66eb369a011cf6b4d84b24306960ceaf3932621256d2aa37b5c27558f827a397792cbf4538856b05736e60dc8515f2e0cc60987efe26b5026abcadcdfebfb953aec5865f04aff2f691eab664848c3c5edfd022baa0a9c5c0000000000000000000000000000000000000000000000000000000000000000000000000000
private def T324 : Nat := 6746640616477458432
private def S324 : Nat := 2597429617
private def exps324 : List (Nat × Nat) := [(2, 15), (3, 30)]
private def certs324 : List (Nat × Gap) := [(1,⟨rootFrom (F324*1) (3772015341 <<< 1057) 16, 690817481, 2169891623, 687122732, 2158286235⟩), (3,⟨rootFrom (F324*3) (3266661109 <<< 1058) 16, 109921113, 550156927, 482934832, 2417096551⟩), (2,⟨rootFrom (F324*2) (2667217626 <<< 1058) 16, 533424543, 1313322353, 646147727, 1590853410⟩), (6,⟨rootFrom (F324*6) (2309878222 <<< 1059) 16, 1041943067, 1743256635, 1142076748, 1910788537⟩)]
private theorem check324 : (certs324.all fun (r,w) => w.check (F324*r) S324) = true := by decide +kernel
private theorem sBound324 : T324 < (S324+1)^2 := by decide +kernel
private theorem matches324 : (certs324.map Prod.fst) = cores (exps324.map Prod.fst) := by decide +kernel
private theorem T_eq_324 : divProd 324 = T324 := by decide +kernel
private theorem fact_324_checked : F324*T324 = factorial 324 := by
  change F324*T324 = factFrom 1 0 (300+24)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_324 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 324) : factorial 324/Q+1 ≠ y^2 := by
  rw [T_eq_324] at hd
  exact exclude exps324 certs324 fact_324_checked (by decide +kernel) (by decide +kernel)
    sBound324 matches324 check324 hQ hd
#print axioms exclude_324
private def F325 : Nat := 0xb33a9d77581c1a42e2b71877a55acf6c132798cb9cf45d574cf39f3567f4fcda64f5494213d6ad427b942c4ba03d5a52a7faddb5913bc2960cada6e9e815efc5c4959ef32952861d5756756aa281f747c1345e78833970aece831593363c53525bf398ddd46ce394ec98be9c15a853bd05107aa554368389580644475764ac0fa7ad400180cb7903fea4479de9d060b01555f87980abca74d8270e7a03b08aedb78877fd90a2693d726b92ff7a482bc8b0465ba5f15ecfff3480da58007a0cfd114b26734543cbf5a21fcd91072b6cb2ab8fa7f721a40845cd456ca52097ade81e3ad9d09cfae55e8b1a12ede1ee00000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T325 : Nat := 34328125
private def S325 : Nat := 5859
private def exps325 : List (Nat × Nat) := [(5, 6), (13, 3)]
private def certs325 : List (Nat × Gap) := [(1,⟨rootFrom (F325*1) (3593717855 <<< 1080) 16, 3013, 4691, 896, 1395⟩), (13,⟨rootFrom (F325*13) (3239333499 <<< 1082) 16, 1685, 3578, 2487, 5281⟩), (5,⟨rootFrom (F325*5) (4017898708 <<< 1081) 16, 3397, 5727, 156, 263⟩), (65,⟨rootFrom (F325*65) (3621684953 <<< 1083) 16, 2417, 5204, 503, 1083⟩)]
private theorem check325 : (certs325.all fun (r,w) => w.check (F325*r) S325) = true := by decide +kernel
private theorem sBound325 : T325 < (S325+1)^2 := by decide +kernel
private theorem matches325 : (certs325.map Prod.fst) = cores (exps325.map Prod.fst) := by decide +kernel
private theorem T_eq_325 : divProd 325 = T325 := by decide +kernel
private theorem fact_325_checked : F325*T325 = factorial 325 := by
  change F325*T325 = factFrom 1 0 (300+25)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_325 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 325) : factorial 325/Q+1 ≠ y^2 := by
  rw [T_eq_325] at hd
  exact exclude exps325 certs325 fact_325_checked (by decide +kernel) (by decide +kernel)
    sBound325 matches325 check325 hQ hd
#print axioms exclude_325
private def F326 : Nat := 0x11ffa9cb824904b97251b09b1469d2060db80d5449aa03b77e76becdda91065ad8f1c93b5b4bcb10829d0e182b601cf5feee406f12c7aacf09535f72ba04dfbeaf4eb9209ae4d9309d6608358afbb70adf939c2e37ee11b3f3426f988e8c1ef441142f78b2fd438ae9652651037f63070ced7c77b963a86cc81544eed4c57f223ac18d0fbf640256b9a215b3bfbecbf8bed67780f6f641663620c39b980eb5bb1df49eb55ac10f77c02933a386cb39b381798a981336bf33b29c3c5503ead4f34413ab25f495d385675608f117f79c02bd8154a4ebdbbbc659274b9e71ee67060d1a7287ae2885327a8c41b5394060e6900000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T326 : Nat := 106276
private def S326 : Nat := 326
private def exps326 : List (Nat × Nat) := [(2, 2), (163, 2)]
private def certs326 : List (Nat × Gap) := [(1,⟨rootFrom (F326*1) (2277667148 <<< 1089) 16, 3, 19, 49, 310⟩), (163,⟨rootFrom (F326*163) (3634913438 <<< 1092) 16, 85, 93, 287, 314⟩), (2,⟨rootFrom (F326*2) (3221107772 <<< 1089) 16, 11, 223, 15, 304⟩), (326,⟨rootFrom (F326*326) (2570271941 <<< 1093) 16, 71, 266, 67, 251⟩)]
private theorem check326 : (certs326.all fun (r,w) => w.check (F326*r) S326) = true := by decide +kernel
private theorem sBound326 : T326 < (S326+1)^2 := by decide +kernel
private theorem matches326 : (certs326.map Prod.fst) = cores (exps326.map Prod.fst) := by decide +kernel
private theorem T_eq_326 : divProd 326 = T326 := by decide +kernel
private theorem fact_326_checked : F326*T326 = factorial 326 := by
  change F326*T326 = factFrom 1 0 (300+26)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_326 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 326) : factorial 326/Q+1 ≠ y^2 := by
  rw [T_eq_326] at hd
  exact exclude exps326 certs326 fact_326_checked (by decide +kernel) (by decide +kernel)
    sBound326 matches326 check326 hQ hd
#print axioms exclude_326
private def F327 : Nat := 0x16d9a0a69563f754c729e2dcf42dbb615951a65a6e98a2c92f9c0323a6f5b17979b53567bf4aed16f44d7adc1d86951c11e5717bca081455d6b0831896114534201a0be22a06dcfacb8afd61d276aeae15e52bcb758fe3f46afb3ae94c5bbfb6a76a5f5983a0481bf04199b5682bd6db7ba761fe1c790d587cfc9168cbf1f8d9ed4290bf4ea9218cda84fa7ff458abd4e1bd11eac2882ac854a4f8b95669de1444cb5ce98a463f968c68c28c694dd1e708b760e49cfe014bb321f7feabb054bc208aed60c2ce1cf058ae9536174bc1f0a415609bfe13155f781b966627e81e2b4a7213df29cf99ee6efafdd74e84a16161c00000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T327 : Nat := 106929
private def S327 : Nat := 327
private def exps327 : List (Nat × Nat) := [(3, 2), (109, 2)]
private def certs327 : List (Nat × Gap) := [(1,⟨rootFrom (F327*1) (2566338853 <<< 1093) 16, 10, 11, 291, 320⟩), (109,⟨rootFrom (F327*109) (3349170528 <<< 1096) 16, 36, 149, 65, 269⟩), (3,⟨rootFrom (F327*3) (2222514641 <<< 1094) 16, 5, 88, 17, 299⟩), (327,⟨rootFrom (F327*327) (2900466759 <<< 1097) 16, 133, 258, 83, 161⟩)]
private theorem check327 : (certs327.all fun (r,w) => w.check (F327*r) S327) = true := by decide +kernel
private theorem sBound327 : T327 < (S327+1)^2 := by decide +kernel
private theorem matches327 : (certs327.map Prod.fst) = cores (exps327.map Prod.fst) := by decide +kernel
private theorem T_eq_327 : divProd 327 = T327 := by decide +kernel
private theorem fact_327_checked : F327*T327 = factorial 327 := by
  change F327*T327 = factFrom 1 0 (300+27)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_327 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 327) : factorial 327/Q+1 ≠ y^2 := by
  rw [T_eq_327] at hd
  exact exclude exps327 certs327 fact_327_checked (by decide +kernel) (by decide +kernel)
    sBound327 matches327 check327 hQ hd
#print axioms exclude_327
private def F328 : Nat := 0x11b9c43fc6f4d4af4b2b84d0b6844d86f3031c91e4434e61b7bd03b77a3ee9229f520597fee0faad87defbe85bbf2e898fd88898dfedfaa3d0f1af16b4f9f4c0203fe2ef22e5af4ea0cdcf8d5fe216ccb3547f99a29e92a5cccf7623c18d5959985008abb79779bb14287197e14c2f4855a1ca5fe861baf68908f2706e33e7fd7e3939ba8659025b29bfcfbc02bdef2adb45310eb966a880e2f8782dd8bcc123003b58c1408c087729461c9a67a99768b389e38d58e88b0746d8cef0d7ca2774cc2ac4d797e4c6ca396030062213ab13eec404b0eb0821f7fcc62581c11ec84a516a9b036fc2c2e09c5d3cab6609772161e000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T328 : Nat := 11574317056
private def S328 : Nat := 107584
private def exps328 : List (Nat × Nat) := [(2, 12), (41, 4)]
private def certs328 : List (Nat × Gap) := [(1,⟨rootFrom (F328*1) (2260325417 <<< 1089) 16, 43081, 90133, 33675, 70454⟩), (41,⟨rootFrom (F328*41) (3618286116 <<< 1091) 16, 8909, 72391, 8702, 70709⟩), (2,⟨rootFrom (F328*2) (3196582860 <<< 1089) 16, 73840, 100357, 6413, 8716⟩), (82,⟨rootFrom (F328*82) (2558514649 <<< 1092) 16, 34343, 88246, 30468, 78289⟩)]
private theorem check328 : (certs328.all fun (r,w) => w.check (F328*r) S328) = true := by decide +kernel
private theorem sBound328 : T328 < (S328+1)^2 := by decide +kernel
private theorem matches328 : (certs328.map Prod.fst) = cores (exps328.map Prod.fst) := by decide +kernel
private theorem T_eq_328 : divProd 328 = T328 := by decide +kernel
private theorem fact_328_checked : F328*T328 = factorial 328 := by
  change F328*T328 = factFrom 1 0 (300+28)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_328 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 328) : factorial 328/Q+1 ≠ y^2 := by
  rw [T_eq_328] at hd
  exact exclude exps328 certs328 fact_328_checked (by decide +kernel) (by decide +kernel)
    sBound328 matches328 check328 hQ hd
#print axioms exclude_328
theorem band_319_329 {n Q y : Nat} (lo : 319 ≤ n) (hi : n < 329) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn319 : n=319
  · subst n; exact exclude_319 hQ hd
  by_cases hn320 : n=320
  · subst n; exact exclude_320 hQ hd
  by_cases hn321 : n=321
  · subst n; exact exclude_321 hQ hd
  by_cases hn322 : n=322
  · subst n; exact exclude_322 hQ hd
  by_cases hn323 : n=323
  · subst n; exact exclude_323 hQ hd
  by_cases hn324 : n=324
  · subst n; exact exclude_324 hQ hd
  by_cases hn325 : n=325
  · subst n; exact exclude_325 hQ hd
  by_cases hn326 : n=326
  · subst n; exact exclude_326 hQ hd
  by_cases hn327 : n=327
  · subst n; exact exclude_327 hQ hd
  by_cases hn328 : n=328
  · subst n; exact exclude_328 hQ hd
  omega
end KihelFarey
