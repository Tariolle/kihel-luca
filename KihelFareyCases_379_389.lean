module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F379 : Nat := 0x1bc849fb65d885c787817add8fb70cd24cacfbe36bc6b62920d8316c3639df7405c32e9fde76b0db6f3d76632f8d47677a0230be9caa2da2260986df17b614fd97fe5e53d3991660647d84b4c91034b26034f8e482cbdd90f4b8c8ea664c55e8406f44faa9c493da01f4c2cb3f1086afee2d2703ef032eadef97e2fe7206fd871755f131046414111507f6413b841d0cadc5b1078b59f75a705acf0b4ac6aeaf2bbecde5c3b1051a696d95b0b5b4742bd6dea4d75a1376610bcd5f1ee8b03aaddec41536a2e8302b7e56e3d7c748d57af75ad3304d293b516f95b7ea0e7c23fda1f3077e9204f5ae01106958c4765d167e6881751f62c14f0dd397415a7f99f1bfcba35a9e8f48b2bfb8bffd7f3dc43a70e1cadde37d6ad1b77f4de44f9d5d94caabed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T379 : Nat := 379
private def S379 : Nat := 19
private def exps379 : List (Nat × Nat) := [(379, 1)]
private def certs379 : List (Nat × Gap) := [(1,⟨rootFrom (F379*1) (2829792487 <<< 1317) 16, 15, 17, 8, 9⟩), (379,⟨rootFrom (F379*379) (3443136272 <<< 1321) 16, 9, 19, 1, 2⟩)]
private theorem check379 : (certs379.all fun (r,w) => w.check (F379*r) S379) = true := by decide +kernel
private theorem sBound379 : T379 < (S379+1)^2 := by decide +kernel
private theorem matches379 : (certs379.map Prod.fst) = cores (exps379.map Prod.fst) := by decide +kernel
private theorem T_eq_379 : divProd 379 = T379 := by decide +kernel
private theorem fact_379_checked : F379*T379 = factorial 379 := by
  change F379*T379 = factFrom 1 0 (300+79)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_379 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 379) : factorial 379/Q+1 ≠ y^2 := by
  rw [T_eq_379] at hd
  exact exclude exps379 certs379 fact_379_checked (by decide +kernel) (by decide +kernel)
    sBound379 matches379 check379 hQ hd
#print axioms exclude_379
private def F380 : Nat := 0x5b522ae07715b129c409ef55f6e05cc37b1eb04658112b769af0b2c520a645327ee069f84dd77ce3218737a32aa29c5babd693895516866f8329ee7f686227c48a58117a873c092d1d6a354fa94291e5d653c780e90aa7e0817417c8799620674ca8dd6b184a8574712c84dcf5be069d9de5327e3ba9684118b443fe08e24aeb2cc2d5fea169ddecbff53982d7ab4422d888fe745679fe108266800781161f34513e8e4833db9adbdcfed4bc07c3a728274eb397817a6c76fec59a140da6ea834bc61a12bdbe5bb17011741dd4e2b6b9b56641207168b701a94a7fc2b2ee7a4a8fb4abab7fd87f50241cd3d8a44a5c284cd7cb33fb6102dbaf06a904c38934e087990a94313b28f43b4b9afd5d0cd04853c5c0e1f55d34a4b1a4d34d348b4804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T380 : Nat := 3010936384000000
private def S380 : Nat := 54872000
private def exps380 : List (Nat × Nat) := [(2, 12), (5, 6), (19, 6)]
private def certs380 : List (Nat × Gap) := [(1,⟨rootFrom (F380*1) (2565223022 <<< 1300) 16, 20269273, 51251513, 12138299, 30692082⟩), (19,⟨rootFrom (F380*19) (2795386980 <<< 1302) 16, 6642088, 29823047, 9097295, 40846953⟩), (5,⟨rootFrom (F380*5) (2868006527 <<< 1301) 16, 3461837, 49789620, 962475, 13842727⟩), (95,⟨rootFrom (F380*95) (3125337655 <<< 1303) 16, 1825835, 2539271, 38590986, 53670223⟩), (2,⟨rootFrom (F380*2) (3627773188 <<< 1300) 16, 18982391, 38008210, 13847774, 27727229⟩), (38,⟨rootFrom (F380*38) (3953274179 <<< 1302) 16, 5395908, 21423755, 9471299, 37604568⟩), (10,⟨rootFrom (F380*10) (4055973727 <<< 1301) 16, 10172719, 11369702, 40647363, 45430175⟩), (190,⟨rootFrom (F380*190) (2209947450 <<< 1304) 16, 3584919, 44246414, 2256524, 27850865⟩)]
private theorem check380 : (certs380.all fun (r,w) => w.check (F380*r) S380) = true := by decide +kernel
private theorem sBound380 : T380 < (S380+1)^2 := by decide +kernel
private theorem matches380 : (certs380.map Prod.fst) = cores (exps380.map Prod.fst) := by decide +kernel
private theorem T_eq_380 : divProd 380 = T380 := by decide +kernel
private theorem fact_380_checked : F380*T380 = factorial 380 := by
  change F380*T380 = factFrom 1 0 (300+80)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_380 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 380) : factorial 380/Q+1 ≠ y^2 := by
  rw [T_eq_380] at hd
  exact exclude exps380 certs380 fact_380_checked (by decide +kernel) (by decide +kernel)
    sBound380 matches380 check380 hQ hd
#print axioms exclude_380
private def F381 : Nat := 0x2905e292ed22696661505a6dcf58a69df52fc2d79b443a4f049fa59dfd0bb0b807e0f8116a0782448469a6eca3c4a18cba9209979b4c09c9231ad00531bdc5c6c9c3b8de1b8a03c7ed69411b47d637ce50d9a3f6496796043e847630df22c0a7a9cf4d1ba8633d4bf980a4b5f536ec000f2c399eb3638dfc86becb01e4bcfd0d87f2ab74f1dfe91841e0d92b6304ff6df1c3d59e828a759ae7c5142cac788aa65431d5360c63463e715d13773f33334e367594e47e7c2bc32e5f321769f4d8d4128489062fda4f4619de43793a9df8732507a7658bf8b16ce5d31bc0f14b303addd71d88878bf6bc2798f51605c9dc3e9eea2a12c9fc9a2e912c02f1294ae1944d24e8b657ab7c9825c7d7e0c16fa4f30f2eff417158972fce545d1fbeabab9e66c49a54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T381 : Nat := 145161
private def S381 : Nat := 381
private def exps381 : List (Nat × Nat) := [(3, 2), (127, 2)]
private def certs381 : List (Nat × Gap) := [(1,⟨rootFrom (F381*1) (3438614751 <<< 1321) 16, 185, 217, 318, 373⟩), (127,⟨rootFrom (F381*127) (2421951264 <<< 1325) 16, 7, 54, 45, 347⟩), (3,⟨rootFrom (F381*3) (2977927729 <<< 1322) 16, 32, 161, 65, 327⟩), (381,⟨rootFrom (F381*381) (4194942643 <<< 1325) 16, 22, 167, 39, 296⟩)]
private theorem check381 : (certs381.all fun (r,w) => w.check (F381*r) S381) = true := by decide +kernel
private theorem sBound381 : T381 < (S381+1)^2 := by decide +kernel
private theorem matches381 : (certs381.map Prod.fst) = cores (exps381.map Prod.fst) := by decide +kernel
private theorem T_eq_381 : divProd 381 = T381 := by decide +kernel
private theorem fact_381_checked : F381*T381 = factorial 381 := by
  change F381*T381 = factFrom 1 0 (300+81)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_381 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 381) : factorial 381/Q+1 ≠ y^2 := by
  rw [T_eq_381] at hd
  exact exclude exps381 certs381 fact_381_checked (by decide +kernel) (by decide +kernel)
    sBound381 matches381 check381 hQ hd
#print axioms exclude_381
private def F382 : Nat := 0x3ce4d7d001987f191ae574ae80bcbdc0cf7b94414354d2cb197a7995f1438b44e67b01919e75848c49811c6e917371bd3bc25a0e27bb8ef9db05c6d1a3157d20ff3d60b9ec6f02d511ffa4cadd32406c82e5c8ea0d9016b8bebcb3e41ec795649acdcfcbb4e455f2e207d6ac1877770b026ae14a115b02aa6b702064bec8cb22c21041319eb5e6a0c8e365cc3783b83bf8daa230a4a861675afe6c4e2d47bc883882e7310ef82aefc333b12e1aeba47aa9206521b7bdf77bde33eb6ba3da7c8c48b10d8059447e28e9b916f531a6d4539c306be9bf6301d16067a41db26736982d2d10bc9a255ec29e5e9af18516fb3e9e45d8bdb7a493030e2ff8abb83fddfe410e61a7912575f028e5d48c52a6eb66a048cbbaeb74bda24f86c5d82e85fb67c92b994806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T382 : Nat := 145924
private def S382 : Nat := 382
private def exps382 : List (Nat × Nat) := [(2, 2), (191, 2)]
private def certs382 : List (Nat × Gap) := [(1,⟨rootFrom (F382*1) (4189448282 <<< 1325) 16, 127, 382, 1, 3⟩), (191,⟨rootFrom (F382*191) (3618707949 <<< 1329) 16, 62, 67, 335, 362⟩), (2,⟨rootFrom (F382*2) (2962387290 <<< 1326) 16, 34, 113, 99, 329⟩), (382,⟨rootFrom (F382*382) (2558812930 <<< 1330) 16, 220, 269, 229, 280⟩)]
private theorem check382 : (certs382.all fun (r,w) => w.check (F382*r) S382) = true := by decide +kernel
private theorem sBound382 : T382 < (S382+1)^2 := by decide +kernel
private theorem matches382 : (certs382.map Prod.fst) = cores (exps382.map Prod.fst) := by decide +kernel
private theorem T_eq_382 : divProd 382 = T382 := by decide +kernel
private theorem fact_382_checked : F382*T382 = factorial 382 := by
  change F382*T382 = factFrom 1 0 (300+82)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_382 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 382) : factorial 382/Q+1 ≠ y^2 := by
  rw [T_eq_382] at hd
  exact exclude exps382 certs382 fact_382_checked (by decide +kernel) (by decide +kernel)
    sBound382 matches382 check382 hQ hd
#print axioms exclude_382
private def F383 : Nat := 0x87967c1882cd915fe24751625d5e417244fc6607a0efeaab81e718a1c188292596417b6a411822f66dda9f52a195510d1e03ab8cecb03b468d9248c5e06464f16cd2a6537b56de0a75677cea43ad583a9d25acf045db08d7b393237cbc18ddc05640abe2cff33af02310fc1a892a60ec5f8e034a6fcce95b7de155e0d25e0f6e90a3396980277e5999cd74364acc26446906b08ad7617b81a637e91fc20a6ee63ff458ced818cb7a8460254f6ca917e7ae7cc5aea7a3d801aaaf12fd588308ba4c0b5ad3fcc3e5f91109c4024c623b5d7b12410823c96f9837ec4508afb0992baef70bf832299d92cfa91e782e1b3fc55961fdadcddb4de719a3086e3aed154794d309a89fcbad2e92d05ed7c238f2be2e7c96c15f2d9c0e5b9b529e6ef70bdd038a37f8c27c18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T383 : Nat := 383
private def S383 : Nat := 19
private def exps383 : List (Nat × Nat) := [(383, 1)]
private def certs383 : List (Nat × Gap) := [(1,⟨rootFrom (F383*1) (3125721179 <<< 1334) 16, 1, 17, 1, 16⟩), (383,⟨rootFrom (F383*383) (3823223084 <<< 1338) 16, 9, 17, 8, 15⟩)]
private theorem check383 : (certs383.all fun (r,w) => w.check (F383*r) S383) = true := by decide +kernel
private theorem sBound383 : T383 < (S383+1)^2 := by decide +kernel
private theorem matches383 : (certs383.map Prod.fst) = cores (exps383.map Prod.fst) := by decide +kernel
private theorem T_eq_383 : divProd 383 = T383 := by decide +kernel
private theorem fact_383_checked : F383*T383 = factorial 383 := by
  change F383*T383 = factFrom 1 0 (300+83)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_383 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 383) : factorial 383/Q+1 ≠ y^2 := by
  rw [T_eq_383] at hd
  exact exclude exps383 certs383 fact_383_checked (by decide +kernel) (by decide +kernel)
    sBound383 matches383 check383 hQ hd
#print axioms exclude_383
private def F384 : Nat := 0xbdf598701091a99b855b9b1b3138c941290c6545ccfd3fe0b6ee5118ef4cddfe1c9af35f5e5ba40c57e30b7585c9d1a7db639b0289fe0ab48cc04d9b9b0ffd35ad2e2512bfc318697ccd6345a16ba871055e1aac0b3f46cc932c053ca00c5cf3b68751f81e126589168e7d68b7bde3adb88ec6384b299e0635736a26f5cc008cdb069fcc583de2c3ffa0d65172bdcb8f7c1513e5fc3c40dfc7831f82ff3afb1f3b0c962c3530e6c2d2fa1e0808059979072fcd32f745c3fd2f46843041027eb52be9fb7245ae5f571749075f57b32d989f503d24ce0e27fde08cead79c985dcab87e0cca1b6f9053026473431ec4336adfc950ad44759df44ac79d4fa2812e5152ab5a33ff98ba713e0f718fab527a2091a9843261fe951ac99e42d206cd69b31fffcd300865c000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T384 : Nat := 472769874482845188096
private def S384 : Nat := 21743271936
private def exps384 : List (Nat × Nat) := [(2, 56), (3, 8)]
private def certs384 : List (Nat × Gap) := [(1,⟨rootFrom (F384*1) (3699731646 <<< 1308) 16, 6468916715, 12285871793, 6472064177, 12291849504⟩), (3,⟨rootFrom (F384*3) (3204061593 <<< 1309) 16, 16079509239, 17553982112, 5007458552, 5466636857⟩), (2,⟨rootFrom (F384*2) (2616105336 <<< 1309) 16, 8643290880, 19068058063, 3126513967, 6897436484⟩), (6,⟨rootFrom (F384*6) (2265613680 <<< 1310) 16, 8622733165, 9778115062, 14417577568, 16349425371⟩)]
private theorem check384 : (certs384.all fun (r,w) => w.check (F384*r) S384) = true := by decide +kernel
private theorem sBound384 : T384 < (S384+1)^2 := by decide +kernel
private theorem matches384 : (certs384.map Prod.fst) = cores (exps384.map Prod.fst) := by decide +kernel
private theorem T_eq_384 : divProd 384 = T384 := by decide +kernel
private theorem fact_384_checked : F384*T384 = factorial 384 := by
  change F384*T384 = factFrom 1 0 (300+84)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_384 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 384) : factorial 384/Q+1 ≠ y^2 := by
  rw [T_eq_384] at hd
  exact exclude exps384 certs384 fact_384_checked (by decide +kernel) (by decide +kernel)
    sBound384 matches384 check384 hQ hd
#print axioms exclude_384
private def F385 : Nat := 0x5974af1a3b35c8031295daa44a9d29c47dbe206141e1176c257e3555cbb247db37cde81346bb61354fa9913c6883466403c5229e9382d65e6394975ab84d8771e210d94a00a1274f3416efd24238bfc23e7954cf7cd04f6fe5bff95881629dfef636c63f4c4d6588e0247f5f3b5b90092217faa879b3dea549a32b046088d193c7bfd2a1efcefc18a5e29dc7754d0ad2ce84c20d91695ef5e4759928f959ffcca84aff239eee0dea2d3f016160d69615e35d8b04157d41c585a3e921629a68380c6ccaf7e93dd45e5d1fa6e76834fb55f7d36467193ddf95fdf052615858045d3b047c3ae23f6936924f028c570588aff206042fc225a5912e545fc59982568af250a4958f594b7d1fabef97de44007eddd965d5c1a764a005fd4e41e8ca6f78aebfe01ddc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T385 : Nat := 21970650625
private def S385 : Nat := 148225
private def exps385 : List (Nat × Nat) := [(5, 4), (7, 4), (11, 4)]
private def certs385 : List (Nat × Gap) := [(1,⟨rootFrom (F385*1) (2538891391 <<< 1330) 16, 22219, 45704, 68219, 140325⟩), (11,⟨rootFrom (F385*11) (4210275064 <<< 1331) 16, 48757, 97301, 41432, 82683⟩), (7,⟨rootFrom (F385*7) (3358637613 <<< 1331) 16, 3497, 88158, 3726, 93931⟩), (77,⟨rootFrom (F385*77) (2784835193 <<< 1333) 16, 44543, 96653, 50247, 109030⟩), (5,⟨rootFrom (F385*5) (2838566869 <<< 1331) 16, 6107, 19878, 45424, 147853⟩), (55,⟨rootFrom (F385*55) (2353615312 <<< 1333) 16, 12903, 147553, 2188, 25021⟩), (35,⟨rootFrom (F385*35) (3755071008 <<< 1332) 16, 1857, 5818, 45598, 142859⟩), (385,⟨rootFrom (F385*385) (3113540398 <<< 1334) 16, 42821, 85487, 33428, 66735⟩)]
private theorem check385 : (certs385.all fun (r,w) => w.check (F385*r) S385) = true := by decide +kernel
private theorem sBound385 : T385 < (S385+1)^2 := by decide +kernel
private theorem matches385 : (certs385.map Prod.fst) = cores (exps385.map Prod.fst) := by decide +kernel
private theorem T_eq_385 : divProd 385 = T385 := by decide +kernel
private theorem fact_385_checked : F385*T385 = factorial 385 := by
  change F385*T385 = factFrom 1 0 (300+85)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_385 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 385) : factorial 385/Q+1 ≠ y^2 := by
  rw [T_eq_385] at hd
  exact exclude exps385 certs385 fact_385_checked (by decide +kernel) (by decide +kernel)
    sBound385 matches385 check385 hQ hd
#print axioms exclude_385
private def F386 : Nat := 0x12f7d686ac682ab65a43af0ea1ddf36eef084ef55a7353d6ac09ba5fcdefc9f8d024014a76288acac1968ecb9003d036e4a1858d8489ec4fd31ab07765258e18e127a90a84ec6ef01fccd51e51495a5f93d08c6edb34d7c0f8bce493937714a749e28f5e07caf8a9af00b5a5ce75065b72c8279e1a0c19b1ccb7adf83d3ade87a133c600a197811604601fe5991fd0f397968c32d77713cdbc0269d7d8eb96aed0f956b4dfac540101e3588324c1ce29cb514f25e6056dfe0129a1d39526648155b3af1b9fb4072be2d75a07ac42a8084bde3bceed11100a18c2b29da236ac54005cdc4470632825d8e415dbda1c2c855ac71351e3e819f42fd20e2d13a83da7b5521be94eca61db5807af3fa72e48497812de781d24cd97b62e09d7732c9b41f678fe533e31a506e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T386 : Nat := 148996
private def S386 : Nat := 386
private def exps386 : List (Nat × Nat) := [(2, 2), (193, 2)]
private def certs386 : List (Nat × Gap) := [(1,⟨rootFrom (F386*1) (2338201776 <<< 1343) 16, 34, 69, 171, 347⟩), (193,⟨rootFrom (F386*193) (4060417151 <<< 1346) 16, 86, 331, 33, 127⟩), (2,⟨rootFrom (F386*2) (3306716663 <<< 1343) 16, 262, 365, 145, 202⟩), (386,⟨rootFrom (F386*386) (2871148502 <<< 1347) 16, 86, 147, 141, 241⟩)]
private theorem check386 : (certs386.all fun (r,w) => w.check (F386*r) S386) = true := by decide +kernel
private theorem sBound386 : T386 < (S386+1)^2 := by decide +kernel
private theorem matches386 : (certs386.map Prod.fst) = cores (exps386.map Prod.fst) := by decide +kernel
private theorem T_eq_386 : divProd 386 = T386 := by decide +kernel
private theorem fact_386_checked : F386*T386 = factorial 386 := by
  change F386*T386 = factFrom 1 0 (300+86)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_386 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 386) : factorial 386/Q+1 ≠ y^2 := by
  rw [T_eq_386] at hd
  exact exclude exps386 certs386 fact_386_checked (by decide +kernel) (by decide +kernel)
    sBound386 matches386 check386 hQ hd
#print axioms exclude_386
private def F387 : Nat := 0x12dec690a5d799aa97e077f80738d4a22565a8f199269aeee4767de5df011aa40cd416c604bcfafa711c26f247cc89127af622c98f4aa710c21e42c07afd37059f516e4dc0d1f85a1b843f0af502cf359202c19bf7f2cd9598d517ae4634c1d7aa3b2e8f4304e7a222eccc35a7a284d7e2967a7d0b81516b8b56986f07145e225ba1ea3c14af250e56fd9cb527883e0762897b13e387b1b7b37fd4c07fad127396de396a934adf3237d0447785367ae2a4f0c8bfd1f54daf3d766001d3819c05bdc56f22d8bd1d86472ff99771f6087dacf065155c86e38cffc71f8eaeb4986928e3da748ede5fd68f2836a2051360b32fc510acce4281a8e98121aed4c8ff71e3ec15a263cd2951b8183b606e93030465f3646f28cbca17a31a28c607fc07caa976236a540062df800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T387 : Nat := 57960603
private def S387 : Nat := 7613
private def exps387 : List (Nat × Nat) := [(3, 6), (43, 3)]
private def certs387 : List (Nat × Gap) := [(1,⟨rootFrom (F387*1) (2332159911 <<< 1343) 16, 842, 7541, 91, 815⟩), (43,⟨rootFrom (F387*43) (3823248811 <<< 1345) 16, 328, 5081, 273, 4229⟩), (3,⟨rootFrom (F387*3) (4039419457 <<< 1343) 16, 1334, 6101, 1545, 7066⟩), (129,⟨rootFrom (F387*129) (3311030595 <<< 1346) 16, 267, 2273, 725, 6172⟩)]
private theorem check387 : (certs387.all fun (r,w) => w.check (F387*r) S387) = true := by decide +kernel
private theorem sBound387 : T387 < (S387+1)^2 := by decide +kernel
private theorem matches387 : (certs387.map Prod.fst) = cores (exps387.map Prod.fst) := by decide +kernel
private theorem T_eq_387 : divProd 387 = T387 := by decide +kernel
private theorem fact_387_checked : F387*T387 = factorial 387 := by
  change F387*T387 = factFrom 1 0 (300+87)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_387 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 387) : factorial 387/Q+1 ≠ y^2 := by
  rw [T_eq_387] at hd
  exact exclude exps387 certs387 fact_387_checked (by decide +kernel) (by decide +kernel)
    sBound387 matches387 check387 hQ hd
#print axioms exclude_387
private def F388 : Nat := 0x1c612df1450af12c657345c05499b6e6ddbeef30fb4f480976ef1a3c86eb2b6f91e4ea584b5a6b629a2cea0ebe4407ae16bc5e62f2bff0c1b1b4da22296f95ecb7b49beda75634c9f5b6709f1ecb4be2e20fbc1fd84a7b37e767331fe2a507656b4e8991c903a19cab1192072d3746708506202d9079dd2fda9f61f0999a7c10bed5dc9e6b6e16f7ce704594356e1755a6f34a260065e2eae44d9ff71903b2fb5126207044a467a3ac6d0d10e64afa88386435644d975bad7cc9980b872ff395889a08d0bf7d0c4646080ec8ea7f1816969fcdafaf32a91b2e680b6b43545d3e118deda13ce70cc663c20b1e9dd41e4de0d738a58f52566a961c267bb93bfdbf14e990fcb354f1b21ae66d40da142b76bae176ffd0ea7649050e300473ff36103228a5984390cfd797280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T388 : Nat := 58411072
private def S388 : Nat := 7642
private def exps388 : List (Nat × Nat) := [(2, 6), (97, 3)]
private def certs388 : List (Nat × Gap) := [(1,⟨rootFrom (F388*1) (2860046308 <<< 1347) 16, 547, 6073, 674, 7483⟩), (97,⟨rootFrom (F388*97) (3521023674 <<< 1350) 16, 547, 1875, 1821, 6242⟩), (2,⟨rootFrom (F388*2) (4044716277 <<< 1347) 16, 2014, 6493, 585, 1886⟩), (194,⟨rootFrom (F388*194) (2489739717 <<< 1351) 16, 413, 722, 3991, 6977⟩)]
private theorem check388 : (certs388.all fun (r,w) => w.check (F388*r) S388) = true := by decide +kernel
private theorem sBound388 : T388 < (S388+1)^2 := by decide +kernel
private theorem matches388 : (certs388.map Prod.fst) = cores (exps388.map Prod.fst) := by decide +kernel
private theorem T_eq_388 : divProd 388 = T388 := by decide +kernel
private theorem fact_388_checked : F388*T388 = factorial 388 := by
  change F388*T388 = factFrom 1 0 (300+88)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_388 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 388) : factorial 388/Q+1 ≠ y^2 := by
  rw [T_eq_388] at hd
  exact exclude exps388 certs388 fact_388_checked (by decide +kernel) (by decide +kernel)
    sBound388 matches388 check388 hQ hd
#print axioms exclude_388
theorem band_379_389 {n Q y : Nat} (lo : 379 ≤ n) (hi : n < 389) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn379 : n=379
  · subst n; exact exclude_379 hQ hd
  by_cases hn380 : n=380
  · subst n; exact exclude_380 hQ hd
  by_cases hn381 : n=381
  · subst n; exact exclude_381 hQ hd
  by_cases hn382 : n=382
  · subst n; exact exclude_382 hQ hd
  by_cases hn383 : n=383
  · subst n; exact exclude_383 hQ hd
  by_cases hn384 : n=384
  · subst n; exact exclude_384 hQ hd
  by_cases hn385 : n=385
  · subst n; exact exclude_385 hQ hd
  by_cases hn386 : n=386
  · subst n; exact exclude_386 hQ hd
  by_cases hn387 : n=387
  · subst n; exact exclude_387 hQ hd
  by_cases hn388 : n=388
  · subst n; exact exclude_388 hQ hd
  omega
end KihelFarey
