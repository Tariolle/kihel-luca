module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F449 : Nat := 0x223bad640defad0e8c7e51afd0a8297ea90d4f6df7b2fca374c41345fca46ba5c87413eee473affcd313e1b70598edf90dfac3a421b36aef232f7f76c2e87fa077cf95e91cec864b4eaa097f1bf7c474fd40baa48bcca563ac4791ef23fbbef9e0894bfc901e06aa5acd0ce17dd2e533382eb3bfc0bddaefe41e14a9b76dceb47457b08a16a7e151a2e7ef1cc246cb383640c3401cd44b3ca026f7af702c52d2cbdf91ae3acda26a1d85548d37662f2b82450dfd14ce0e49fb4a142ca9d52419a6844e68167583786ddd94c9e444d811f277da7392fca9b583fe6fa51d80c6d61ebb233e8a56345e7d1772d6f8531033c7f77e806767357344941881599f4a6abdf672f583180a734ed874cbe29840189f5fb352e3d57d887ecd75dbeed858511b557919609978ab9643dbc5cd42cf164187340bb949380bfa3ca5df516f75706af9d5ce87f548083ea04b3f8c12e1909f795278a7316a03238123adafa912cc40f81869e3de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T449 : Nat := 449
private def S449 : Nat := 21
private def exps449 : List (Nat × Nat) := [(449, 1)]
private def certs449 : List (Nat × Gap) := [(1,⟨rootFrom (F449*1) (3141181858 <<< 1621) 16, 7, 16, 4, 9⟩), (449,⟨rootFrom (F449*449) (4160028140 <<< 1625) 16, 3, 13, 4, 17⟩)]
private theorem check449 : (certs449.all fun (r,w) => w.check (F449*r) S449) = true := by decide +kernel
private theorem sBound449 : T449 < (S449+1)^2 := by decide +kernel
private theorem matches449 : (certs449.map Prod.fst) = cores (exps449.map Prod.fst) := by decide +kernel
private theorem T_eq_449 : divProd 449 = T449 := by decide +kernel
private theorem fact_449_checked : F449*T449 = factorial 449 := by
  change F449*T449 = factFrom 1 0 (400+49)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_449 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 449) : factorial 449/Q+1 ≠ y^2 := by
  rw [T_eq_449] at hd
  exact exclude exps449 certs449 fact_449_checked (by decide +kernel) (by decide +kernel)
    sBound449 matches449 check449 hQ hd
#print axioms exclude_449
private def F450 : Nat := 0xa89f0bcd0f2fdd0ff6a2038576b4e576bbcdeda0753100e60484143ec0fa2ae062cf06da449fc7a15b0b2c92a833d411c1ba98901be52405ded1c8da134b1b01c4c20248d4f3875cf1b1581117b08da25f45f7ce2845cafa0c61b2bb392f73835634b6662a267956440c739888e5efaeeb5cc906e9583f06192d7cea7439190657aeb3b1c3c7422e7cadc5229cb052eb27299d9d01a81f9e8862238fe47efe7641c2330401ffef4779d95bfd5a3a887e546d9b59259388fc4b5ae9f350acecc354105c1b78621dee58316dfb9c020bf4290e7c061f173255eb5b6925078fe6675adb575fce7a9091c7966336c10dc6ad85eac6f899032d87aa126fec95dd3f67b5cac6f0ca27a601d08e81201ba55797b50666e666a07a9d3d28f0851a8834518a727a1ac4309b9920becdf936740178585ebf86194a9ecffd536db8ce3ffb577bac10012d24a7ffd8ceece18ebdd46332f66b2db68f13500263e43bc4f65e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T450 : Nat := 756680642578125000000000
private def S450 : Nat := 869873923380
private def exps450 : List (Nat × Nat) := [(2, 9), (3, 18), (5, 18)]
private def certs450 : List (Nat × Gap) := [(1,⟨rootFrom (F450*1) (3485748599 <<< 1590) 16, 274909177793, 854907157007, 24297164867, 75558845676⟩), (5,⟨rootFrom (F450*5) (3897185410 <<< 1591) 16, 100616894137, 406072222625, 148186571558, 598055137677⟩), (3,⟨rootFrom (F450*3) (3018746838 <<< 1591) 16, 159925992007, 210544507759, 551149526040, 725595034337⟩), (15,⟨rootFrom (F450*15) (3375061569 <<< 1592) 16, 184291532127, 537150885764, 267584118437, 779922140621⟩), (2,⟨rootFrom (F450*2) (2464796472 <<< 1591) 16, 349704226086, 829923802975, 48890273827, 116027199434⟩), (10,⟨rootFrom (F450*10) (2755726231 <<< 1592) 16, 377085058613, 513848624664, 537379343271, 732279442411⟩), (6,⟨rootFrom (F450*6) (4269152720 <<< 1591) 16, 263521908556, 512212191737, 283277942009, 550612343172⟩), (30,⟨rootFrom (F450*30) (2386528922 <<< 1593) 16, 383662341943, 619292314713, 494493495301, 798191502884⟩)]
private theorem check450 : (certs450.all fun (r,w) => w.check (F450*r) S450) = true := by decide +kernel
private theorem sBound450 : T450 < (S450+1)^2 := by decide +kernel
private theorem matches450 : (certs450.map Prod.fst) = cores (exps450.map Prod.fst) := by decide +kernel
private theorem T_eq_450 : divProd 450 = T450 := by decide +kernel
private theorem fact_450_checked : F450*T450 = factorial 450 := by
  change F450*T450 = factFrom 1 0 (400+50)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_450 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 450) : factorial 450/Q+1 ≠ y^2 := by
  rw [T_eq_450] at hd
  exact exclude exps450 certs450 fact_450_checked (by decide +kernel) (by decide +kernel)
    sBound450 matches450 check450 hQ hd
#print axioms exclude_450
private def F451 : Nat := 0x3be8964c1a88f54e061afc367376ad43963d14918a5e82fff2f45093656e9f0735aa8900cd4d73ec770c507b5441b7d5f715d5c7f94abbc9d8e35016a43b7f504d8e4a1a2c69d3168c1ffaf3a09ed7e7b69a46582084b16189beb89b569837e8ef39ebe67486ec4b5b420fa558823a564058ca18071456afd959fb23fca50553221c86ede5905225dbbe9fed6da79b4ab8e08be66b7f8ff55af298ee27b4cddfaa1cb9f8ed5ac82294e999cea26d1ba829d75d9c71bc21951d439a8d41d025042de09c87ac05a8dd68d106a3d0a654f6edca96851f1d4b99ef50b8dee4780da2729d0e1dfe00c43016a57976b85890605d76423c5f3edd91e711a98de513531d0b58db0426c97252ead885d523b96bbc1e647e36e3eff2e8c0fe41664d19bf463d642c6d3b2f0f98a95b523739ae29b47efa17fd798480a1fb138b8e7ee62e5e15f58b475398b381f9d6188bc7dbd84db3402920fd638fe0c881834466d635a7a7f56f5f29c614000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T451 : Nat := 203401
private def S451 : Nat := 451
private def exps451 : List (Nat × Nat) := [(11, 2), (41, 2)]
private def certs451 : List (Nat × Gap) := [(1,⟨rootFrom (F451*1) (4155413576 <<< 1625) 16, 317, 445, 265, 372⟩), (41,⟨rootFrom (F451*41) (3325953673 <<< 1628) 16, 295, 308, 227, 237⟩), (11,⟨rootFrom (F451*11) (3445486920 <<< 1627) 16, 122, 325, 119, 317⟩), (451,⟨rootFrom (F451*451) (2757735101 <<< 1630) 16, 89, 413, 25, 116⟩)]
private theorem check451 : (certs451.all fun (r,w) => w.check (F451*r) S451) = true := by decide +kernel
private theorem sBound451 : T451 < (S451+1)^2 := by decide +kernel
private theorem matches451 : (certs451.map Prod.fst) = cores (exps451.map Prod.fst) := by decide +kernel
private theorem T_eq_451 : divProd 451 = T451 := by decide +kernel
private theorem fact_451_checked : F451*T451 = factorial 451 := by
  change F451*T451 = factFrom 1 0 (400+51)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_451 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 451) : factorial 451/Q+1 ≠ y^2 := by
  rw [T_eq_451] at hd
  exact exclude exps451 certs451 fact_451_checked (by decide +kernel) (by decide +kernel)
    sBound451 matches451 check451 hQ hd
#print axioms exclude_451
private def F452 : Nat := 0x3ba4cd18e95fba1c1d7e1d220436696216c7feb60d5e1b44bac69bfcf644f8051f1d18d1e2d45821aa3dffc95592780abf93e201207242d1eba889c9ef992ab61067e01383b392525dd7adde036ce1cb6bfedd9ce99caa7797b9071493b45ce7297144d63415adc9e2ba3ea218fb18ae41b6c3fa5cc4088015e3755edac32943b9c316510e323ba192d5dd3f91b46cc5f47572710b1e4edff34ab6b0c951f24252d1ca72815b44d8e176bcd5c82dd0f0b38f7171f534f20de68f0dfbd083c5ec3d327c526133802d93ce01ca45fcd918f28fdbd632cd19c606d17ca130b4278c156285fdd1cd6042c4445b6e849d87cf20e215aef222e8cc34ee13b70cd3f656072c56f5f14a941f783c38d895994c9b0d8d81bb3f149d09f87772ab071e5effc4a7dcaec366268d4a26405048f635f2c5b17e1fcc87725600a770ded361b911059485ceb945dc6ce2b09f54ebe89af1e7c0f183489d2614c96c8f9c0bced08f9d694ff0d85c73400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T452 : Nat := 92345408
private def S452 : Nat := 9609
private def exps452 : List (Nat × Nat) := [(2, 6), (113, 3)]
private def certs452 : List (Nat × Gap) := [(1,⟨rootFrom (F452*1) (4146220183 <<< 1625) 16, 8107, 9247, 2681, 3058⟩), (113,⟨rootFrom (F452*113) (2754682820 <<< 1629) 16, 6521, 7871, 2990, 3609⟩), (2,⟨rootFrom (F452*2) (2931820408 <<< 1626) 16, 1792, 3299, 4043, 7443⟩), (226,⟨rootFrom (F452*226) (3895709804 <<< 1629) 16, 321, 622, 4831, 9361⟩)]
private theorem check452 : (certs452.all fun (r,w) => w.check (F452*r) S452) = true := by decide +kernel
private theorem sBound452 : T452 < (S452+1)^2 := by decide +kernel
private theorem matches452 : (certs452.map Prod.fst) = cores (exps452.map Prod.fst) := by decide +kernel
private theorem T_eq_452 : divProd 452 = T452 := by decide +kernel
private theorem fact_452_checked : F452*T452 = factorial 452 := by
  change F452*T452 = factFrom 1 0 (400+52)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_452 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 452) : factorial 452/Q+1 ≠ y^2 := by
  rw [T_eq_452] at hd
  exact exclude exps452 certs452 fact_452_checked (by decide +kernel) (by decide +kernel)
    sBound452 matches452 check452 hQ hd
#print axioms exclude_452
private def F453 : Nat := 0xb9865e297169dd9d39ab7ca629533f79e6cae8f53442686be73cfa35c0d244f6d95ffd8bd08eed8e8ec89794f875a4301f3cccc642c7e1f0d643899561bcdfc1a9a5df830a6845ad4d25dd1bf11dfa69f24a0f0f1133da115b001248efcc39d68b3c282b5128a7681224e0e53a1a45577a548e0b4989c4d3b8017e282ecada2ad1ac77876c878b6722de110965d92f9543e44fc6a16b572df7ad0bf6f07a09aa5b4f86210ddbdee1fc17ef989fbf2756c9ee4ff53a20cea7a556f12ecd996fc3e54dd281d555b277a9085aed50813c8b4abe6e1bbaa89dfefcdbda26061c0fc66f105cf9461bd0233b10888e22b206bf94b1d8012fe9d7a068d0d5cf25343572908cc6daff6f38bd8dfd03c074b4090bb3a0de5c2ba7f36705694d2ddad1ed5c88411a8054ed746c9cfbd828f4171beb11d2d03a5891786026f0402043473fe5c3b4ebeabc5ec020c443464faf1f96dc377c9f852fa2fee26d7ff7aa3a411d64467ded1b37bd49d390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T453 : Nat := 205209
private def S453 : Nat := 453
private def exps453 : List (Nat × Nat) := [(3, 2), (151, 2)]
private def certs453 : List (Nat × Gap) := [(1,⟨rootFrom (F453*1) (3656292669 <<< 1634) 16, 43, 391, 11, 100⟩), (151,⟨rootFrom (F453*151) (2808079782 <<< 1638) 16, 138, 305, 119, 263⟩), (3,⟨rootFrom (F453*3) (3166442335 <<< 1635) 16, 124, 445, 17, 61⟩), (453,⟨rootFrom (F453*453) (2431868427 <<< 1639) 16, 265, 279, 284, 299⟩)]
private theorem check453 : (certs453.all fun (r,w) => w.check (F453*r) S453) = true := by decide +kernel
private theorem sBound453 : T453 < (S453+1)^2 := by decide +kernel
private theorem matches453 : (certs453.map Prod.fst) = cores (exps453.map Prod.fst) := by decide +kernel
private theorem T_eq_453 : divProd 453 = T453 := by decide +kernel
private theorem fact_453_checked : F453*T453 = factorial 453 := by
  change F453*T453 = factFrom 1 0 (400+53)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_453 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 453) : factorial 453/Q+1 ≠ y^2 := by
  rw [T_eq_453] at hd
  exact exclude exps453 certs453 fact_453_checked (by decide +kernel) (by decide +kernel)
    sBound453 matches453 check453 hQ hd
#print axioms exclude_453
private def F454 : Nat := 0x14791a6de2350a629f2b2c4839bf954c9811e5930bf3080cc2387e3fd975ed173eca55cdd9a91f640dc7393d4fb2c4f8728e17f77f347cbca3382777513c985126db4a96f6ba21a2013b705e5d266924a854fce07695962d97316e634850420b84e4f30da86ab40e671e2cf58e3b103c20f3f89025fc4cd5bf57092f5ebf0970a5b252f67d8d1beb2320965832681ee57ab36a9c333301dd87d6bf7764d424b18b39ab9a19970e8c2b3c90e15d88e6be34770678880cfba32c7e8cbe5d42bf6a480df9a087c1bfd887f1977d241d1787ca034ba43fc65945f711841f3cae80254311da59a3b66955a02be0b5cab23f472bba173ad9144f738d35b632139a22a89402493ecde3b94de2c4bda31db728082443f8c57902c512d01694869c8c7f67f16e8f530b4aea674658dfecb2e5b74406484191a81affbd1a562acad438bebfd3cb62953b714e3ae6f764c3d1800d90a433ab286cd9e264d240e01eaefa73851f10d9cd6c37ab0000bd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T454 : Nat := 206116
private def S454 : Nat := 454
private def exps454 : List (Nat × Nat) := [(2, 2), (227, 2)]
private def certs454 : List (Nat × Gap) := [(1,⟨rootFrom (F454*1) (2429188682 <<< 1639) 16, 434, 449, 29, 30⟩), (227,⟨rootFrom (F454*227) (2287463616 <<< 1643) 16, 41, 304, 29, 215⟩), (2,⟨rootFrom (F454*2) (3435391579 <<< 1639) 16, 348, 443, 11, 14⟩), (454,⟨rootFrom (F454*454) (3234962068 <<< 1643) 16, 199, 241, 308, 373⟩)]
private theorem check454 : (certs454.all fun (r,w) => w.check (F454*r) S454) = true := by decide +kernel
private theorem sBound454 : T454 < (S454+1)^2 := by decide +kernel
private theorem matches454 : (certs454.map Prod.fst) = cores (exps454.map Prod.fst) := by decide +kernel
private theorem T_eq_454 : divProd 454 = T454 := by decide +kernel
private theorem fact_454_checked : F454*T454 = factorial 454 := by
  change F454*T454 = factFrom 1 0 (400+54)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_454 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 454) : factorial 454/Q+1 ≠ y^2 := by
  rw [T_eq_454] at hd
  exact exclude exps454 certs454 fact_454_checked (by decide +kernel) (by decide +kernel)
    sBound454 matches454 check454 hQ hd
#print axioms exclude_454
private def F455 : Nat := 0xb77e48f49f11b208b2050266923505c8236c2bae0eb44ab7733107042794cf88f2d893725bad7fc5fb1c5db0dc85ea25fb98a52ff38b13e712a4d435944864db3d6f4254524da1dac009eeb06715635e803b4d65d043e5c75a841dffff47f51aefc81f09a1033dd847ee4b6227a6ef3a31ca7e94b59117ab5bb9765eb732cdaa201d0ef91a25e5ea78e80c733b044bd0251cea26c5308a60e9c31754aa9ce6fbabcdff23475637c792990003feb56b698b08db65104b71a607392b2b9dac6bdfb44dc4f399138d622b4b63e258bd3220fd5b57313322d4a0371aba4bf8b71191187c793f6c9b79e3e7a97b8cd18a3c02be3d604e07bbe8e6e24c8031637d9a36b5174bb79bd192e073436b1a9d03e7d4e98cebee6ea78ecbb06b8848fed6321d8e5214c27660327a4d1893a7a0f7bed16da65e29144798fa3216f79ec69c18dec4962d29b0469d5ba76efb611083eb43fc50022baa88f7d80e38ac5a0949a7bc330121f6e2be725ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T455 : Nat := 42859350625
private def S455 : Nat := 207025
private def exps455 : List (Nat × Nat) := [(5, 4), (7, 4), (13, 4)]
private def certs455 : List (Nat × Gap) := [(1,⟨rootFrom (F455*1) (3636218609 <<< 1634) 16, 1299, 81767, 2765, 174046⟩), (13,⟨rootFrom (F455*13) (3277643161 <<< 1636) 16, 48613, 189287, 39361, 153262⟩), (7,⟨rootFrom (F455*7) (2405132538 <<< 1636) 16, 1433, 85819, 2955, 176968⟩), (91,⟨rootFrom (F455*91) (2167957173 <<< 1638) 16, 65269, 113201, 117497, 203784⟩), (5,⟨rootFrom (F455*5) (4065415996 <<< 1635) 16, 10393, 42599, 50275, 206068⟩), (65,⟨rootFrom (F455*65) (3664516457 <<< 1637) 16, 126056, 146675, 80467, 93629⟩), (35,⟨rootFrom (F455*35) (2689019925 <<< 1637) 16, 10437, 11042, 194801, 206093⟩), (455,⟨rootFrom (F455*455) (2423849805 <<< 1639) 16, 18368, 40797, 80053, 177805⟩)]
private theorem check455 : (certs455.all fun (r,w) => w.check (F455*r) S455) = true := by decide +kernel
private theorem sBound455 : T455 < (S455+1)^2 := by decide +kernel
private theorem matches455 : (certs455.map Prod.fst) = cores (exps455.map Prod.fst) := by decide +kernel
private theorem T_eq_455 : divProd 455 = T455 := by decide +kernel
private theorem fact_455_checked : F455*T455 = factorial 455 := by
  change F455*T455 = factFrom 1 0 (400+55)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_455 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 455) : factorial 455/Q+1 ≠ y^2 := by
  rw [T_eq_455] at hd
  exact exclude exps455 certs455 fact_455_checked (by decide +kernel) (by decide +kernel)
    sBound455 matches455 check455 hQ hd
#print axioms exclude_455
private def F456 : Nat := 0x202ef2b0850c6171f2e357e99ab814539a649c9740cdbe8f833fe388c05b68288c3a64c78ebb6518f400ae78167d52a9b77e3a23504f9a6ab83a363712d509a7a7967a4337672868bfa991078da161d9cd759b6854c109c4ff5dc2f513d5be3a97504c605fbaef18bfae50f47d37238fcfd447a014118aaca08e993ea9b5d90c5555f87a9774b32b1766c1bdb087742008e7b9b049fed3cadd6bbbe38593865ff1dd17a67a77f13bc75210f998b5c9efd88da58b13c960f782e72bc6d06d48db5668f8c524d01f192683a591b288f8402f5c88b9bfa735c456a78b88d5860f3b503638d17f145be33dfe5c02ffe9a736ea50c42d184dbb98754666c90d37353a029d1768887d235c4d4794782335578077b6b05defa260252b45f727996c57b6a0e2bdbc755340bd88c8bee889f9fd6a75db5c130bf09e10319765fb02a6c537be6db1920a450119e79e4af89c12700f02233a8cef33f7e52b9e232e9780b63cd9f0c16db500781d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T456 : Nat := 1869471037565976969216
private def S456 : Nat := 43237380096
private def exps456 : List (Nat × Nat) := [(2, 24), (3, 8), (19, 8)]
private def certs456 : List (Nat × Gap) := [(1,⟨rootFrom (F456*1) (3045690529 <<< 1621) 16, 17060689487, 38831870779, 6660784015, 15160624332⟩), (19,⟨rootFrom (F456*19) (3318964307 <<< 1623) 16, 2873962148, 23506051419, 3410430207, 27893807809⟩), (3,⟨rootFrom (F456*3) (2637645370 <<< 1622) 16, 15678984545, 34576693638, 7501187157, 16542286237⟩), (57,⟨rootFrom (F456*57) (2874307404 <<< 1624) 16, 29463487088, 31819167281, 13504861425, 14584609198⟩), (2,⟨rootFrom (F456*2) (2153628426 <<< 1622) 16, 3390571425, 43112931749, 10367699, 131830846⟩), (38,⟨rootFrom (F456*38) (2346862168 <<< 1624) 16, 9072673977, 38042380595, 9397397627, 39403970432⟩), (6,⟨rootFrom (F456*6) (3730193855 <<< 1622) 16, 19257093179, 30219628392, 24803222498, 38923017085⟩), (114,⟨rootFrom (F456*114) (4064884513 <<< 1624) 16, 33034723135, 41478330179, 25101736789, 31517688898⟩)]
private theorem check456 : (certs456.all fun (r,w) => w.check (F456*r) S456) = true := by decide +kernel
private theorem sBound456 : T456 < (S456+1)^2 := by decide +kernel
private theorem matches456 : (certs456.map Prod.fst) = cores (exps456.map Prod.fst) := by decide +kernel
private theorem T_eq_456 : divProd 456 = T456 := by decide +kernel
private theorem fact_456_checked : F456*T456 = factorial 456 := by
  change F456*T456 = factFrom 1 0 (400+56)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_456 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 456) : factorial 456/Q+1 ≠ y^2 := by
  rw [T_eq_456] at hd
  exact exclude exps456 certs456 fact_456_checked (by decide +kernel) (by decide +kernel)
    sBound456 matches456 check456 hQ hd
#print axioms exclude_456
private def F457 : Nat := 0xcbd99d349049f09f5d58ea7265c53d934c8efd361ca88fb458e14243de661129ce35a3f1d2b2d0b72ccf3f741f0c52b317b17a29b18170b483e04f5ef2f236b44390ac45ce16dde5bebee04ceb842d24471fb595df817609b1b811b2019ce62446f67d03f90e6a2802364d2222c581446c29d60073af4117787267422ddce3d01fa219520d302d3ee533f853565d415736cec38e784460a6812b8535884afad9e6482ed4361515ea1796150707f53b55cc0fdcdc296b0163e11db6964b1527db776d01e4e5172ad5178a797eb4d9e7bc78aa7812569abb3862b37dc423752a33251cbf793fe56d46985af0e855bcde61f84c020f17dd6730e946c8bbd286923b73740909b533c1b4a831c6eed5604076d5c5f1af4ccf8bd6c2bab619b95b21a55b79fb2ffeff2a46db0a7aee8541181b7f06ff829dd6c0106f8f86c50b7d5a6d38db7b3ea1e462c3fea37522fea9ef605e8d9c7e550e9a0b8fb71abb22b564d4830219a84becca901c8479835dd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T457 : Nat := 457
private def S457 : Nat := 21
private def exps457 : List (Nat × Nat) := [(457, 1)]
private def certs457 : List (Nat × Gap) := [(1,⟨rootFrom (F457*1) (3832615884 <<< 1656) 16, 6, 19, 1, 3⟩), (457,⟨rootFrom (F457*457) (2560374050 <<< 1661) 16, 10, 13, 7, 9⟩)]
private theorem check457 : (certs457.all fun (r,w) => w.check (F457*r) S457) = true := by decide +kernel
private theorem sBound457 : T457 < (S457+1)^2 := by decide +kernel
private theorem matches457 : (certs457.map Prod.fst) = cores (exps457.map Prod.fst) := by decide +kernel
private theorem T_eq_457 : divProd 457 = T457 := by decide +kernel
private theorem fact_457_checked : F457*T457 = factorial 457 := by
  change F457*T457 = factFrom 1 0 (400+57)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_457 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 457) : factorial 457/Q+1 ≠ y^2 := by
  rw [T_eq_457] at hd
  exact exclude exps457 certs457 fact_457_checked (by decide +kernel) (by decide +kernel)
    sBound457 matches457 check457 hQ hd
#print axioms exclude_457
private def F458 : Nat := 0xcb67abf42b5cc8695b7776ca76511b584998bcf01ff317c66619c7b5bf2bb6935b2c947eb5bb5e3bce3fb422d1d85048802a61dc778bc718bb7bc493d79604476f040f63d6060c5d6b0b9843cf0df2e98237accdfffef14efbabede23f1815b5868747154aadaf3c0b268836be159013a4f0bb43866fb5c540d9002f96d87eb447cf052498e5bb1ee5d20a3a8fbf6d5aefb37b956cd351e818ec4385587c0102c945ca1d87923eab898f9b214956834f7618c575f3ab0d20073136303c62cdc76c8b830205026f7d6e2087c32e4ecf31ffab36f89622c71bc181e95e8a3a3814d9929fc116f404835de43ea28480a6007f94817ed9c4e27e7faf2751361e4ff4e4ab1e422409b8e602609ed020ed74dd6c393706ac394b410d3427baa5635115587b6447ed1cca9a8b310666bbbd992c3468cca58b9b97667a7f00e2cc4d9190c1ad2b0ba189e5583f7adb2b4d7a9cb016cd05cb311930a037a5608aa838e914e2dca556e18eede4c1e7adca11080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T458 : Nat := 209764
private def S458 : Nat := 458
private def exps458 : List (Nat × Nat) := [(2, 2), (229, 2)]
private def certs458 : List (Nat × Gap) := [(1,⟨rootFrom (F458*1) (3828429519 <<< 1656) 16, 139, 262, 165, 311⟩), (229,⟨rootFrom (F458*229) (3620915706 <<< 1660) 16, 284, 387, 91, 124⟩), (2,⟨rootFrom (F458*2) (2707108474 <<< 1657) 16, 107, 451, 14, 59⟩), (458,⟨rootFrom (F458*458) (2560374050 <<< 1661) 16, 233, 301, 257, 332⟩)]
private theorem check458 : (certs458.all fun (r,w) => w.check (F458*r) S458) = true := by decide +kernel
private theorem sBound458 : T458 < (S458+1)^2 := by decide +kernel
private theorem matches458 : (certs458.map Prod.fst) = cores (exps458.map Prod.fst) := by decide +kernel
private theorem T_eq_458 : divProd 458 = T458 := by decide +kernel
private theorem fact_458_checked : F458*T458 = factorial 458 := by
  change F458*T458 = factFrom 1 0 (400+58)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_458 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 458) : factorial 458/Q+1 ≠ y^2 := by
  rw [T_eq_458] at hd
  exact exclude exps458 certs458 fact_458_checked (by decide +kernel) (by decide +kernel)
    sBound458 matches458 check458 hQ hd
#print axioms exclude_458
theorem band_449_459 {n Q y : Nat} (lo : 449 ≤ n) (hi : n < 459) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn449 : n=449
  · subst n; exact exclude_449 hQ hd
  by_cases hn450 : n=450
  · subst n; exact exclude_450 hQ hd
  by_cases hn451 : n=451
  · subst n; exact exclude_451 hQ hd
  by_cases hn452 : n=452
  · subst n; exact exclude_452 hQ hd
  by_cases hn453 : n=453
  · subst n; exact exclude_453 hQ hd
  by_cases hn454 : n=454
  · subst n; exact exclude_454 hQ hd
  by_cases hn455 : n=455
  · subst n; exact exclude_455 hQ hd
  by_cases hn456 : n=456
  · subst n; exact exclude_456 hQ hd
  by_cases hn457 : n=457
  · subst n; exact exclude_457 hQ hd
  by_cases hn458 : n=458
  · subst n; exact exclude_458 hQ hd
  omega
end KihelFarey
