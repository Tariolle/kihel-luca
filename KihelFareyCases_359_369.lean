module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F359 : Nat := 0x4e34d8dd274083e6d239b5dbebf1afd7da5023080945b309acaf6af5780f661447a2ef9a4ba6a2ccd7f4cdfb6eca16280e08fbcce20ddaace871e851749f9bf2d24640edbfeaf73399a2cf6213f617a2bd7a9fd36fd8abfc98c5e5d488382f9874231a83681ba99a157bc2eea3a0a49456067fb58c360917b30de7449c68ffc36979b9df1dac31046302a5b67762e0578d8b1493492fce1e6157e38cfe467b834d8ebff2aa75b200a1177ebb3d02be9fc3abe93505c5dbe9478a61deb08af3a2fdbdc35e0b4ae0743b65716ed48e7da7b97edb9a24d8282a82e50d632e51e2c0ee536cb10efc0d6c811820c04412ad0af579fd0417e5573db042e9043dd54cc2cb9a4dc0737082337be659be56614a8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T359 : Nat := 359
private def S359 : Nat := 18
private def exps359 : List (Nat × Nat) := [(359, 1)]
private def certs359 : List (Nat × Gap) := [(1,⟨rootFrom (F359*1) (2373892896 <<< 1232) 16, 11, 14, 4, 5⟩), (359,⟨rootFrom (F359*359) (2811178110 <<< 1236) 16, 3, 13, 4, 17⟩)]
private theorem check359 : (certs359.all fun (r,w) => w.check (F359*r) S359) = true := by decide +kernel
private theorem sBound359 : T359 < (S359+1)^2 := by decide +kernel
private theorem matches359 : (certs359.map Prod.fst) = cores (exps359.map Prod.fst) := by decide +kernel
private theorem T_eq_359 : divProd 359 = T359 := by decide +kernel
private theorem fact_359_checked : F359*T359 = factorial 359 := by
  change F359*T359 = factFrom 1 0 (300+59)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_359 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 359) : factorial 359/Q+1 ≠ y^2 := by
  rw [T_eq_359] at hd
  exact exclude exps359 certs359 fact_359_checked (by decide +kernel) (by decide +kernel)
    sBound359 matches359 check359 hQ hd
#print axioms exclude_359
private def F360 : Nat := 0x29428e576c364402c731dea5018e8a0ad2084bac96a45d39019f27d95ac2746b3b29a81d4bcc3cbf4f3c3816a2dcbccbccf0e9785feeeb0b9572570bf1a2d7dc13e280f6bc7917607d28e68add84133194b0f206898fd1e1221909cceee88f92c54e9f311360aef0e9ae1a1028a67caea513964758e974dc34c8236870c7a08bbc538fd2c0e45532b82755ce580a36762c2489f9317a9137186e32793259a5fe6122b7177341458f36d4022be710f1353e8805675c9ed4a0722be09dd3551a8ab92098657917c65722895874d53444a56445826c57a5c91685064a3063c4f4f54a2e3178cf4b5166520de1a3c121c208c1f97e5085c3b01772378e8b6ae7212aec3ff5f3f68c4fafbf700000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T360 : Nat := 4738381338321616896000000000000
private def S360 : Nat := 2176782336000000
private def exps360 : List (Nat × Nat) := [(2, 36), (3, 24), (5, 12)]
private def certs360 : List (Nat × Gap) := [(1,⟨rootFrom (F360*1) (3448533144 <<< 1189) 16, 489789762262877, 1318662728127987, 705614995104613, 1899729774166390⟩), (5,⟨rootFrom (F360*5) (3855577266 <<< 1190) 16, 206183612428373, 1001808333592635, 440819247395717, 2141859823134478⟩), (3,⟨rootFrom (F360*3) (2986517308 <<< 1190) 16, 878419539418317, 1039392225429500, 1005113422615148, 1189303095230347⟩), (15,⟨rootFrom (F360*15) (3339027859 <<< 1191) 16, 213379632948257, 213570342799086, 2145383122377538, 2147300576679931⟩), (2,⟨rootFrom (F360*2) (2438481171 <<< 1190) 16, 761642729222744, 1868308225441367, 229038285433583, 561830496370965⟩), (10,⟨rootFrom (F360*10) (2726304830 <<< 1191) 16, 7356389076983, 328316109780184, 41972770412277, 1873247398179649⟩), (6,⟨rootFrom (F360*6) (4223573282 <<< 1190) 16, 169343175063037, 261003482592952, 1268927069202315, 1955758678169267⟩), (30,⟨rootFrom (F360*30) (2361049242 <<< 1192) 16, 35980134426423, 1411334313315856, 26113630304137, 1024316976047977⟩)]
private theorem check360 : (certs360.all fun (r,w) => w.check (F360*r) S360) = true := by decide +kernel
private theorem sBound360 : T360 < (S360+1)^2 := by decide +kernel
private theorem matches360 : (certs360.map Prod.fst) = cores (exps360.map Prod.fst) := by decide +kernel
private theorem T_eq_360 : divProd 360 = T360 := by decide +kernel
private theorem fact_360_checked : F360*T360 = factorial 360 := by
  change F360*T360 = factFrom 1 0 (300+60)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_360 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 360) : factorial 360/Q+1 ≠ y^2 := by
  rw [T_eq_360] at hd
  exact exclude exps360 certs360 fact_360_checked (by decide +kernel) (by decide +kernel)
    sBound360 matches360 check360 hQ hd
#print axioms exclude_360
private def F361 : Nat := 0x81e00659941b0f41730ffeedd296a6d55426b662d87367d29e6e5d1f9724baea26dbfa44ff4347ac55e5329841e7dcbdf05c3c0d527437c0c65487fcf47d29d8f4eeee677494a5d6086d9c57a3698bef7122c527adfa0eaa74206eb2d06d18839f644ba2977118a061f0a89624a0465d63cea2738465a141f652e79ccf024379b2f9ce03716874086aa2513f335dce6672fa4f098a684f44d1eb1604b22985967f8f8f724706590cfe0bf0465cb6a309943c402606d2de39f3efd56ca13b62713a2b875c9fa5d87b20d91f15d0d41a9e8248a48760808b558b6cf592ff0db8da3c9f6f79826fe44ae67cfd5606f103bc472e8e5c3ebc5c02936c2b1f1f6be0ec04615397fe05d0389a6a243eb16569207d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T361 : Nat := 6859
private def S361 : Nat := 82
private def exps361 : List (Nat × Nat) := [(19, 3)]
private def certs361 : List (Nat × Gap) := [(1,⟨rootFrom (F361*1) (3059164430 <<< 1238) 16, 4, 43, 7, 75⟩), (19,⟨rootFrom (F361*19) (3333647151 <<< 1240) 16, 37, 69, 22, 41⟩)]
private theorem check361 : (certs361.all fun (r,w) => w.check (F361*r) S361) = true := by decide +kernel
private theorem sBound361 : T361 < (S361+1)^2 := by decide +kernel
private theorem matches361 : (certs361.map Prod.fst) = cores (exps361.map Prod.fst) := by decide +kernel
private theorem T_eq_361 : divProd 361 = T361 := by decide +kernel
private theorem fact_361_checked : F361*T361 = factorial 361 := by
  change F361*T361 = factFrom 1 0 (300+61)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_361 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 361) : factorial 361/Q+1 ≠ y^2 := by
  rw [T_eq_361] at hd
  exact exclude exps361 certs361 fact_361_checked (by decide +kernel) (by decide +kernel)
    sBound361 matches361 check361 hQ hd
#print axioms exclude_361
private def F362 : Nat := 0x99ccf68c1d22b2497c0422cc49401b3988bc84a04804119f7968439519bfdf4af1d1ac4eca65d1629491d9ed25624436acdc40ed4d17543bd87ad25da1b4931a83ffe5b9e526a9562b4e884dcb48b3fd8a71164ae0fcf0bfb0537d6f11f5e0e01cf9d251ea0efdd37f4c271cf0c3fd0d176310bb45d90f2f7be0d9f880a2b98a8156c34d5be9cb87ab2f289ca7d5ac3f1170d17cab1bf7af1129f93c1a3b5632884c2c36ee8a36a07da480a610888c1f30620bca06c13a58df3d4c2aacb95fc2762af917fc2c930ea0eebb92fbd9f0ac101e6c355acf6286f0619b362a0fc386546e7c73d3e16916c0f2ddaf60b4d6f164bca85219ac9572413b8aeecd08758a0f43b2af160e65eaa1ffba643b2e531438180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T362 : Nat := 131044
private def S362 : Nat := 362
private def exps362 : List (Nat × Nat) := [(2, 2), (181, 2)]
private def certs362 : List (Nat × Gap) := [(1,⟨rootFrom (F362*1) (3329039481 <<< 1240) 16, 22, 167, 39, 296⟩), (181,⟨rootFrom (F362*181) (2799227851 <<< 1244) 16, 217, 342, 125, 197⟩), (2,⟨rootFrom (F362*2) (2353986392 <<< 1241) 16, 180, 361, 1, 2⟩), (362,⟨rootFrom (F362*362) (3958705991 <<< 1244) 16, 43, 221, 36, 185⟩)]
private theorem check362 : (certs362.all fun (r,w) => w.check (F362*r) S362) = true := by decide +kernel
private theorem sBound362 : T362 < (S362+1)^2 := by decide +kernel
private theorem matches362 : (certs362.map Prod.fst) = cores (exps362.map Prod.fst) := by decide +kernel
private theorem T_eq_362 : divProd 362 = T362 := by decide +kernel
private theorem fact_362_checked : F362*T362 = factorial 362 := by
  change F362*T362 = factFrom 1 0 (300+62)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_362 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 362) : factorial 362/Q+1 ≠ y^2 := by
  rw [T_eq_362] at hd
  exact exclude exps362 certs362 fact_362_checked (by decide +kernel) (by decide +kernel)
    sBound362 matches362 check362 hQ hd
#print axioms exclude_362
private def F363 : Nat := 0x98f454b94b3a31ab1e8c449ef7abf0279da8e9dea7a4e966c646b4a083160355323d8e0b7f6fc42a95359a7a6ebe768e8cd01b9434db289c7438c45ecd86f1075a0a9a4c4823ec51b35f7a8808d78c94d1fba90412d8fa8975b7191c868db97ecb9c0eb6624b616389ba32f86a0281eb63ba85e5153fcff2123e3df1421d2fe8a39105a281f4daea85810dd9153f12335f0ef57411c866d785323615d83512b3dbb026bfc37b8d5f8c4b255aad827095437b096f0a0baee01e47ddfad2707389f040f25478de3e131527a2109a363bec537de1adb6e8eb1b7e13548f1057b740ab8c55de20a85d8fa3aa03758b990340b5f176caae44f127ca510e5531000a854f3c7f2041129b4ca553cdd258d922f398600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T363 : Nat := 47832147
private def S363 : Nat := 6916
private def exps363 : List (Nat × Nat) := [(3, 3), (11, 6)]
private def certs363 : List (Nat × Gap) := [(1,⟨rootFrom (F363*1) (3319868574 <<< 1240) 16, 3718, 5427, 1103, 1610⟩), (11,⟨rootFrom (F363*11) (2752689603 <<< 1242) 16, 736, 3665, 785, 3909⟩), (3,⟨rootFrom (F363*3) (2875090522 <<< 1241) 16, 173, 2671, 280, 4323⟩), (33,⟨rootFrom (F363*33) (2383899125 <<< 1243) 16, 2252, 6873, 77, 235⟩)]
private theorem check363 : (certs363.all fun (r,w) => w.check (F363*r) S363) = true := by decide +kernel
private theorem sBound363 : T363 < (S363+1)^2 := by decide +kernel
private theorem matches363 : (certs363.map Prod.fst) = cores (exps363.map Prod.fst) := by decide +kernel
private theorem T_eq_363 : divProd 363 = T363 := by decide +kernel
private theorem fact_363_checked : F363*T363 = factorial 363 := by
  change F363*T363 = factFrom 1 0 (300+63)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_363 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 363) : factorial 363/Q+1 ≠ y^2 := by
  rw [T_eq_363] at hd
  exact exclude exps363 certs363 fact_363_checked (by decide +kernel) (by decide +kernel)
    sBound363 matches363 check363 hQ hd
#print axioms exclude_363
private def F364 : Nat := 0x4b089025aa10ef807062063a6c4dc3af2e3979f6f8f9b8dd8d317b348802c29dad749a90fc1ea2223ab929551b550d559400d7334391f216ce69db382020ad08e106daa1b73ccfc3dfcead0c3729f623c2ecffea604650fdab9d83484c30960403a64428dc399fb41116100850a674326e2121c2afd67e5e0350aa82d57b43aa409bbba2a40bbd488243b708c48029d2a4855475aca839b0ef5626da5e7cda4d8b81f470f4dbf5b8ecba872e7205bb7b1502066c4597871179239911fac0a22c527dfd34cc01a0ecd0bb82e57340e777d0ee528548d5bb827d8abb091869572f582a9cdd69694c33b7d7870c03d237f359369828a0ba9b3584eb360cea5dd91e318dd686fb9aea31ad1f18b72cb561055800000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T364 : Nat := 2325992456359936
private def S364 : Nat := 48228544
private def exps364 : List (Nat × Nat) := [(2, 12), (7, 6), (13, 6)]
private def certs364 : List (Nat × Gap) := [(1,⟨rootFrom (F364*1) (2325237589 <<< 1232) 16, 36773393, 43120421, 23144893, 27139664⟩), (13,⟨rootFrom (F364*13) (4191881677 <<< 1233) 16, 27268643, 41442734, 4752605, 7222983⟩), (7,⟨rootFrom (F364*7) (3076000200 <<< 1233) 16, 7870643, 11952427, 24489502, 37189971⟩), (91,⟨rootFrom (F364*91) (2772669111 <<< 1235) 16, 132051, 15673231, 307939, 36549508⟩), (2,⟨rootFrom (F364*2) (3288382534 <<< 1232) 16, 16328509, 23022293, 33241436, 46868583⟩), (26,⟨rootFrom (F364*26) (2964107960 <<< 1234) 16, 28457119, 31545792, 17638602, 19553057⟩), (14,⟨rootFrom (F364*14) (2175060600 <<< 1234) 16, 3973300, 5413453, 32675817, 44519417⟩), (182,⟨rootFrom (F364*182) (3921146261 <<< 1235) 16, 3022885, 30718854, 4009269, 40742585⟩)]
private theorem check364 : (certs364.all fun (r,w) => w.check (F364*r) S364) = true := by decide +kernel
private theorem sBound364 : T364 < (S364+1)^2 := by decide +kernel
private theorem matches364 : (certs364.map Prod.fst) = cores (exps364.map Prod.fst) := by decide +kernel
private theorem T_eq_364 : divProd 364 = T364 := by decide +kernel
private theorem fact_364_checked : F364*T364 = factorial 364 := by
  change F364*T364 = factFrom 1 0 (300+64)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_364 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 364) : factorial 364/Q+1 ≠ y^2 := by
  rw [T_eq_364] at hd
  exact exclude exps364 certs364 fact_364_checked (by decide +kernel) (by decide +kernel)
    sBound364 matches364 check364 hQ hd
#print axioms exclude_364
private def F365 : Nat := 0x1b2e18f1d71d5a521fff0c23c05ff073f3d5bfa6fe6c36090ee3a085aeaf81d4fc6b801fc2460e89dcf4d9e23a3581e2a6ba7c2b1ec53bd513198c2886674f77f34e3f4b9314b41d0d65ff7af8434a4bcbc9dbcb4033f41f87416499cf3e26c808140cfd8b43d1534cfd264fa14a470f8de1c8c2d4829c87a4de0dd572623cd104ea8cec0c1c775531233f045b4e5a30afefc8bfb888f1bb0ea031bb700227efdca2cf18d1f6711ac4ed7cee69c6ace678e67077d5f22c39488db21dc3580016a66e6649d3a232cc6ff2ce565caf7e32bf22ecc7eff7f25686371fb4e721fcbc3232c346bf4b468799d9bf6c4fc2b17cc8e70d50eeff9717073d9e65044e59f79f4613e9b2fc75dc5d90879144ecead6ae518bfb7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T365 : Nat := 133225
private def S365 : Nat := 365
private def exps365 : List (Nat × Nat) := [(5, 2), (73, 2)]
private def certs365 : List (Nat × Gap) := [(1,⟨rootFrom (F365*1) (2798950029 <<< 1253) 16, 211, 360, 17, 29⟩), (73,⟨rootFrom (F365*73) (2989279941 <<< 1256) 16, 49, 219, 81, 362⟩), (5,⟨rootFrom (F365*5) (3129321265 <<< 1254) 16, 4, 185, 5, 231⟩), (365,⟨rootFrom (F365*365) (3342116576 <<< 1257) 16, 16, 27, 211, 356⟩)]
private theorem check365 : (certs365.all fun (r,w) => w.check (F365*r) S365) = true := by decide +kernel
private theorem sBound365 : T365 < (S365+1)^2 := by decide +kernel
private theorem matches365 : (certs365.map Prod.fst) = cores (exps365.map Prod.fst) := by decide +kernel
private theorem T_eq_365 : divProd 365 = T365 := by decide +kernel
private theorem fact_365_checked : F365*T365 = factorial 365 := by
  change F365*T365 = factFrom 1 0 (300+65)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_365 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 365) : factorial 365/Q+1 ≠ y^2 := by
  rw [T_eq_365] at hd
  exact exclude exps365 certs365 fact_365_checked (by decide +kernel) (by decide +kernel)
    sBound365 matches365 check365 hQ hd
#print axioms exclude_365
private def F366 : Nat := 0x12e84eb216a36cf1277fc00d7be3dae9d44b83f4d5c477ab73eb08fe4b97cd6704e3e19f49688589f125c640968916b8907e7bcf544629f53eae5d1db8836d5f215a7de2b420711ec1135df2749183fe2dfb4351177181bd7cae71cb79649904d14621b068b15de988af53f0582711ef555c38d067127be6e297055dfe388016778e5914c97e49211448af0282fa9b1fba8b808c37a304633ef982f44627ddee5d62a375eaf153d7a9094c0d819190c4c66533a49b677314c8ba79f4a838566db9cbf2f5f6c8b48e157b2134eaba3c01a224942dba407c5f76050712b15749b047ae66cfad3dd4c802384561296aa19064db8d35b61c7ce1ffffe550156a24f6addb2a742ccafb1f2b328202b6071724c1c769e100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T366 : Nat := 17944209936
private def S366 : Nat := 133956
private def exps366 : List (Nat × Nat) := [(2, 4), (3, 4), (61, 4)]
private def certs366 : List (Nat × Gap) := [(1,⟨rootFrom (F366*1) (2334459607 <<< 1249) 16, 84961, 98974, 64274, 74875⟩), (61,⟨rootFrom (F366*61) (2279089049 <<< 1252) 16, 46452, 107839, 53503, 124208⟩), (3,⟨rootFrom (F366*3) (4043402648 <<< 1249) 16, 18174, 114809, 12881, 81372⟩), (183,⟨rootFrom (F366*183) (3947498028 <<< 1252) 16, 25584, 26519, 107015, 110926⟩), (2,⟨rootFrom (F366*2) (3301424437 <<< 1249) 16, 86444, 124299, 16775, 24121⟩), (122,⟨rootFrom (F366*122) (3223118643 <<< 1252) 16, 11216, 62349, 17893, 99466⟩), (6,⟨rootFrom (F366*6) (2859117432 <<< 1250) 16, 62135, 133347, 1903, 4084⟩), (366,⟨rootFrom (F366*366) (2791302624 <<< 1253) 16, 70199, 95893, 64661, 88328⟩)]
private theorem check366 : (certs366.all fun (r,w) => w.check (F366*r) S366) = true := by decide +kernel
private theorem sBound366 : T366 < (S366+1)^2 := by decide +kernel
private theorem matches366 : (certs366.map Prod.fst) = cores (exps366.map Prod.fst) := by decide +kernel
private theorem T_eq_366 : divProd 366 = T366 := by decide +kernel
private theorem fact_366_checked : F366*T366 = factorial 366 := by
  change F366*T366 = factFrom 1 0 (300+66)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_366 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 366) : factorial 366/Q+1 ≠ y^2 := by
  rw [T_eq_366] at hd
  exact exclude exps366 certs366 fact_366_checked (by decide +kernel) (by decide +kernel)
    sBound366 matches366 check366 hQ hd
#print axioms exclude_366
private def F367 : Nat := 0x4efe9ec2d5c4b0643b7f9b021359859bdd8a8292ddca056445d0f398f39fd3e899cd4c75e65de0a93716eedb4601618e051670c614fcfc1dc383aa2c0dfc2520933b2a4c4aa4792d14ba26735255ca97e8be4f63811c5039706ee9c107b1827388b5e72b84341242f23b484bfd1afb299309556163b366e130ab1abaad0d3274665045a0cd3eace5b8c991ba44d85ca6cb06b3a9fe52c95d5937d400adbedb3e4986718c110e0d175433f3b9a5a3d18b25078e6de9c4df45e56237794749d136243b675de4c7003c58183c7a479251bd0177ed5cb5d7a63a327d7d2af3af6464d9eac298227d8b2890925374c8c663bba198d3a89a0be51a6b49f2a08371a5cef13c6a2dddfd4b6cc8e60e584d9b2e212f2a3d29ab0c481000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T367 : Nat := 367
private def S367 : Nat := 19
private def exps367 : List (Nat × Nat) := [(367, 1)]
private def certs367 : List (Nat × Gap) := [(1,⟨rootFrom (F367*1) (2385825128 <<< 1266) 16, 2, 13, 3, 19⟩), (367,⟨rootFrom (F367*367) (2856614641 <<< 1270) 16, 16, 19, 11, 13⟩)]
private theorem check367 : (certs367.all fun (r,w) => w.check (F367*r) S367) = true := by decide +kernel
private theorem sBound367 : T367 < (S367+1)^2 := by decide +kernel
private theorem matches367 : (certs367.map Prod.fst) = cores (exps367.map Prod.fst) := by decide +kernel
private theorem T_eq_367 : divProd 367 = T367 := by decide +kernel
private theorem fact_367_checked : F367*T367 = factorial 367 := by
  change F367*T367 = factFrom 1 0 (300+67)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_367 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 367) : factorial 367/Q+1 ≠ y^2 := by
  rw [T_eq_367] at hd
  exact exclude exps367 certs367 fact_367_checked (by decide +kernel) (by decide +kernel)
    sBound367 matches367 check367 hQ hd
#print axioms exclude_367
private def F368 : Nat := 0x1a856941fd697838061b701da24b4819ccc5405ab378f811835b417422076f36d5b486fd55a108f94ee4c316882fe13e331fc15d768610e61de456c87bb70c17b05ea4c1f6a1d7ea2b743bc213e99d3c501352fcf197a4c35cc011e1e277c06d929692da65bce799e8ad51d013ae4a9f0790238f1d63dee2830fc9427103d465c3efcbfb5e95d1c1102a99bef017b576eadb4e4c43665a0d66a0dcad71c3cb151b545e5e11e057cbcc935919371720e37b24874160e579354d84fdbf645e5ceda56e0b3e1ab1803960f1117a81b6772309f997905d78a58892198ba0cef567979781c2ed0598893672969a2b397198c9bad3802818481ef353403dba3d3b43b419acb05b1da0be83b909d3918616c2ea528a6704ca80f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T368 : Nat := 6748994797568
private def S368 : Nat := 2597882
private def exps368 : List (Nat × Nat) := [(2, 20), (23, 5)]
private def certs368 : List (Nat × Gap) := [(1,⟨rootFrom (F368*1) (2764814171 <<< 1253) 16, 308257, 1912396, 210597, 1306523⟩), (23,⟨rootFrom (F368*23) (3314895739 <<< 1255) 16, 1586811, 1693211, 872582, 931091⟩), (2,⟨rootFrom (F368*2) (3910037698 <<< 1253) 16, 211010, 518659, 923139, 2269060⟩), (46,⟨rootFrom (F368*46) (2343985256 <<< 1256) 16, 424037, 856173, 1081742, 2184145⟩)]
private theorem check368 : (certs368.all fun (r,w) => w.check (F368*r) S368) = true := by decide +kernel
private theorem sBound368 : T368 < (S368+1)^2 := by decide +kernel
private theorem matches368 : (certs368.map Prod.fst) = cores (exps368.map Prod.fst) := by decide +kernel
private theorem T_eq_368 : divProd 368 = T368 := by decide +kernel
private theorem fact_368_checked : F368*T368 = factorial 368 := by
  change F368*T368 = factFrom 1 0 (300+68)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_368 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 368) : factorial 368/Q+1 ≠ y^2 := by
  rw [T_eq_368] at hd
  exact exclude exps368 certs368 fact_368_checked (by decide +kernel) (by decide +kernel)
    sBound368 matches368 check368 hQ hd
#print axioms exclude_368
theorem band_359_369 {n Q y : Nat} (lo : 359 ≤ n) (hi : n < 369) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn359 : n=359
  · subst n; exact exclude_359 hQ hd
  by_cases hn360 : n=360
  · subst n; exact exclude_360 hQ hd
  by_cases hn361 : n=361
  · subst n; exact exclude_361 hQ hd
  by_cases hn362 : n=362
  · subst n; exact exclude_362 hQ hd
  by_cases hn363 : n=363
  · subst n; exact exclude_363 hQ hd
  by_cases hn364 : n=364
  · subst n; exact exclude_364 hQ hd
  by_cases hn365 : n=365
  · subst n; exact exclude_365 hQ hd
  by_cases hn366 : n=366
  · subst n; exact exclude_366 hQ hd
  by_cases hn367 : n=367
  · subst n; exact exclude_367 hQ hd
  by_cases hn368 : n=368
  · subst n; exact exclude_368 hQ hd
  omega
end KihelFarey
