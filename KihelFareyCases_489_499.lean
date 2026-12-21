module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F489 : Nat := 0x81febd98c117e543ae1695592c6c9f86c66109c66acb20afa2a7fc52d8c73584bbaca5d1018f4fb121415abf207efae86613fc7a7ddbe7d380215ee1a616fa1175324ba1f5bb4f0f5cd2e44df0c8b9bb22e22b02e94971428c3c321980b85b6a172ff4ce73de952d76a0843aa86fe6e96de92c48a1014a011129a6976b036433ba17014e74a0dfbb6e04971bca6bc53cab32a8935f830ce33a19f0e28c4451cba945ae6339cd2a64c67277d1f25c605800bf81259692ebe86439abe67adf5cc30d71613ba8c7b15c802f5d09c15df08e853e8c054d25817ab70ab703c1c16236d852ec40f1c43ebf2740dfc1418bd8dfca1fba6e002f69af6168a3cdbd42aae901fc3fb5e21ebb34be1998044e5793040af7f5c6a1d4edc16c4e8fcbeeff055f7e9f4527be6fdf18e9f89ea48a3201e7a4e79bf3e4caa363bb4eafec1a940a6f5950a53b069235f7aee9b50d1fe162a7dd5afac09f83126e1bbd8311fd60d9497848689744f37b4b015c6e8b256022ce9c63237096e3e06ffc2061502f99dc24cd74cfbe3d5e25c4548057908000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T489 : Nat := 239121
private def S489 : Nat := 489
private def exps489 : List (Nat × Nat) := [(3, 2), (163, 2)]
private def certs489 : List (Nat × Gap) := [(1,⟨rootFrom (F489*1) (3060577191 <<< 1794) 16, 289, 474, 25, 41⟩), (163,⟨rootFrom (F489*163) (2442177113 <<< 1798) 16, 10, 363, 7, 254⟩), (3,⟨rootFrom (F489*3) (2650537598 <<< 1795) 16, 197, 366, 204, 379⟩), (489,⟨rootFrom (F489*489) (4229974840 <<< 1798) 16, 9, 143, 26, 413⟩)]
private theorem check489 : (certs489.all fun (r,w) => w.check (F489*r) S489) = true := by decide +kernel
private theorem sBound489 : T489 < (S489+1)^2 := by decide +kernel
private theorem matches489 : (certs489.map Prod.fst) = cores (exps489.map Prod.fst) := by decide +kernel
private theorem T_eq_489 : divProd 489 = T489 := by decide +kernel
private theorem fact_489_checked : F489*T489 = factorial 489 := by
  change F489*T489 = factFrom 1 0 (400+89)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_489 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 489) : factorial 489/Q+1 ≠ y^2 := by
  rw [T_eq_489] at hd
  exact exclude exps489 certs489 fact_489_checked (by decide +kernel) (by decide +kernel)
    sBound489 matches489 check489 hQ hd
#print axioms exclude_489
private def F490 : Nat := 0x127654a23f874c896055e807e814f14b00c35f8f70ea1d82875d290ec20fa039a5b1305b584625aade816307d5bac0b8d36b1ccaad85a4bda14661b77ec4be36413bfef4e4d401ad10535f96fd3406521d33741c282db521af9ef602d3dea1a258e670cb5db02e0ea4eb662ac66b002216e26e039c5d90bc82539213a62b78b8a20b08323e25ed7ace898e86b1a2a3717da195590bf9c5380d207a9a61a1c54334ff9ec6615f95f95b05b1af74da2a1a8fe69618b5c720a44916dda67173bef9f38a90c288974361df0dd96f7c0d74ece58573fd87d2206a30da65e6afa08d5022e5a25dc071a22ce35a22a374896282d4f06490083ec0f758fcd9843043361fdc1cd0d124bf24f2338a2819ae7882d4c3187b1720e4999083a1b932413db12b2ad6bc88b32918f4e49e5fb985a8fedafcb83d90002650526b6a0a71a3832dc2214401c4f38dfa17932ed2643193056490e703e0eaed738a9a29c2354d65c14ae6ae80c1b16f9fddf05a9036579204ebc9659344c4baa5c57fbbf140e99a5b69918e9092c329c324f57400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T490 : Nat := 13841287201000000
private def S490 : Nat := 117649000
private def exps490 : List (Nat × Nat) := [(2, 6), (5, 6), (7, 12)]
private def certs490 : List (Nat × Gap) := [(1,⟨rootFrom (F490*1) (2306810609 <<< 1781) 16, 85744039, 96954652, 26283983, 29720485⟩), (7,⟨rootFrom (F490*7) (3051623596 <<< 1782) 16, 50024506, 111505325, 40455703, 90176329⟩), (5,⟨rootFrom (F490*5) (2579092666 <<< 1782) 16, 31457711, 68117935, 34727001, 75197194⟩), (35,⟨rootFrom (F490*35) (3411818901 <<< 1783) 16, 12166795, 13043183, 105963032, 113595669⟩), (2,⟨rootFrom (F490*2) (3262322849 <<< 1781) 16, 47730775, 91876983, 29926297, 57605138⟩), (14,⟨rootFrom (F490*14) (2157823739 <<< 1783) 16, 89544032, 92753351, 98083351, 101598725⟩), (10,⟨rootFrom (F490*10) (3647387827 <<< 1782) 16, 28297349, 91582849, 21361502, 69135353⟩), (70,⟨rootFrom (F490*70) (2412520282 <<< 1784) 16, 32401732, 32787501, 112308657, 113645783⟩)]
private theorem check490 : (certs490.all fun (r,w) => w.check (F490*r) S490) = true := by decide +kernel
private theorem sBound490 : T490 < (S490+1)^2 := by decide +kernel
private theorem matches490 : (certs490.map Prod.fst) = cores (exps490.map Prod.fst) := by decide +kernel
private theorem T_eq_490 : divProd 490 = T490 := by decide +kernel
private theorem fact_490_checked : F490*T490 = factorial 490 := by
  change F490*T490 = factFrom 1 0 (400+90)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_490 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 490) : factorial 490/Q+1 ≠ y^2 := by
  rw [T_eq_490] at hd
  exact exclude exps490 certs490 fact_490_checked (by decide +kernel) (by decide +kernel)
    sBound490 matches490 check490 hQ hd
#print axioms exclude_490
private def F491 : Nat := 0x38bdd32778d5c15ff57f7bbc5fe3e7cdd70988190c140a94b9af91461b46d86a2eaf8ff0386e363493051448b5f0156185386839ecbec3c1524231110a972c2df26e43659aa46fc4f26c62cf1f1d618c91d719d683423b67a7526950b867343ef804edf935e3599128a8eeee99f757fd6354ef1c0bc2d837bbd9d10ee95ee430f047664342e3f7ee056a7a00f5355398a1780728ee93d5111decb801a67ab914bc5b6a97011c250667cb5e7bf33ce488ee4c8df7b99ff3e2d227ffa88ac7102b5ae77246a20d927a8c3e4a44095542d2a3a42f0fd0d8df6a518f93f68476371377e1e4f0912cfa8fa0d1aa0d3473db465eb25d0972c526b939ea5afdc553bec59513b20935c12e3169d3a749e7e82f4bac54a7ba26cd97dde496bbdaa7a137c7fafd812ddb7c5ff1ef0e6fb2eeb9688c49435538e5dbc9a02d247009cb743826409c6b8d67eaa15e923eb37f4306ac48a0d9acbe1222cdc471a3313bf5fd07e94cae66b28d8b06a0dc76bd1d0211133bbf9f9cde2d3250cd96c2f1107d1a52597067acd4875d97b9eaef057161ce1e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T491 : Nat := 491
private def S491 : Nat := 22
private def exps491 : List (Nat × Nat) := [(491, 1)]
private def certs491 : List (Nat × Gap) := [(1,⟨rootFrom (F491*1) (4044085164 <<< 1807) 16, 5, 8, 12, 19⟩), (491,⟨rootFrom (F491*491) (2800341913 <<< 1812) 16, 9, 16, 4, 7⟩)]
private theorem check491 : (certs491.all fun (r,w) => w.check (F491*r) S491) = true := by decide +kernel
private theorem sBound491 : T491 < (S491+1)^2 := by decide +kernel
private theorem matches491 : (certs491.map Prod.fst) = cores (exps491.map Prod.fst) := by decide +kernel
private theorem T_eq_491 : divProd 491 = T491 := by decide +kernel
private theorem fact_491_checked : F491*T491 = factorial 491 := by
  change F491*T491 = factFrom 1 0 (400+91)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_491 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 491) : factorial 491/Q+1 ≠ y^2 := by
  rw [T_eq_491] at hd
  exact exclude exps491 certs491 fact_491_checked (by decide +kernel) (by decide +kernel)
    sBound491 matches491 check491 hQ hd
#print axioms exclude_491
private def F492 : Nat := 0x4269159e345cc83ac4d6030dd49b04cef9c461f0e89796ddd7e80110e9659a331dca94849f7f98b912383db3972fd4d81c12525a4a3e7b1e47b21663714b4289f1cd4b3a6cdcb0f014e0cb52ab9d072b95eb4d8e163f893cf265bf8a63915ded9e5cd3d68b437124b83a4dd467ebd09560865e05e2c556d9236b00f124cf3197d55aa676a8ed0c7256de30fa3a50b4e04182eb22d36b4892f22eaf6f341c7f3c3170ebb3a06e29c73bc37fc2709a43e53a14cc6479abfd9ed9bb1a05aa9663cbb1ae6fec39fbef766e586645c8af7c2eebfa3be979b8d786cb1678813f0b8de6904fd3b7e1e2a4b4bb52c3f9adbc2037d5d80bb85b70023cb852ba1a2c683a94e7c24cb653668df5b6413df1b32bef483ead7ad1aae273dabda240553b6bd0f0ce16fa0d6c9645005e63b4b2706ebb036ae733af30feaf346129881d8e4bb0910f97cec385356fd8d21e9016a827096f7e1f44f7367d8baf81ed8ed2fb8609b264c7b729af3eb0668702ad2073dad5b0b2e100ec82a3b00894af8d32dcfa39261963810319452577b65a2e1140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T492 : Nat := 14183735261958144
private def S492 : Nat := 119095488
private def exps492 : List (Nat × Nat) := [(2, 12), (3, 6), (41, 6)]
private def certs492 : List (Nat × Gap) := [(1,⟨rootFrom (F492*1) (2187551108 <<< 1790) 16, 17087530, 25980573, 64737027, 98428799⟩), (41,⟨rootFrom (F492*41) (3501790380 <<< 1792) 16, 72428020, 83051499, 41701939, 47818628⟩), (3,⟨rootFrom (F492*3) (3788949663 <<< 1790) 16, 57585248, 57907265, 69095073, 69481453⟩), (123,⟨rootFrom (F492*123) (3032639428 <<< 1793) 16, 55913920, 67863147, 49186563, 59698103⟩), (2,⟨rootFrom (F492*2) (3093664445 <<< 1790) 16, 3496419, 109435147, 943807, 29540412⟩), (82,⟨rootFrom (F492*82) (2476139724 <<< 1793) 16, 17047096, 26916349, 68135325, 107581619⟩), (6,⟨rootFrom (F492*6) (2679192000 <<< 1791) 16, 20601797, 26404856, 75494143, 96759131⟩), (246,⟨rootFrom (F492*246) (4288799808 <<< 1793) 16, 89953192, 118185841, 52487577, 68961293⟩)]
private theorem check492 : (certs492.all fun (r,w) => w.check (F492*r) S492) = true := by decide +kernel
private theorem sBound492 : T492 < (S492+1)^2 := by decide +kernel
private theorem matches492 : (certs492.map Prod.fst) = cores (exps492.map Prod.fst) := by decide +kernel
private theorem T_eq_492 : divProd 492 = T492 := by decide +kernel
private theorem fact_492_checked : F492*T492 = factorial 492 := by
  change F492*T492 = factFrom 1 0 (400+92)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_492 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 492) : factorial 492/Q+1 ≠ y^2 := by
  rw [T_eq_492] at hd
  exact exclude exps492 certs492 fact_492_checked (by decide +kernel) (by decide +kernel)
    sBound492 matches492 check492 hQ hd
#print axioms exclude_492
private def F493 : Nat := 0x6c9b9117320dea523a9153d794fa41e1be0a513b6e5d3db26ebe6720e001c940ca832bf8c63c4cfea4bbebbbe3517c65bc99c4d60335ac8c796edfe1786ef034bbb0cc056c6311af0863fc939a612fda3ef89cce877db1b8cb6c6732450d2291186016b891fe6f6c0d614648af83c38b086cc90ecb2f63d87082b1ea1db32bcd5906329849fd317e7eed24ac3c29cfc2182dfe94b32bd297e940fc14bfc4227871c79c67163cf445beccea5bf7e5957754640a61dd7356a3716d8ce9799946256b4bb44c892f2799d5fe9863cd17e90829669e2300bf6f98057a18eeca715d4405bf8f561a6bd86bcab98ea6fcb6f9bcda0b427401fbb745a30ca7e2716e8ceab93b3957bf0b7127c82acf17944d49b753beb1a0892f58dbfd7f0e4d41b76e7a39fb1e3ea9bc5e0a3439ce83b9600393da7a870a7b25d5af17d57e34e3cff00ceaf907fd4a7333c95763851f09912555a0fddb01fa10861b3ae814339f2c79a23eca47ab9f4c395e665fde154ae0709220c953212ea3b9510aee2c11be417b2c3f8884f5eba2c7531b437c31ec388e2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T493 : Nat := 243049
private def S493 : Nat := 493
private def exps493 : List (Nat × Nat) := [(17, 2), (29, 2)]
private def certs493 : List (Nat × Gap) := [(1,⟨rootFrom (F493*1) (2797500368 <<< 1812) 16, 223, 346, 194, 301⟩), (29,⟨rootFrom (F493*29) (3766250132 <<< 1814) 16, 242, 455, 25, 47⟩), (17,⟨rootFrom (F493*17) (2883597376 <<< 1814) 16, 313, 368, 387, 455⟩), (493,⟨rootFrom (F493*493) (3882161777 <<< 1816) 16, 272, 469, 29, 50⟩)]
private theorem check493 : (certs493.all fun (r,w) => w.check (F493*r) S493) = true := by decide +kernel
private theorem sBound493 : T493 < (S493+1)^2 := by decide +kernel
private theorem matches493 : (certs493.map Prod.fst) = cores (exps493.map Prod.fst) := by decide +kernel
private theorem T_eq_493 : divProd 493 = T493 := by decide +kernel
private theorem fact_493_checked : F493*T493 = factorial 493 := by
  change F493*T493 = factFrom 1 0 (400+93)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_493 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 493) : factorial 493/Q+1 ≠ y^2 := by
  rw [T_eq_493] at hd
  exact exclude exps493 certs493 fact_493_checked (by decide +kernel) (by decide +kernel)
    sBound493 matches493 check493 hQ hd
#print axioms exclude_493
private def F494 : Nat := 0x380e0d44decb35e6d91f707d254f4c1c6b7b4f96007cd9037e53c7479c5b76f34d36bbf988d85e44de24ea87291c8a65c8eaf64f90df451c3ce46e86e3923b3ae870f23a54729f1b43b3fedc147d065f17e4a8f82bd83503bf77050881a12d5fe72b1dfa26e133fb60bb2478211f63189ca1ad101c4d26e872dfd4759ad9cdeb3a8f09a2795acc1465b0050c982ece39b5f311b938838ac9f5f510d217ec0ded57c66f91b3d6e0633503af4fe42b55ae25e765fc62c6fb7d72bf0ab58a30f61dc18881ebdcdf96ebe481b6ea45e742cbe12987770f1aa1af435f287bc8c25639234be4d94f06dba29e19b8c7744a6fa0a409ef71cbf767c1e6e2a1bc18f271becacf7fa4b163717cdc2b16e1fc7507589bf6b664efcd08385f9954c51db5ebe659b401a40dc426fad3fe0dc383c8d821ed5ee8c47222b376d6f01db503afee4785cd88b06dd7ffc5529206c5fe2eb74e1db70f11791189e57f9d290fabf813484c19424cef627b0ccbead0c2f3ce31b6bcf98935a59460c47334f313e02c78b1a09c3cf9a2358e6f69a31d5737cabb78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T494 : Nat := 59553569296
private def S494 : Nat := 244036
private def exps494 : List (Nat × Nat) := [(2, 4), (13, 4), (19, 4)]
private def certs494 : List (Nat × Gap) := [(1,⟨rootFrom (F494*1) (4019542514 <<< 1807) 16, 118717, 175614, 60094, 88895⟩), (19,⟨rootFrom (F494*19) (2190097453 <<< 1810) 16, 38779, 68816, 111178, 197293⟩), (13,⟨rootFrom (F494*13) (3623166660 <<< 1809) 16, 17346, 30187, 132823, 231150⟩), (247,⟨rootFrom (F494*247) (3948254332 <<< 1811) 16, 49420, 78779, 113919, 181595⟩), (2,⟨rootFrom (F494*2) (2842245769 <<< 1808) 16, 179054, 233937, 71373, 93250⟩), (38,⟨rootFrom (F494*38) (3097265520 <<< 1810) 16, 18433, 172634, 21284, 199335⟩), (26,⟨rootFrom (F494*26) (2561965715 <<< 1810) 16, 149538, 175175, 187481, 219623⟩), (494,⟨rootFrom (F494*494) (2791837412 <<< 1812) 16, 36445, 105443, 55632, 160955⟩)]
private theorem check494 : (certs494.all fun (r,w) => w.check (F494*r) S494) = true := by decide +kernel
private theorem sBound494 : T494 < (S494+1)^2 := by decide +kernel
private theorem matches494 : (certs494.map Prod.fst) = cores (exps494.map Prod.fst) := by decide +kernel
private theorem T_eq_494 : divProd 494 = T494 := by decide +kernel
private theorem fact_494_checked : F494*T494 = factorial 494 := by
  change F494*T494 = factFrom 1 0 (400+94)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_494 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 494) : factorial 494/Q+1 ≠ y^2 := by
  rw [T_eq_494] at hd
  exact exclude exps494 certs494 fact_494_checked (by decide +kernel) (by decide +kernel)
    sBound494 matches494 check494 hQ hd
#print axioms exclude_494
private def F495 : Nat := 0x1cc1a6b4a56ef956f7bb578a24a700a2ffed11acc9676bf04b9403b6d7eb6633c477fd91ca8e0a415bfea94539b9365d2800b897b42435bf536ff487385dd0a5f659650e052031582a1e12aa4f8367c8254e53d5778bcce9bfca31dd0a43edf66bdbc526cb8973659e991fdde699dd6735da6134d3ed50da032073e0738d058d08520ae9bbaaf75c67db71a2eb7cd395a4373efeacf658d5cb51e8418404554792262176f6ed408fa3170a664ffb2a7e59f4a85f31a813c033f4ad3614a021aab37adc08214dd43392018f7bc646801986529918ff87909b5abc865fb500b9c6187accfb45136c6645c5c3a2f8a12ed128bc3778ca9076e976ec2cee955c4815f485419599159375596ab264173db86b0fad5314b486f9e1f3d00645bf0e38f5323bcfaa8ca14be67d18ea8a52a668f543fb71ab020f1b19211a6ec8c164919ae31e5d8b877f75fd681fdcfdfd209abb579d6235d05ad80addaeea1f9c1d9825a341956dd321824c8bf45cb7f17dd9f216a0d505a2c7d97c50ec4db4d157bb6b958bcf4b613ef85eb05327e5e8f080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T495 : Nat := 14710627334390625
private def S495 : Nat := 121287375
private def exps495 : List (Nat × Nat) := [(3, 12), (5, 6), (11, 6)]
private def certs495 : List (Nat × Gap) := [(1,⟨rootFrom (F495*1) (2878972455 <<< 1803) 16, 79269292, 97927435, 85028023, 105041637⟩), (11,⟨rootFrom (F495*11) (2387117854 <<< 1805) 16, 39684607, 58629196, 67245380, 99346897⟩), (5,⟨rootFrom (F495*5) (3218789057 <<< 1804) 16, 49810511, 89610804, 28541264, 51346705⟩), (55,⟨rootFrom (F495*55) (2668878896 <<< 1806) 16, 311323, 32204462, 918553, 95018695⟩), (3,⟨rootFrom (F495*3) (2493263283 <<< 1804) 16, 5352212, 30710911, 19960539, 114533269⟩), (33,⟨rootFrom (F495*33) (4134609406 <<< 1805) 16, 71397153, 121190543, 5333291, 9052804⟩), (15,⟨rootFrom (F495*15) (2787553093 <<< 1805) 16, 27455471, 79047850, 24790922, 71376269⟩), (165,⟨rootFrom (F495*165) (2311316923 <<< 1807) 16, 104429435, 107124774, 20611739, 21143731⟩)]
private theorem check495 : (certs495.all fun (r,w) => w.check (F495*r) S495) = true := by decide +kernel
private theorem sBound495 : T495 < (S495+1)^2 := by decide +kernel
private theorem matches495 : (certs495.map Prod.fst) = cores (exps495.map Prod.fst) := by decide +kernel
private theorem T_eq_495 : divProd 495 = T495 := by decide +kernel
private theorem fact_495_checked : F495*T495 = factorial 495 := by
  change F495*T495 = factFrom 1 0 (400+95)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_495 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 495) : factorial 495/Q+1 ≠ y^2 := by
  rw [T_eq_495] at hd
  exact exclude exps495 certs495 fact_495_checked (by decide +kernel) (by decide +kernel)
    sBound495 matches495 check495 hQ hd
#print axioms exclude_495
private def F496 : Nat := 0x6aa655ca8d2b66e81351d5edd03d73042155fd7c180fde8dd9282fad6252f3a8fc61ac160c9a083877b5f7735a216495fabf67d5ac0122c7d3216136f8279c1bae05b17d5cc499da6818172919bfb929246f3de3637504347302ca93ea31e471163e61c956ec935b43f242f7a3d113b1539225f5eddc72a45f0d0a4570fcd7b60f4032218952c0bd0905ff1655f3aa846d6d60463918e92bfb27a222f1f04521ac4ea99b68344e5dc439c1ddb7384ca5026e8f510334a78830c4206b824551bd358e993c5ca2a2257a6f5d7fba056d6d3ecb9e8cddbd26fc3e7e736e00f8ff9b0a363ad52a75e33b739faf0718312ce7f608e26c0afa06980fed4d66c81023220dfbabff2536430e7d6d43a915df5b1bb5941156c9295f3f09bd067fdad6ac1d657f7e02cd98ebd93db96668614d28b261c3d627c1494bd5facd8531b680716f9c745b60919c9409cccf06a656b6f10da6f24747a6fd07e02ff13e89c2a5c75c54da1b538f3f5a6fdd40f4a633d9183000bd6489557e95756f6ed99c1f7c8e595ff269b042714cf4f064a932d53b5a68b8e08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T496 : Nat := 30019840638976
private def S496 : Nat := 5479036
private def exps496 : List (Nat × Nat) := [(2, 20), (31, 5)]
private def certs496 : List (Nat × Gap) := [(1,⟨rootFrom (F496*1) (2772169574 <<< 1812) 16, 2274518, 4634687, 529679, 1079304⟩), (31,⟨rootFrom (F496*31) (3858696740 <<< 1814) 16, 853791, 1126333, 3519229, 4642616⟩), (2,⟨rootFrom (F496*2) (3920439808 <<< 1812) 16, 2489541, 4634201, 2682002, 4992461⟩), (62,⟨rootFrom (F496*62) (2728510631 <<< 1815) 16, 1861461, 5091067, 1105192, 3022683⟩)]
private theorem check496 : (certs496.all fun (r,w) => w.check (F496*r) S496) = true := by decide +kernel
private theorem sBound496 : T496 < (S496+1)^2 := by decide +kernel
private theorem matches496 : (certs496.map Prod.fst) = cores (exps496.map Prod.fst) := by decide +kernel
private theorem T_eq_496 : divProd 496 = T496 := by decide +kernel
private theorem fact_496_checked : F496*T496 = factorial 496 := by
  change F496*T496 = factFrom 1 0 (400+96)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_496 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 496) : factorial 496/Q+1 ≠ y^2 := by
  rw [T_eq_496] at hd
  exact exclude exps496 certs496 fact_496_checked (by decide +kernel) (by decide +kernel)
    sBound496 matches496 check496 hQ hd
#print axioms exclude_496
private def F497 : Nat := 0x5dbdd40fcbc74130f3f6a2751be8da6f62bda0b2084dfc96016b89014744fbe6b73ef866b7586c0fda359064941987b5558aec77b52b26a506121488b16576afe1f79d3158997b614c4bfb1141e38ebcb7c4a33a8120298ce7a8a01779cfcf628e42934febbc2b0b2df8974356d02781053e9d09174682d37e14dc37a58d2dc9f9981837c6fc34baf682705897c78a3eb6dce6df6d5938f85556e91d539147f9c5b25c54ce014d6ddf06c8c656cea542468d90ade07d86d2ad147b1960b08be769eaa8b94261ae0e3e400020c17f7ffdd0a83dba07335f25134e2b51878dc33b6d2dfb84919fad81640a03ef7c994690fe446677cbb5ecf201d0a1b52e1d6c88d77f866ba48fdaf738e9cf3c3a2cbfb8cf2da2608743029bc646355e13612e73b3073a520b38ffb12c3fc038d46b50469a29a08ca326f21e5c9c5a27818ae089d33b7e2f4de57a6d1eeba573a1d2b29cb9358de9ac1b79e1edd16a8a28fe8698afc4f8ed5f015f02264fbaec56c940ae19a4d3f3d21e66bc62bdf0bb28f47f45e3ca152f59e4f525d73f8feb527c6e7be14a5ee7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T497 : Nat := 247009
private def S497 : Nat := 497
private def exps497 : List (Nat × Nat) := [(7, 2), (71, 2)]
private def certs497 : List (Nat × Gap) := [(1,⟨rootFrom (F497*1) (2598997534 <<< 1830) 16, 34, 483, 5, 71⟩), (71,⟨rootFrom (F497*71) (2737442810 <<< 1833) 16, 20, 349, 9, 157⟩), (7,⟨rootFrom (F497*7) (3438150567 <<< 1831) 16, 416, 461, 37, 41⟩), (497,⟨rootFrom (F497*497) (3621296452 <<< 1834) 16, 103, 439, 42, 179⟩)]
private theorem check497 : (certs497.all fun (r,w) => w.check (F497*r) S497) = true := by decide +kernel
private theorem sBound497 : T497 < (S497+1)^2 := by decide +kernel
private theorem matches497 : (certs497.map Prod.fst) = cores (exps497.map Prod.fst) := by decide +kernel
private theorem T_eq_497 : divProd 497 = T497 := by decide +kernel
private theorem fact_497_checked : F497*T497 = factorial 497 := by
  change F497*T497 = factFrom 1 0 (400+97)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_497 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 497) : factorial 497/Q+1 ≠ y^2 := by
  rw [T_eq_497] at hd
  exact exclude exps497 certs497 fact_497_checked (by decide +kernel) (by decide +kernel)
    sBound497 matches497 check497 hQ hd
#print axioms exclude_497
private def F498 : Nat := 0x2ffebd5c8640bdb76e3df0d5f8fe60367905f624bdba727f8176381aea3e9ddecb3cd14450556be37ec657c44899b2545622437560501fb0f875eadaf0b6df7b4201167961acd368bc03f65f3b0b9e3b78bebe293967ddac6834461bb0f7597ccff40e0a558246e269591c73558bc39f97f21d63760662c5bb830dd0a9a5c696aa55ba87cf3a31950560331e51fb4261140d7ae66c85c69f8c7c10382f8d409e3b78007e296552ec618c018e8d7c86532227a9d23d17f1af487ab441c2eb565c139924a6d0862b4f5b96d231e7a7586b2467e9d4365928c4fcc83f3e7ee5fa593f281d9411879b2fd8a73ff10e41e85fdcc60b85dbe9a00409d3404be5a3ce1926da8412ca4c737ed0bff9abad01c6796cd3460ef93cd69249bb3aacbad6e5273ff828ab13641aae11ee7ccd7855068362b35a946e6fe521c2c51498c2ef5a3736bab3aa78dd16d1c4896a25bd0f116eeba457deb6a2da80ea58c4689850df4652d38a8e1b9a6d8a70a89e15928122cd09e69a86500bb9b26d3c042ab0ebebade9532010b2abe63def2455adaf83be06e9b6ad700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T498 : Nat := 61505984016
private def S498 : Nat := 248004
private def exps498 : List (Nat × Nat) := [(2, 4), (3, 4), (83, 4)]
private def certs498 : List (Nat × Gap) := [(1,⟨rootFrom (F498*1) (3719360036 <<< 1825) 16, 117599, 183124, 129087, 201013⟩), (83,⟨rootFrom (F498*83) (4235622821 <<< 1828) 16, 16671, 108529, 22792, 148377⟩), (3,⟨rootFrom (F498*3) (3221060277 <<< 1826) 16, 118865, 224436, 125866, 237655⟩), (249,⟨rootFrom (F498*249) (3668156964 <<< 1829) 16, 87967, 105362, 124413, 149015⟩), (2,⟨rootFrom (F498*2) (2629984703 <<< 1826) 16, 24646, 163041, 25717, 170126⟩), (166,⟨rootFrom (F498*166) (2995037619 <<< 1829) 16, 66982, 221745, 69597, 230402⟩), (6,⟨rootFrom (F498*6) (2277633565 <<< 1827) 16, 24845, 45429, 128429, 234832⟩), (498,⟨rootFrom (F498*498) (2593778664 <<< 1830) 16, 113861, 219783, 92305, 178174⟩)]
private theorem check498 : (certs498.all fun (r,w) => w.check (F498*r) S498) = true := by decide +kernel
private theorem sBound498 : T498 < (S498+1)^2 := by decide +kernel
private theorem matches498 : (certs498.map Prod.fst) = cores (exps498.map Prod.fst) := by decide +kernel
private theorem T_eq_498 : divProd 498 = T498 := by decide +kernel
private theorem fact_498_checked : F498*T498 = factorial 498 := by
  change F498*T498 = factFrom 1 0 (400+98)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_498 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 498) : factorial 498/Q+1 ≠ y^2 := by
  rw [T_eq_498] at hd
  exact exclude exps498 certs498 fact_498_checked (by decide +kernel) (by decide +kernel)
    sBound498 matches498 check498 hQ hd
#print axioms exclude_498
theorem band_489_499 {n Q y : Nat} (lo : 489 ≤ n) (hi : n < 499) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn489 : n=489
  · subst n; exact exclude_489 hQ hd
  by_cases hn490 : n=490
  · subst n; exact exclude_490 hQ hd
  by_cases hn491 : n=491
  · subst n; exact exclude_491 hQ hd
  by_cases hn492 : n=492
  · subst n; exact exclude_492 hQ hd
  by_cases hn493 : n=493
  · subst n; exact exclude_493 hQ hd
  by_cases hn494 : n=494
  · subst n; exact exclude_494 hQ hd
  by_cases hn495 : n=495
  · subst n; exact exclude_495 hQ hd
  by_cases hn496 : n=496
  · subst n; exact exclude_496 hQ hd
  by_cases hn497 : n=497
  · subst n; exact exclude_497 hQ hd
  by_cases hn498 : n=498
  · subst n; exact exclude_498 hQ hd
  omega
end KihelFarey
