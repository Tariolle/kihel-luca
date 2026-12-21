module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private noncomputable def F489 : Nat := 0x81febd98c117e543ae1695592c6c9f86c66109c66acb20afa2a7fc52d8c73584bbaca5d1018f4fb121415abf207efae86613fc7a7ddbe7d380215ee1a616fa1175324ba1f5bb4f0f5cd2e44df0c8b9bb22e22b02e94971428c3c321980b85b6a172ff4ce73de952d76a0843aa86fe6e96de92c48a1014a011129a6976b036433ba17014e74a0dfbb6e04971bca6bc53cab32a8935f830ce33a19f0e28c4451cba945ae6339cd2a64c67277d1f25c605800bf81259692ebe86439abe67adf5cc30d71613ba8c7b15c802f5d09c15df08e853e8c054d25817ab70ab703c1c16236d852ec40f1c43ebf2740dfc1418bd8dfca1fba6e002f69af6168a3cdbd42aae901fc3fb5e21ebb34be1998044e5793040af7f5c6a1d4edc16c4e8fcbeeff055f7e9f4527be6fdf18e9f89ea48a3201e7a4e79bf3e4caa363bb4eafec1a940a6f5950a53b069235f7aee9b50d1fe162a7dd5afac09f83126e1bbd8311fd60d9497848689744f37b4b015c6e8b256022ce9c63237096e3e06ffc2061502f99dc24cd74cfbe3d5e25c4548057908000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T489 : Nat := 239121
private noncomputable def S489 : Nat := 489
private noncomputable def exps489 : List (Nat × Nat) := [(3, 2), (163, 2)]
private noncomputable def certs489 : List (Nat × Gap) := [(1,⟨rootShift (F489*1) 0x59cffc1a7864c450d26169fccd6483 1826 4, 289, 474, 25, 41⟩), (163,⟨rootShift (F489*163) 0xe11be126f918bd9baa816e600d6d47 1830 4, 10, 363, 7, 254⟩), (3,⟨rootShift (F489*3) 0xcf69b6e342a428d283cf0cc6588279 1827 4, 197, 366, 204, 379⟩), (489,⟨rootShift (F489*489) 0x81f778c42101b0ebf29d3be9aff52d 1830 4, 9, 143, 26, 413⟩)]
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
private noncomputable def F490 : Nat := 0x127654a23f874c896055e807e814f14b00c35f8f70ea1d82875d290ec20fa039a5b1305b584625aade816307d5bac0b8d36b1ccaad85a4bda14661b77ec4be36413bfef4e4d401ad10535f96fd3406521d33741c282db521af9ef602d3dea1a258e670cb5db02e0ea4eb662ac66b002216e26e039c5d90bc82539213a62b78b8a20b08323e25ed7ace898e86b1a2a3717da195590bf9c5380d207a9a61a1c54334ff9ec6615f95f95b05b1af74da2a1a8fe69618b5c720a44916dda67173bef9f38a90c288974361df0dd96f7c0d74ece58573fd87d2206a30da65e6afa08d5022e5a25dc071a22ce35a22a374896282d4f06490083ec0f758fcd9843043361fdc1cd0d124bf24f2338a2819ae7882d4c3187b1720e4999083a1b932413db12b2ad6bc88b32918f4e49e5fb985a8fedafcb83d90002650526b6a0a71a3832dc2214401c4f38dfa17932ed2643193056490e703e0eaed738a9a29c2354d65c14ae6ae80c1b16f9fddf05a9036579204ebc9659344c4baa5c57fbbf140e99a5b69918e9092c329c324f57400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T490 : Nat := 13841287201000000
private noncomputable def S490 : Nat := 117649000
private noncomputable def exps490 : List (Nat × Nat) := [(2, 6), (5, 6), (7, 12)]
private noncomputable def certs490 : List (Nat × Gap) := [(1,⟨rootShift (F490*1) 0x7728c70583914fa7e7d9c5a71cefd9 1813 4, 85744039, 96954652, 26283983, 29720485⟩), (7,⟨rootShift (F490*7) 0x5a1371ba5751b5585a5192c2afd80a 1814 4, 50024506, 111505325, 40455703, 90176329⟩), (5,⟨rootShift (F490*5) 0x6a944d693a5d8c86f3ce406dac1db3 1814 4, 31457711, 68117935, 34727001, 75197194⟩), (35,⟨rootShift (F490*35) 0x5090fe7341be8707142ea88ad0f6a1 1815 4, 12166795, 13043183, 105963032, 113595669⟩), (2,⟨rootShift (F490*2) 0x5442228de873db4d9648a8999646df 1813 4, 47730775, 91876983, 29926297, 57605138⟩), (14,⟨rootShift (F490*14) 0x7f62fa928ac9aab2943b4694bcdf60 1815 4, 89544032, 92753351, 98083351, 101598725⟩), (10,⟨rootShift (F490*10) 0x4b5cea4d04f631ee8c802d9b1e9332 1814 4, 28297349, 91582849, 21361502, 69135353⟩), (70,⟨rootShift (F490*70) 0x71f0256ae8abb35a3b72c9738f17f7 1816 4, 32401732, 32787501, 112308657, 113645783⟩)]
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
private noncomputable def F491 : Nat := 0x38bdd32778d5c15ff57f7bbc5fe3e7cdd70988190c140a94b9af91461b46d86a2eaf8ff0386e363493051448b5f0156185386839ecbec3c1524231110a972c2df26e43659aa46fc4f26c62cf1f1d618c91d719d683423b67a7526950b867343ef804edf935e3599128a8eeee99f757fd6354ef1c0bc2d837bbd9d10ee95ee430f047664342e3f7ee056a7a00f5355398a1780728ee93d5111decb801a67ab914bc5b6a97011c250667cb5e7bf33ce488ee4c8df7b99ff3e2d227ffa88ac7102b5ae77246a20d927a8c3e4a44095542d2a3a42f0fd0d8df6a518f93f68476371377e1e4f0912cfa8fa0d1aa0d3473db465eb25d0972c526b939ea5afdc553bec59513b20935c12e3169d3a749e7e82f4bac54a7ba26cd97dde496bbdaa7a137c7fafd812ddb7c5ff1ef0e6fb2eeb9688c49435538e5dbc9a02d247009cb743826409c6b8d67eaa15e923eb37f4306ac48a0d9acbe1222cdc471a3313bf5fd07e94cae66b28d8b06a0dc76bd1d0211133bbf9f9cde2d3250cd96c2f1107d1a52597067acd4875d97b9eaef057161ce1e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T491 : Nat := 491
private noncomputable def S491 : Nat := 22
private noncomputable def exps491 : List (Nat × Nat) := [(491, 1)]
private noncomputable def certs491 : List (Nat × Gap) := [(1,⟨rootShift (F491*1) 0x87f0d2754c4bbfa0bc8d559a7881d7 1839 4, 5, 8, 12, 19⟩), (491,⟨rootShift (F491*491) 0x188a280df46d28de7fb77fd4d54f8bf 1844 4, 9, 16, 4, 7⟩)]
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
private noncomputable def F492 : Nat := 0x4269159e345cc83ac4d6030dd49b04cef9c461f0e89796ddd7e80110e9659a331dca94849f7f98b912383db3972fd4d81c12525a4a3e7b1e47b21663714b4289f1cd4b3a6cdcb0f014e0cb52ab9d072b95eb4d8e163f893cf265bf8a63915ded9e5cd3d68b437124b83a4dd467ebd09560865e05e2c556d9236b00f124cf3197d55aa676a8ed0c7256de30fa3a50b4e04182eb22d36b4892f22eaf6f341c7f3c3170ebb3a06e29c73bc37fc2709a43e53a14cc6479abfd9ed9bb1a05aa9663cbb1ae6fec39fbef766e586645c8af7c2eebfa3be979b8d786cb1678813f0b8de6904fd3b7e1e2a4b4bb52c3f9adbc2037d5d80bb85b70023cb852ba1a2c683a94e7c24cb653668df5b6413df1b32bef483ead7ad1aae273dabda240553b6bd0f0ce16fa0d6c9645005e63b4b2706ebb036ae733af30feaf346129881d8e4bb0910f97cec385356fd8d21e9016a827096f7e1f44f7367d8baf81ed8ed2fb8609b264c7b729af3eb0668702ad2073dad5b0b2e100ec82a3b00894af8d32dcfa39261963810319452577b65a2e1140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T492 : Nat := 14183735261958144
private noncomputable def S492 : Nat := 119095488
private noncomputable def exps492 : List (Nat × Nat) := [(2, 12), (3, 6), (41, 6)]
private noncomputable def certs492 : List (Nat × Gap) := [(1,⟨rootShift (F492*1) 0x7da7d13504409cdac02273f90e7aa6 1822 4, 17087530, 25980573, 64737027, 98428799⟩), (41,⟨rootShift (F492*41) 0x4e7f137b9dbeecf52e08abe0d3ab97 1824 4, 72428020, 83051499, 41701939, 47818628⟩), (3,⟨rootShift (F492*3) 0x488c1911d6c015143b699dbde9a7ac 1822 4, 57585248, 57907265, 69095073, 69481453⟩), (123,⟨rootShift (F492*123) 0x5aa3cb920b207144529c36188f22a0 1825 4, 55913920, 67863147, 49186563, 59698103⟩), (2,⟨rootShift (F492*2) 0x58da14e98f7f23dccc505459957a7d 1822 4, 3496419, 109435147, 943807, 29540412⟩), (82,⟨rootShift (F492*82) 0x6f02baaa87c6efb41f16954ce5c986 1825 4, 17047096, 26916349, 68135325, 107581619⟩), (6,⟨rootShift (F492*6) 0x6698e9ab6f42c35422ac7bd1a511af 1823 4, 20601797, 26404856, 75494143, 96759131⟩), (246,⟨rootShift (F492*246) 0x40178f99517b59e18395c42c66ce02 1825 4, 89953192, 118185841, 52487577, 68961293⟩)]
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
private noncomputable def F493 : Nat := 0x6c9b9117320dea523a9153d794fa41e1be0a513b6e5d3db26ebe6720e001c940ca832bf8c63c4cfea4bbebbbe3517c65bc99c4d60335ac8c796edfe1786ef034bbb0cc056c6311af0863fc939a612fda3ef89cce877db1b8cb6c6732450d2291186016b891fe6f6c0d614648af83c38b086cc90ecb2f63d87082b1ea1db32bcd5906329849fd317e7eed24ac3c29cfc2182dfe94b32bd297e940fc14bfc4227871c79c67163cf445beccea5bf7e5957754640a61dd7356a3716d8ce9799946256b4bb44c892f2799d5fe9863cd17e90829669e2300bf6f98057a18eeca715d4405bf8f561a6bd86bcab98ea6fcb6f9bcda0b427401fbb745a30ca7e2716e8ceab93b3957bf0b7127c82acf17944d49b753beb1a0892f58dbfd7f0e4d41b76e7a39fb1e3ea9bc5e0a3439ce83b9600393da7a870a7b25d5af17d57e34e3cff00ceaf907fd4a7333c95763851f09912555a0fddb01fa10861b3ae814339f2c79a23eca47ab9f4c395e665fde154ae0709220c953212ea3b9510aee2c11be417b2c3f8884f5eba2c7531b437c31ec388e2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T493 : Nat := 243049
private noncomputable def S493 : Nat := 493
private noncomputable def exps493 : List (Nat × Nat) := [(17, 2), (29, 2)]
private noncomputable def certs493 : List (Nat × Gap) := [(1,⟨rootShift (F493*1) 0x1890899b67411e857c87d59d704e520 1844 4, 223, 346, 194, 301⟩), (29,⟨rootShift (F493*29) 0x123f02273d471cf64d277a537444d7d 1846 4, 242, 455, 25, 47⟩), (17,⟨rootShift (F493*17) 0x17d4c70b7f9c3449eda658544b5be3a 1846 4, 313, 368, 387, 455⟩), (493,⟨rootShift (F493*493) 0x11b38b350dbfaab53b6d6d3289388f4 1848 4, 272, 469, 29, 50⟩)]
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
private noncomputable def F494 : Nat := 0x380e0d44decb35e6d91f707d254f4c1c6b7b4f96007cd9037e53c7479c5b76f34d36bbf988d85e44de24ea87291c8a65c8eaf64f90df451c3ce46e86e3923b3ae870f23a54729f1b43b3fedc147d065f17e4a8f82bd83503bf77050881a12d5fe72b1dfa26e133fb60bb2478211f63189ca1ad101c4d26e872dfd4759ad9cdeb3a8f09a2795acc1465b0050c982ece39b5f311b938838ac9f5f510d217ec0ded57c66f91b3d6e0633503af4fe42b55ae25e765fc62c6fb7d72bf0ab58a30f61dc18881ebdcdf96ebe481b6ea45e742cbe12987770f1aa1af435f287bc8c25639234be4d94f06dba29e19b8c7744a6fa0a409ef71cbf767c1e6e2a1bc18f271becacf7fa4b163717cdc2b16e1fc7507589bf6b664efcd08385f9954c51db5ebe659b401a40dc426fad3fe0dc383c8d821ed5ee8c47222b376d6f01db503afee4785cd88b06dd7ffc5529206c5fe2eb74e1db70f11791189e57f9d290fabf813484c19424cef627b0ccbead0c2f3ce31b6bcf98935a59460c47334f313e02c78b1a09c3cf9a2358e6f69a31d5737cabb78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T494 : Nat := 59553569296
private noncomputable def S494 : Nat := 244036
private noncomputable def exps494 : List (Nat × Nat) := [(2, 4), (13, 4), (19, 4)]
private noncomputable def certs494 : List (Nat × Gap) := [(1,⟨rootShift (F494*1) 0x88c54f605efb10a4ca9f1e4f99a00f 1839 4, 118717, 175614, 60094, 88895⟩), (19,⟨rootShift (F494*19) 0xfb04d57332a258395a44072587da9b 1842 4, 38779, 68816, 111178, 197293⟩), (13,⟨rootShift (F494*13) 0x97bbc7a93f90a67cf3105ec29c44fe 1841 4, 17346, 30187, 132823, 231150⟩), (247,⟨rootShift (F494*247) 0x1167afe8583409309af04551df15cb7 1843 4, 49420, 78779, 113919, 181595⟩), (2,⟨rootShift (F494*2) 0xc16c4c46df9e081eba526c934eeae2 1840 4, 179054, 233937, 71373, 93250⟩), (38,⟨rootShift (F494*38) 0xb17f4576562e364aed922c95d826a1 1842 4, 18433, 172634, 21284, 199335⟩), (26,⟨rootShift (F494*26) 0xd695667fab3c4f4af2396e1ed513a2 1842 4, 149538, 175175, 187481, 219623⟩), (494,⟨rootShift (F494*494) 0x189d4b0df539765705ded3f8a158587 1844 4, 36445, 105443, 55632, 160955⟩)]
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
private noncomputable def F495 : Nat := 0x1cc1a6b4a56ef956f7bb578a24a700a2ffed11acc9676bf04b9403b6d7eb6633c477fd91ca8e0a415bfea94539b9365d2800b897b42435bf536ff487385dd0a5f659650e052031582a1e12aa4f8367c8254e53d5778bcce9bfca31dd0a43edf66bdbc526cb8973659e991fdde699dd6735da6134d3ed50da032073e0738d058d08520ae9bbaaf75c67db71a2eb7cd395a4373efeacf658d5cb51e8418404554792262176f6ed408fa3170a664ffb2a7e59f4a85f31a813c033f4ad3614a021aab37adc08214dd43392018f7bc646801986529918ff87909b5abc865fb500b9c6187accfb45136c6645c5c3a2f8a12ed128bc3778ca9076e976ec2cee955c4815f485419599159375596ab264173db86b0fad5314b486f9e1f3d00645bf0e38f5323bcfaa8ca14be67d18ea8a52a668f543fb71ab020f1b19211a6ec8c164919ae31e5d8b877f75fd681fdcfdfd209abb579d6235d05ad80addaeea1f9c1d9825a341956dd321824c8bf45cb7f17dd9f216a0d505a2c7d97c50ec4db4d157bb6b958bcf4b613ef85eb05327e5e8f080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T495 : Nat := 14710627334390625
private noncomputable def S495 : Nat := 121287375
private noncomputable def exps495 : List (Nat × Nat) := [(3, 12), (5, 6), (11, 6)]
private noncomputable def certs495 : List (Nat × Gap) := [(1,⟨rootShift (F495*1) 0xbef49ff5664ca4593b9d3b2875a71f 1835 4, 79269292, 97927435, 85028023, 105041637⟩), (11,⟨rootShift (F495*11) 0xe64d136b574572fbd4f2e6a8336d57 1837 4, 39684607, 58629196, 67245380, 99346897⟩), (5,⟨rootShift (F495*5) 0xaacbbcd86913484fff074aa44950f5 1836 4, 49810511, 89610804, 28541264, 51346705⟩), (55,⟨rootShift (F495*55) 0xcdfccfceb7f5e164b566f289e1d5e4 1838 4, 311323, 32204462, 918553, 95018695⟩), (3,⟨rootShift (F495*3) 0xdc7f1a45406aa7ab7c6c3495d7f9be 1836 4, 5352212, 30710911, 19960539, 114533269⟩), (33,⟨rootShift (F495*33) 0x84f6e234b04dcc1795a0949ae1624f 1837 4, 71397153, 121190543, 5333291, 9052804⟩), (15,⟨rootShift (F495*15) 0xc537d2ccafccbc4cca7fc8910d3b92 1837 4, 27455471, 79047850, 24790922, 71376269⟩), (165,⟨rootShift (F495*165) 0xedda9b2a65f6ed0fd188ec84a28fa6 1839 4, 104429435, 107124774, 20611739, 21143731⟩)]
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
private noncomputable def F496 : Nat := 0x6aa655ca8d2b66e81351d5edd03d73042155fd7c180fde8dd9282fad6252f3a8fc61ac160c9a083877b5f7735a216495fabf67d5ac0122c7d3216136f8279c1bae05b17d5cc499da6818172919bfb929246f3de3637504347302ca93ea31e471163e61c956ec935b43f242f7a3d113b1539225f5eddc72a45f0d0a4570fcd7b60f4032218952c0bd0905ff1655f3aa846d6d60463918e92bfb27a222f1f04521ac4ea99b68344e5dc439c1ddb7384ca5026e8f510334a78830c4206b824551bd358e993c5ca2a2257a6f5d7fba056d6d3ecb9e8cddbd26fc3e7e736e00f8ff9b0a363ad52a75e33b739faf0718312ce7f608e26c0afa06980fed4d66c81023220dfbabff2536430e7d6d43a915df5b1bb5941156c9295f3f09bd067fdad6ac1d657f7e02cd98ebd93db96668614d28b261c3d627c1494bd5facd8531b680716f9c745b60919c9409cccf06a656b6f10da6f24747a6fd07e02ff13e89c2a5c75c54da1b538f3f5a6fdd40f4a633d9183000bd6489557e95756f6ed99c1f7c8e595ff269b042714cf4f064a932d53b5a68b8e08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T496 : Nat := 30019840638976
private noncomputable def S496 : Nat := 5479036
private noncomputable def exps496 : List (Nat × Nat) := [(2, 20), (31, 5)]
private noncomputable def certs496 : List (Nat × Gap) := [(1,⟨rootShift (F496*1) 0x18c9ffcf21ae039965a812a3f5644f3 1844 4, 2274518, 4634687, 529679, 1079304⟩), (31,⟨rootShift (F496*31) 0x11cf19b7271f150fe0a41bd6c2cb97c 1846 4, 853791, 1126333, 3519229, 4642616⟩), (2,⟨rootShift (F496*2) 0x11874c92384e25376c7b671f109db9a 1844 4, 2489541, 4634201, 2682002, 4992461⟩), (62,⟨rootShift (F496*62) 0x192f8aac3124f132ce6500e4bef745c 1847 4, 1861461, 5091067, 1105192, 3022683⟩)]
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
private noncomputable def F497 : Nat := 0x5dbdd40fcbc74130f3f6a2751be8da6f62bda0b2084dfc96016b89014744fbe6b73ef866b7586c0fda359064941987b5558aec77b52b26a506121488b16576afe1f79d3158997b614c4bfb1141e38ebcb7c4a33a8120298ce7a8a01779cfcf628e42934febbc2b0b2df8974356d02781053e9d09174682d37e14dc37a58d2dc9f9981837c6fc34baf682705897c78a3eb6dce6df6d5938f85556e91d539147f9c5b25c54ce014d6ddf06c8c656cea542468d90ade07d86d2ad147b1960b08be769eaa8b94261ae0e3e400020c17f7ffdd0a83dba07335f25134e2b51878dc33b6d2dfb84919fad81640a03ef7c994690fe446677cbb5ecf201d0a1b52e1d6c88d77f866ba48fdaf738e9cf3c3a2cbfb8cf2da2608743029bc646355e13612e73b3073a520b38ffb12c3fc038d46b50469a29a08ca326f21e5c9c5a27818ae089d33b7e2f4de57a6d1eeba573a1d2b29cb9358de9ac1b79e1edd16a8a28fe8698afc4f8ed5f015f02264fbaec56c940ae19a4d3f3d21e66bc62bdf0bb28f47f45e3ca152f59e4f525d73f8feb527c6e7be14a5ee7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T497 : Nat := 247009
private noncomputable def S497 : Nat := 497
private noncomputable def exps497 : List (Nat × Nat) := [(7, 2), (71, 2)]
private noncomputable def certs497 : List (Nat × Gap) := [(1,⟨rootShift (F497*1) 0x34e1aba2053e4f4fed076f23749ff3a 1862 4, 34, 483, 5, 71⟩), (71,⟨rootShift (F497*71) 0x323501d67f77e45a0613186a1c12778 1865 4, 20, 349, 9, 157⟩), (7,⟨rootShift (F497*7) 0x27f98456b441bfcd149db7c13709814 1863 4, 416, 461, 37, 41⟩), (497,⟨rootShift (F497*497) 0x25f3f5cdb633dad672d9129201297d0 1866 4, 103, 439, 42, 179⟩)]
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
private noncomputable def F498 : Nat := 0x2ffebd5c8640bdb76e3df0d5f8fe60367905f624bdba727f8176381aea3e9ddecb3cd14450556be37ec657c44899b2545622437560501fb0f875eadaf0b6df7b4201167961acd368bc03f65f3b0b9e3b78bebe293967ddac6834461bb0f7597ccff40e0a558246e269591c73558bc39f97f21d63760662c5bb830dd0a9a5c696aa55ba87cf3a31950560331e51fb4261140d7ae66c85c69f8c7c10382f8d409e3b78007e296552ec618c018e8d7c86532227a9d23d17f1af487ab441c2eb565c139924a6d0862b4f5b96d231e7a7586b2467e9d4365928c4fcc83f3e7ee5fa593f281d9411879b2fd8a73ff10e41e85fdcc60b85dbe9a00409d3404be5a3ce1926da8412ca4c737ed0bff9abad01c6796cd3460ef93cd69249bb3aacbad6e5273ff828ab13641aae11ee7ccd7855068362b35a946e6fe521c2c51498c2ef5a3736bab3aa78dd16d1c4896a25bd0f116eeba457deb6a2da80ea58c4689850df4652d38a8e1b9a6d8a70a89e15928122cd09e69a86500bb9b26d3c042ab0ebebade9532010b2abe63def2455adaf83be06e9b6ad700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T498 : Nat := 61505984016
private noncomputable def S498 : Nat := 248004
private noncomputable def exps498 : List (Nat × Nat) := [(2, 4), (3, 4), (83, 4)]
private noncomputable def certs498 : List (Nat × Gap) := [(1,⟨rootShift (F498*1) 0x1279e55e4af4fa7748668f452f5562b 1857 4, 117599, 183124, 129087, 201013⟩), (83,⟨rootShift (F498*83) 0x2072c6c86bc57d7cca8bc0f0a5771b6 1860 4, 16671, 108529, 22792, 148377⟩), (3,⟨rootShift (F498*3) 0x15559d094ba3e0f6b02dc368adc1069 1858 4, 118865, 224436, 125866, 237655⟩), (249,⟨rootShift (F498*249) 0x2577d6dbd322fc2a2620b96c855af34 1861 4, 87967, 105362, 124413, 149015⟩), (2,⟨rootShift (F498*2) 0x1a2115416b0461d104612d16eb12a2f 1858 4, 24646, 163041, 25717, 170126⟩), (166,⟨rootShift (F498*166) 0x2de38e54b11bf9501cd52829fb464d3 1861 4, 66982, 221745, 69597, 230402⟩), (6,⟨rootShift (F498*6) 0x3c57c68a7e43da8500bba191510cb36 1859 4, 24845, 45429, 128429, 234832⟩), (498,⟨rootShift (F498*498) 0x34fce8c248373952a98395fe70bd1e5 1862 4, 113861, 219783, 92305, 178174⟩)]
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

private noncomputable def F499 : Nat := 0x2af4ffbcc525f8956b48082e23b386340078ba5a84e897dd41c47bc4089cbd8b1a102f8f5fdce95c271de32c9ff1762b1b56faca386597ece82723c909159e65fbc4328c222559b6eaa0ed9fe6b77afb33c6dd144c48ffb0dfec49fe57f2a90d0ad18fe3b8be8764d4cdbe91dcee6ff914068bb4d59bd099429eb860fed4be12e8380ac546e26a2058fe37d98f1eddacff2251f5310a840b12869e685b8769e2182a31958b9a419ef93c9861497c0059eae6d37309b87a225624d9fabde39f4f0d92630fb82db3a314f466d78aa70577c21e695b13888ec027144b11e9f0c8209ff8f2f83060c3b87b09d3a4bd77de13bd7a9594ab474cacd1f38f176966e2c7f83e6a3eb55c6ab3319a48749baed4ba2e52daa129383da63b4bdc254f518b8ec56955800e3dfd4e0ac251865c073da0655507edb38386d34db046793510833c478458f5db952851b338e46d5ba2d58a3825076a8ddd4e9fe31c9c00e5b07c662e68b500c73e1fca599efa13b1784e738aef446f0d31cf9012f347a7a827950c7f1d59a5871489840c637d423e619fdf78434c89df6c677000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T499 : Nat := 499
private noncomputable def S499 : Nat := 22
private noncomputable def exps499 : List (Nat × Nat) := [(499, 1)]
private noncomputable def certs499 : List (Nat × Gap) := [(1,⟨rootShift (F499*1) 0x4e1e49b4f59fa11efc7a9e442cbb383 1875 4, 15, 19, 4, 5⟩), (499,⟨rootShift (F499*499) 0x6fe7e1d7d22039fd22e86b22cb9dd39 1880 4, 10, 17, 13, 22⟩)]
private theorem check499 : (certs499.all fun (r,w) => w.check (F499*r) S499) = true := by decide +kernel
private theorem sBound499 : T499 < (S499+1)^2 := by decide +kernel
private theorem matches499 : (certs499.map Prod.fst) = cores (exps499.map Prod.fst) := by decide +kernel
private theorem T_eq_499 : divProd 499 = T499 := by decide +kernel
private theorem fact_499_checked : F499*T499 = factorial 499 := by
  change F499*T499 = factFrom 1 0 (400+99)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_499 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 499) : factorial 499/Q+1 ≠ y^2 := by
  rw [T_eq_499] at hd
  exact exclude exps499 certs499 fact_499_checked (by decide +kernel) (by decide +kernel)
    sBound499 matches499 check499 hQ hd
private noncomputable def F500 : Nat := 0x2f23254523be06ea13144e9f8190bde3ffc935e05a981fba815b07cd85de302498a2463bb8e3b1af3140b555c6ae0a578f9afa3b6ffc02a64c33f5108a8f0ea5655321823fcfeb739d7e5f39b6155d39beb3922cff8a095de1a4aa8b4ed0e3c1910bd1fc952e3ed7f7beae04da8fe3886a0f3535742faa351bc30e07f41d37373540f0660cbe8d8f338a9cda2bae73cc67605e061c1580d4afd4855198a1f91a3f1dd7419dd3018b1b562abd5928dc52e132b7dac9d0b8751f2b29e48f0f15322ce71382e898fa5dd55534427ab90f81fa77d4594b43dc6a8879763d1d91d2ae3a65782fa0620830944615f25b833b74c7e9c5f87fcef473644ad1e49daf4039da3171d69f279f00fe4106d8685f1eede611fd5abaa88022294a1e1451aa7cc821ecd7ae0df39fbc557a5b0d5338ecdf63e4d5c6846e036f3717b488f19e0f7247fc266f4c3651334c1ff6e9b17f3b67e90daa0d298cf562b70044a65744cb6586d897a21a2765d5d08176f043509c831dcd84545b0c2c5725eb078c1640d9117bcddcbcc4e717e50c690adc16a8d728b5a9d5024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T500 : Nat := 15625000000000000
private noncomputable def S500 : Nat := 125000000
private noncomputable def exps500 : List (Nat × Nat) := [(2, 12), (5, 18)]
private noncomputable def certs500 : List (Nat × Gap) := [(1,⟨rootShift (F500*1) 0x12a4bd0f739ec6984c558c26d494c5d 1857 4, 93708944, 104731951, 83840607, 93702799⟩), (5,⟨rootShift (F500*5) 0x10acddfa9a890a981902c14fe9369a7 1858 4, 5633117, 26206610, 24161975, 112407297⟩), (2,⟨rootShift (F500*2) 0x1a5dabea12eda794ff52e0cfeccadf8 1858 4, 27590954, 116109643, 3571321, 15029013⟩), (10,⟨rootShift (F500*10) 0x2f2a2df48264226fdee30428ae68a15 1859 4, 1491879, 6531686, 28135502, 123181749⟩)]
private theorem check500 : (certs500.all fun (r,w) => w.check (F500*r) S500) = true := by decide +kernel
private theorem sBound500 : T500 < (S500+1)^2 := by decide +kernel
private theorem matches500 : (certs500.map Prod.fst) = cores (exps500.map Prod.fst) := by decide +kernel
private theorem T_eq_500 : divProd 500 = T500 := by decide +kernel
private theorem fact_500_checked : F500*T500 = factorial 500 := by
  change F500*T500 = factFrom 1 0 (500+0)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_500 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 500) : factorial 500/Q+1 ≠ y^2 := by
  rw [T_eq_500] at hd
  exact exclude exps500 certs500 fact_500_checked (by decide +kernel) (by decide +kernel)
    sBound500 matches500 check500 hQ hd
private noncomputable def F501 : Nat := 0x5390c563aaba4e23c143abb29a49fbe9540c11ac2d64a13af1b846d536ca241bf8cf2eea458af16d416574449510f088f35f57faff6313e5657f6ddc94bae8eb534f253cc9fe6c6060246956f4e232f393b57b4f2cc45477f5a5ca9bbd5ef5cf458c792e8bd5d5b5779e21f2401b7ee2d2825ab67f3007762640a08fc926af2b4fbbe70739b1a1da0e76442aceffd21f50499b3407274a7f06401cfc350e4c532838d9dcd6c01c71dcd0b22b6f539421e3a6c3c91686cbee262837155f2d58d2725c9a5e1bc1b81c95c50de7d99cd8f3b93fdefabf034d5458cbe466254b730bcb2086f677367d81de8d374d084e716d0f4c1040c974d52a8a056b38db5b4cea8c2f63c66d7825f424bfbb5e6f13f3af42c90cee51437fa8202427c2bc4df82a062d8209de6366762e3d41320312b7617fe3028b9abf021a9f99cfbc9a30a0205a5b86f5138d2fabe6486407cd8f43cbe24818ed0e25059f08710d463f9673e9cf5fe39f8ed57983f5ed5581f3564a7f71716ffe114ef963f7c550ab74fbf24ee177a278cccda4e710a8a93bf8b28ef30ca4322f9ff9261f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T501 : Nat := 251001
private noncomputable def S501 : Nat := 501
private noncomputable def exps501 : List (Nat × Nat) := [(3, 2), (167, 2)]
private noncomputable def certs501 : List (Nat × Gap) := [(1,⟨rootShift (F501*1) 0x70048409a1e3dcd828c830e02d77857 1880 4, 46, 453, 13, 128⟩), (167,⟨rootShift (F501*167) 0x4558717c805cd3a560fb379077b6512 1883 4, 59, 302, 76, 389⟩), (3,⟨rootShift (F501*3) 0x40ac64e3c31287e69fe3a437eb03e45 1880 4, 362, 499, 37, 51⟩), (501,⟨rootShift (F501*501) 0x5012c17eecd992c062f3ebc58de3f21 1884 4, 366, 451, 211, 260⟩)]
private theorem check501 : (certs501.all fun (r,w) => w.check (F501*r) S501) = true := by decide +kernel
private theorem sBound501 : T501 < (S501+1)^2 := by decide +kernel
private theorem matches501 : (certs501.map Prod.fst) = cores (exps501.map Prod.fst) := by decide +kernel
private theorem T_eq_501 : divProd 501 = T501 := by decide +kernel
private theorem fact_501_checked : F501*T501 = factorial 501 := by
  change F501*T501 = factFrom 1 0 (500+1)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_501 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 501) : factorial 501/Q+1 ≠ y^2 := by
  rw [T_eq_501] at hd
  exact exclude exps501 certs501 fact_501_checked (by decide +kernel) (by decide +kernel)
    sBound501 matches501 check501 hQ hd
private noncomputable def F502 : Nat := 0xa336ec241f73b5218f2a87c8db4fa0cca2b0eb461a985075372cb734e0a597da56898c81871cf22c09ae8dca32843c135af8dec8a2d31e984142b261932ed218f5e00dbf6475011685676f685fa40929109cd69a32e453b6212ecd7ffa28cf7d44f3917d2d08819e708a248f81fec123542d231f5c60e189989ed7d03a21bda1739c0c59ae0950da63a916df69628025d53d90482c5aaab5c9ed5446fa0a1a7ca3d7058beb55207b10e49b6229278e923ae5fd9c3737ecd11c5ed828b8536b52eb39655546c01a31b1e60fff8d950e1a499d9c725fbd28139a694de05f632a5d147c3075f32d5b64322622e7894908d0a0b12a69ea7db092aa0e44daf1842d2e8660b9cde77211e3b92771285207969578189632b35e3e0180421719a21d4ffd8970c47e97f7245182fe22f25e09bda11ad97b6e788a600b2ca65f55417ae98b7e0ed51c0881e598c6c8658e5b13ae886ef7d0d3c3ec521cca30d64fa71361d5151886790fe96b2173aa37561f97201d1bcc6dd0565c0cc317d6ed2b986972929c40886b359a065b882706eb619a0e166eccc4b48b2c0d9d65e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T502 : Nat := 252004
private noncomputable def S502 : Nat := 502
private noncomputable def exps502 : List (Nat × Nat) := [(2, 2), (251, 2)]
private noncomputable def certs502 : List (Nat × Gap) := [(1,⟨rootShift (F502*1) 0x50273417949b4242c332e89d1a8a21a 1884 4, 288, 371, 347, 447⟩), (251,⟨rootShift (F502*251) 0x50f291faca87b3fc4ab8b13d3cbbaf4 1888 4, 16, 475, 3, 89⟩), (2,⟨rootShift (F502*2) 0x715a892df1db3c5628e90304ca18f66 1885 4, 62, 457, 27, 199⟩), (502,⟨rootShift (F502*502) 0x727a23ce9207036af50bf29668b7767 1889 4, 7, 8, 435, 497⟩)]
private theorem check502 : (certs502.all fun (r,w) => w.check (F502*r) S502) = true := by decide +kernel
private theorem sBound502 : T502 < (S502+1)^2 := by decide +kernel
private theorem matches502 : (certs502.map Prod.fst) = cores (exps502.map Prod.fst) := by decide +kernel
private theorem T_eq_502 : divProd 502 = T502 := by decide +kernel
private theorem fact_502_checked : F502*T502 = factorial 502 := by
  change F502*T502 = factFrom 1 0 (500+2)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_502 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 502) : factorial 502/Q+1 ≠ y^2 := by
  rw [T_eq_502] at hd
  exact exclude exps502 certs502 fact_502_checked (by decide +kernel) (by decide +kernel)
    sBound502 matches502 check502 hQ hd
private noncomputable def F503 : Nat := 0x2739add1f1701096bbf676689156fbd2d614795715d9bd8c1f9dd6daad024405e8dea81ccc1f00a27de6ab93095280291dd3c218a383b18112e51dbb4bbd975da02d5405d08e4f9e2fd91b0a0b463df496be5562487d982f4c2b0dc2c2f8a957a8df7265df9fe498ba276f27de3b9fde33d5a60a2435478c0fc622b94acc86612a770f86d87fbca6b0460ddf7ac57c70b7a6beea1c6add3956f2b1ca5bcd081c16e727d4ffb372219b9014e8e00881f75c38308a78544881c46bba3e8f468a51ca4887feb5d4207b93f35cb5c88083c6e8d3a92e8bcac77ef012d1478da4a6d9253195ac84cc95500d3e62d0f9a225a695b27c03baeb2b7ccb6f1463c75da654c7ab047f8060cdd524ca3ee5b2f0d35c558016aed8d404f25fd94229b8d23fee9c7532353599150237f58019940222cb152226f64d67af73877fcef6cf0fe05b3670640eeffa69d40ebbfeca2d9af3a8c97d3e37b8bcce3eebc6ab2d5e14fc39d40528275dc736af66da77330a7113a786e38a1f3b1538d02dfd76f9436dcd99449dd15915fe8f89a4f1731d7731a4653baa65c12cd77b18a5110cb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T503 : Nat := 503
private noncomputable def S503 : Nat := 22
private noncomputable def exps503 : List (Nat × Nat) := [(503, 1)]
private noncomputable def certs503 : List (Nat × Gap) := [(1,⟨rootShift (F503*1) 0xa37fe7b5b5c3552f73a819badb5d14b 1893 4, 9, 13, 7, 10⟩), (503,⟨rootShift (F503*503) 0xe94866f3b558c7a1379ae774a16a855 1898 4, 6, 11, 11, 20⟩)]
private theorem check503 : (certs503.all fun (r,w) => w.check (F503*r) S503) = true := by decide +kernel
private theorem sBound503 : T503 < (S503+1)^2 := by decide +kernel
private theorem matches503 : (certs503.map Prod.fst) = cores (exps503.map Prod.fst) := by decide +kernel
private theorem T_eq_503 : divProd 503 = T503 := by decide +kernel
private theorem fact_503_checked : F503*T503 = factorial 503 := by
  change F503*T503 = factFrom 1 0 (500+3)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_503 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 503) : factorial 503/Q+1 ≠ y^2 := by
  rw [T_eq_503] at hd
  exact exclude exps503 certs503 fact_503_checked (by decide +kernel) (by decide +kernel)
    sBound503 matches503 check503 hQ hd
private noncomputable def F504 : Nat := 0xb74c52c76cb2f96b577b3e17b8262967a400700d703acbf75d7c071cbe0326fa4691565db2d1bb06983d1c4f8e3b838176c5ea75db88b49d9adf83d0139588a7317ecc428f264d315126f9b2f2dba85fd18a64ba0a7f43bcc75e93c9fe26e9ef5c3e2ebfe852e7a343af2a51a7e682449ace40ae4851560615d8d505f98773dab88e9a183d6bf41e4fdd6b76a117c405af04018000b15c542829b38ac146fb2a268aa2c6cbaf3e20642ee42a7c633f222f34d6d962cba37fb2d94e32fdb6f61c7c5b853f4da8ea5d067348c4e5c12917f5164288ab94ff27a07f7f7930c56b5a0ca417f01512f32dd043d69624995bfde5133b2d1bb390e8cb8296e5a422b2155cb9214b8b12873af787f3ba5e4cc3c5a5a959b4c00b37f4983f5b5009ca4c02c397422f48810c251343fdb041dd4358fe38f5b4b2ab97cb06c4aa1b0ddd25b08efcc7b18bc8e456a22e62e9120c6f78807d40ac9a1c25092e23ae5b75cd32f87eb3e8121710f2c747a1b663cdab3f721099d110ee7ffb093893fc8b13ef44198c9fa231954496dfc69c425320e8b919bcafae63c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T504 : Nat := 268637376395543538746286686601216
private noncomputable def S504 : Nat := 16390160963076096
private noncomputable def exps504 : List (Nat × Nat) := [(2, 36), (3, 24), (7, 12)]
private noncomputable def certs504 : List (Nat × Gap) := [(1,⟨rootShift (F504*1) 0x12e89e78c6acb39214bd84e611008f9 1848 4, 517661019737235, 10454391826431739, 311943249738229, 6299831040068018⟩), (7,⟨rootShift (F504*7) 0x1c9653fd46e491a7452486d56288995 1850 4, 480682747543159, 688781298165763, 11302949388769657, 16196254583486310⟩), (3,⟨rootShift (F504*3) 0x15d577247c82bfc00ca024201272209 1849 4, 119223409577001, 13025877211235987, 48687705139223, 5319425699118100⟩), (21,⟨rootShift (F504*21) 0x10813d1ab8dda920983d7d1bd7728d0 1850 4, 803333767106935, 13033457521082186, 722763736984601, 11726272253800911⟩), (2,⟨rootShift (F504*2) 0x1abdab4907283730487a1dbd2d77a5a 1849 4, 73721687051689, 13863731988422672, 14167070217282, 2664188414677127⟩), (14,⟨rootShift (F504*14) 0x1436d6e3e2a7e99550330501d1cbdc0 1850 4, 9233928769566845, 9534799341291827, 8976683363146853, 9269172066824694⟩), (6,⟨rootShift (F504*6) 0x1ee0b2a16f10b54a59f3580d0c027b8 1850 4, 5366548832472112, 8503300441683607, 6538200883166839, 10359783949275681⟩), (42,⟨rootShift (F504*42) 0x175763cdbff661a9d636bcb8f0d56e1 1851 4, 8073991916019927, 14828747271969949, 3350635721168044, 6153799858413565⟩)]
private theorem check504 : (certs504.all fun (r,w) => w.check (F504*r) S504) = true := by decide +kernel
private theorem sBound504 : T504 < (S504+1)^2 := by decide +kernel
private theorem matches504 : (certs504.map Prod.fst) = cores (exps504.map Prod.fst) := by decide +kernel
private theorem T_eq_504 : divProd 504 = T504 := by decide +kernel
private theorem fact_504_checked : F504*T504 = factorial 504 := by
  change F504*T504 = factFrom 1 0 (500+4)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_504 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 504) : factorial 504/Q+1 ≠ y^2 := by
  rw [T_eq_504] at hd
  exact exclude exps504 certs504 fact_504_checked (by decide +kernel) (by decide +kernel)
    sBound504 matches504 check504 hQ hd
private noncomputable def F505 : Nat := 0x4ceb429e8e4fbae3e8511975f493a5ecd27856afdafd8f9729e9554d9ae5da552827d1bd69ae89776a3e953bc0d6c51b665ae433a461f9a75353504e6836fed3351c0e082bad5ec1b6c330fbaa09890c50faa7261139539157a0a7f56136791007f7b088f1052fa63b3bbe94c0f3e0115e4351b6f5cc6842cbfc47fd1f9ea7e4662bc90377b8755788a6858052f373779580805ac38b0762d519589d6efac943e1d28f7ca8ae51069fb4703a050179a962f3f397231ecfe4bda3a914f12180a1cffa9e52c31179cdd4dd655f55ed6fe7cf8042ce9e01c679281a8216163f26cd237023df2e2bdaf931091dc01869115717b421595fc229ba778ac9ce1deee1dfe1954c4a2ecd093c67869311bb5c969c65b2a31a214d00e47912519993c1ad0d0bbdb487cd6d88840caff91f66b05ad16f7211608c3926dd1508cdf93d6bca500321f00f292f16a73383e1aea5e19c919f0208069514d646a1f526f5254e60fab696d956726de35c9caf48b2e684ee2941c72921c5d6c79101b99a4cc1128ce9765905902aa38bc076ea4376479855046c1528c5883bc688d58ea131c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T505 : Nat := 255025
private noncomputable def S505 : Nat := 505
private noncomputable def exps505 : List (Nat × Nat) := [(5, 2), (101, 2)]
private noncomputable def certs505 : List (Nat × Gap) := [(1,⟨rootShift (F505*1) 0xe9839e85b875f0c62ff588995bd3753 1898 4, 415, 476, 381, 437⟩), (101,⟨rootShift (F505*101) 0xb9e25b00a6d0dacb9ea2013f9800a89 1901 4, 51, 82, 283, 455⟩), (5,⟨rootShift (F505*5) 0xd0dc8453e3f7833819b8a5022acf19c 1899 4, 487, 504, 86, 89⟩), (505,⟨rootShift (F505*505) 0xa64287bf2ad14b70c56fc67ac0ee235 1902 4, 19, 303, 18, 287⟩)]
private theorem check505 : (certs505.all fun (r,w) => w.check (F505*r) S505) = true := by decide +kernel
private theorem sBound505 : T505 < (S505+1)^2 := by decide +kernel
private theorem matches505 : (certs505.map Prod.fst) = cores (exps505.map Prod.fst) := by decide +kernel
private theorem T_eq_505 : divProd 505 = T505 := by decide +kernel
private theorem fact_505_checked : F505*T505 = factorial 505 := by
  change F505*T505 = factFrom 1 0 (500+5)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_505 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 505) : factorial 505/Q+1 ≠ y^2 := by
  rw [T_eq_505] at hd
  exact exclude exps505 certs505 fact_505_checked (by decide +kernel) (by decide +kernel)
    sBound505 matches505 check505 hQ hd
private noncomputable def F506 : Nat := 0x26c309e4a4fb7c4b3e8ebaf0633e5c5d20b7e568785e0ef2f5f94d0d085bd627c28c91414fca1d486316d6ebea5cddb723e38eb52467df7fd9e67e06ae45c429b2b4b1236dfffea9307c88855ccfa86ff7752a85d717cf17d0a20ed5e6a2e79701f36d89a87291ba5fbcec798916e24e7cbbd88ecd073b2975cf910de7ca2af4bd67b895156dc4f6578bca84e88ddc07d3403fdf1854fe564a3552f2333e95b2ac10f90eda4441b50b2e5e60bd39ddfc7ae7f4221ecdc8d2630c4e2aa890e05ed8ccd2887bc214d886266d8b4fdcf0d0c840e5c9c90eff6b35270cd667fe970f03e09471eeb37528cee2af63ac2134f5f583344c443405b8d0270454722d9be705f9e6aeb2348ff5b8ad75f2c84b4364873588a3566add88767c103ad5287f5b2759445955f6957369a21d7197c711c61cf53a4b7d37de669df4acf0aad246688e14daea99a38cab298c59832f3df8dcbd70ae0a8ac8791517944cfd337bc2e4880804b95afdce05d98d20c2e66328008511b2d96e7640418b732f5443758bba5f95110b301ebe2551ce560e1138b5112c21b7e5e8cff5be61230a58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T506 : Nat := 65554433296
private noncomputable def S506 : Nat := 256036
private noncomputable def exps506 : List (Nat × Nat) := [(2, 4), (11, 4), (23, 4)]
private noncomputable def certs506 : List (Nat × Gap) := [(1,⟨rootShift (F506*1) 0xa479609613b38f2d23b50118e5a502a 1893 4, 66353, 77447, 178933, 208850⟩), (23,⟨rootShift (F506*23) 0x892e4ff2b3e516a6df3ee53d31ef8ee 1895 4, 71354, 256035, 17, 61⟩), (11,⟨rootShift (F506*11) 0xc65cfee50eb327ebd056bfbfcd13fd0 1895 4, 76231, 148846, 59176, 115545⟩), (253,⟨rootShift (F506*253) 0xa572473abc9962b237d640afb8b6582 1897 4, 147491, 208463, 56694, 80131⟩), (2,⟨rootShift (F506*2) 0xe899fee07357ccd5637dd5b70093f29 1894 4, 9754, 34781, 71385, 254546⟩), (46,⟨rootShift (F506*46) 0xc200cb2551fc9cfc1432310b2c9011d 1896 4, 115101, 238747, 61477, 127518⟩), (22,⟨rootShift (F506*22) 0x8c43961e7b0fe1110d5de56deaab084 1895 4, 129646, 236497, 14395, 26259⟩), (506,⟨rootShift (F506*506) 0xe9f9fea56a40707d94eeec3a5c0201e 1898 4, 17176, 26077, 162733, 247065⟩)]
private theorem check506 : (certs506.all fun (r,w) => w.check (F506*r) S506) = true := by decide +kernel
private theorem sBound506 : T506 < (S506+1)^2 := by decide +kernel
private theorem matches506 : (certs506.map Prod.fst) = cores (exps506.map Prod.fst) := by decide +kernel
private theorem T_eq_506 : divProd 506 = T506 := by decide +kernel
private theorem fact_506_checked : F506*T506 = factorial 506 := by
  change F506*T506 = factFrom 1 0 (500+6)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_506 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 506) : factorial 506/Q+1 ≠ y^2 := by
  rw [T_eq_506] at hd
  exact exclude exps506 certs506 fact_506_checked (by decide +kernel) (by decide +kernel)
    sBound506 matches506 check506 hQ hd
private noncomputable def F507 : Nat := 0x96d68b0a4a84f40d788dda9af6ea7ab15226f5c85a49705b4ee6c128e59916cd15034fa20ca1dc8bb14af9dc56dada28280aa2350210b221191c6a2ff94be6817876b39dfe65b8bb066bb02eb603df5066c71a407bd86c219853749c0b42841cf54d854ae2f3fbaee2bfb08df38ba4a37d4c0e235ef359b6e740c8675da8b70216a0b371a5fe45f7e24a94adc1766d54e97921963fdd317be85d98e8dfee4b7edfe041aeb4e30f544056fe0add05b156d60e791f5b97eda5f52e4a98d84fca3007ca7d6c487608688ac113e53b9eaac9add99a98114924354d454b6999d1e6b86ad6eabbfcc21217379f36e6b5b01ea8c46aa09cda9e1f64a8ca960f5776a19245e4825a199cd9bf8bce8e5f0644f75c61bd2400aedba918d38da96c52a7c4b77309857d5d432ac8ed37e1a500b8ef8847d6fcf90105e24dd2ea97d77c92a0beadf6202636cd850654af30e0dc2f99375a2095eea71bd8b9821a068bf283560133ad3ba4ccb318c3767317699fec74d23ed9b8b11c6a9cff01ffb759d56c6cee761f88bd0f7c4c898ed7d5c578bd674d14bbe2a9adadf6cb96f3a0b8f980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T507 : Nat := 130323843
private noncomputable def S507 : Nat := 11415
private noncomputable def exps507 : List (Nat × Nat) := [(3, 3), (13, 6)]
private noncomputable def certs507 : List (Nat × Gap) := [(1,⟨rootShift (F507*1) 0xa6c0d975b9b91d75ed460957e29fac9 1902 4, 496, 9053, 373, 6808⟩), (13,⟨rootShift (F507*13) 0xb8ff06bdf4466adecb13600264c19c8 1904 4, 635, 2639, 2354, 9783⟩), (3,⟨rootShift (F507*3) 0xc08cd662d77faa0e91bb0de55ca3858 1903 4, 3890, 5089, 4899, 6409⟩), (39,⟨rootShift (F507*39) 0xd59d7e42d4c8765c739259ebaa501c0 1905 4, 7841, 10039, 1245, 1594⟩)]
private theorem check507 : (certs507.all fun (r,w) => w.check (F507*r) S507) = true := by decide +kernel
private theorem sBound507 : T507 < (S507+1)^2 := by decide +kernel
private theorem matches507 : (certs507.map Prod.fst) = cores (exps507.map Prod.fst) := by decide +kernel
private theorem T_eq_507 : divProd 507 = T507 := by decide +kernel
private theorem fact_507_checked : F507*T507 = factorial 507 := by
  change F507*T507 = factFrom 1 0 (500+7)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_507 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 507) : factorial 507/Q+1 ≠ y^2 := by
  rw [T_eq_507] at hd
  exact exclude exps507 certs507 fact_507_checked (by decide +kernel) (by decide +kernel)
    sBound507 matches507 check507 hQ hd
private noncomputable def F508 : Nat := 0x1298e1c2ae315d19e5f3d61c8a9a4e5eb2f0c7c5721cbbfad79c81fcab1c3e1a10a731b6648d4be7d3a71d7c3a6f2a3c1291ceacbe3d913ae3a0a0d8dfac019560dd158402ccdb9ec8677712f517c2507e02e3fdc2c2cf21779fcc6eceec30d849006c0970c63e428adf04d1d4d0efb4c7d1d0cca2a4b8d8259ea52f5eb57d750eaccd3c2899d253268f212b50abb4d860a6d4b6b94ca059ae298b7f17a1261e187993476b539cec46ecab6c6efd01b50f4729325a49cab6d3c47f5a37a15ddefe799ad02760895fa59a79fd946dbddd03a5ddc01233ee6028d51e9bf2fe6c08ba057bec3afc736afeda4445eab45472bf677b25fbcbfe80cca921b8bca34eaf8a0024c2953ac257bb754d1493f0d6f584e6eff6d7b239d03c26f6f58365ffddbf4d4f1b595e23307b8c3603f4e020fffd60a558539e763454d1f1e238978160fbc3c086d2d92f1a683cda71dabea2fa26323f86b9b540b4b3e58da6a394087f8a902219a2ac63f369a6086b32295215a90658eedcdd112b7a23c86127d8ac0660266fc804871a5f9a6d45e1943a61405efd6bf6be070b7c5a1f27fbee6bac8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T508 : Nat := 131096512
private noncomputable def S508 : Nat := 11449
private noncomputable def exps508 : List (Nat × Nat) := [(2, 6), (127, 3)]
private noncomputable def certs508 : List (Nat × Gap) := [(1,⟨rootShift (F508*1) 0x1dae78984454c6d2aa72ac2ff0c2dd13 1907 4, 4137, 7423, 2980, 5347⟩), (127,⟨rootShift (F508*127) 0x15120ace9826b9cf8f8ade2b7af8e658 1910 4, 8209, 11236, 1478, 2023⟩), (2,⟨rootShift (F508*2) 0x14fcee302de40d58515ee77c0f598dc4 1907 4, 1281, 1352, 9815, 10359⟩), (254,⟨rootShift (F508*254) 0x1dcc53e14871bbfbf7b7e80d805447f9 1911 4, 2087, 5000, 3747, 8977⟩)]
private theorem check508 : (certs508.all fun (r,w) => w.check (F508*r) S508) = true := by decide +kernel
private theorem sBound508 : T508 < (S508+1)^2 := by decide +kernel
private theorem matches508 : (certs508.map Prod.fst) = cores (exps508.map Prod.fst) := by decide +kernel
private theorem T_eq_508 : divProd 508 = T508 := by decide +kernel
private theorem fact_508_checked : F508*T508 = factorial 508 := by
  change F508*T508 = factFrom 1 0 (500+8)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_508 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 508) : factorial 508/Q+1 ≠ y^2 := by
  rw [T_eq_508] at hd
  exact exclude exps508 certs508 fact_508_checked (by decide +kernel) (by decide +kernel)
    sBound508 matches508 check508 hQ hd
theorem band_499_509 {n Q y : Nat} (lo : 499 ≤ n) (hi : n < 509) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn499 : n=499
  · subst n; exact exclude_499 hQ hd
  by_cases hn500 : n=500
  · subst n; exact exclude_500 hQ hd
  by_cases hn501 : n=501
  · subst n; exact exclude_501 hQ hd
  by_cases hn502 : n=502
  · subst n; exact exclude_502 hQ hd
  by_cases hn503 : n=503
  · subst n; exact exclude_503 hQ hd
  by_cases hn504 : n=504
  · subst n; exact exclude_504 hQ hd
  by_cases hn505 : n=505
  · subst n; exact exclude_505 hQ hd
  by_cases hn506 : n=506
  · subst n; exact exclude_506 hQ hd
  by_cases hn507 : n=507
  · subst n; exact exclude_507 hQ hd
  by_cases hn508 : n=508
  · subst n; exact exclude_508 hQ hd
  omega

private noncomputable def F509 : Nat := 0x9151586f61724e50e6f0bab250025b7aa5e486454399ead70388dc4f970da4fbdc59eee9c987fcdc497f001bcfbb55095d0b10ae9b5d2623241d8bf27c8d74f49c5e32c822007fe7a24bc6f6e420c9b7c611b6c347bb8a926f54eb2667072270ff3899f22994b48da651c6915c1ba9da00f4ebf88f30b934c8bf7c985c6190842f2e4087c071eab207d7df2b0e30e1135705843996fe73259a2f75dad564105120f77616cc739e7bdb78824440e72077ead468b709f5c4cde850d7af749afbf9003db775dafceb969f4d099438319f5a6fe9f1b63ecc853ba77844d88d37cead158e6bb2a66f55a0124e078542c75cb30d43890d0e9ea1daaf95e3b59e9464d01448fcbdeda25f0798d4c750583be4b284a0a818b5b39093f592e8f0f0e0c45ad9bc473000aa1fe06e999bb01d11d8a4434210a7e50f41fd8cbaeb3d927c4d7052ef7a9491ae1cb9ac7be75c3106ea0fbf785997cd7bff0eb107abc199083102983a1dd107f964d80babe59f1dfad43dac1b8ee9e0d631d2d63a7c5939a3673c268ebfaaf26f2f9303b7b4513927489cc5ef62c0ce209cde0bd61d876b23a06dc4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T509 : Nat := 509
private noncomputable def S509 : Nat := 22
private noncomputable def exps509 : List (Nat × Nat) := [(509, 1)]
private noncomputable def certs509 : List (Nat × Gap) := [(1,⟨rootShift (F509*1) 0x153c83d644b01a0396b84ec90d130c71 1920 4, 2, 7, 5, 17⟩), (509,⟨rootShift (F509*509) 0x3c3e08da1271898c66ceae563439da9e 1925 4, 7, 17, 5, 12⟩)]
private theorem check509 : (certs509.all fun (r,w) => w.check (F509*r) S509) = true := by decide +kernel
private theorem sBound509 : T509 < (S509+1)^2 := by decide +kernel
private theorem matches509 : (certs509.map Prod.fst) = cores (exps509.map Prod.fst) := by decide +kernel
private theorem T_eq_509 : divProd 509 = T509 := by decide +kernel
private theorem fact_509_checked : F509*T509 = factorial 509 := by
  change F509*T509 = factFrom 1 0 (500+9)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_509 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 509) : factorial 509/Q+1 ≠ y^2 := by
  rw [T_eq_509] at hd
  exact exclude exps509 certs509 fact_509_checked (by decide +kernel) (by decide +kernel)
    sBound509 matches509 check509 hQ hd
private noncomputable def F510 : Nat := 0x251ea7bb2b341253be321ce1caa291324571039372e63cca72014284e3346979f7eee81477ca7f235c424d36bdcae4f8e79a7e6a57465bc90218101ff32edae2fa3e84acfcf1ec7e4c3afb48f94b1f3ae15eaa2dfb1f16aef93d65d617b87feb45cb466dcedcb80fcf0e5b505d44aee89c016630029ef78181b908636fc6983c8a2ee7607f4395f47e9200b5ddf8baaf081f63b2eef4f484af6566471b06bd757e49673088447bfb6a8d74fedbbd1c0adf730233c3ac8414e16e6b548a370baea357aec17fbed1b8341c73c330c84bc6be0cf40d0ebc96e82311149c1789b3981c3f718aaba44b704e0dfd134b84b8f40a3aa68d2afea0250a89f7e60b7cd5e3013fe7350389afd7580fe64d168eba733e138714b8fc31ba0d782ac436e6dde28689fe5ad005891c05ea0c57cb880c19120ce094ed5d508e5b74d81035251d7169eaa19853340593f70d735569bdb10a4e514ab0324c59721979b76c46758e11e2b3eda9df55bea359e768f49e74ebb4dc0a4bbbf9e3d89efa6b64199e3831a9ba05edc9039fff224fe7f08b014021f5362d0f910c834b6a4b84bdd4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T510 : Nat := 4576794457040100000000
private noncomputable def S510 : Nat := 67652010000
private noncomputable def exps510 : List (Nat × Nat) := [(2, 8), (3, 8), (5, 8), (17, 8)]
private noncomputable def certs510 : List (Nat × Gap) := [(1,⟨rootShift (F510*1) 0xa812a37cb8928db83af5700735b5014 1893 4, 2258715105, 66237033736, 1750926196, 51346076031⟩), (17,⟨rootShift (F510*17) 0xa30df8841584a6ddebbc73ffc431059 1895 4, 3593372191, 53652941519, 2940307523, 43901978196⟩), (5,⟨rootShift (F510*5) 0x9654320da50c801d314b133ac97c061 1894 4, 3536517214, 3879638423, 60531729275, 66404659866⟩), (85,⟨rootShift (F510*85) 0x91d727562a70f8b8e90cecf5afbe905 1896 4, 42816737749, 50660842448, 56518500322, 66872792995⟩), (3,⟨rootShift (F510*3) 0xc212e1fdf460282b15d2561cca8ddfc 1894 4, 20238817856, 26070159807, 39513748991, 50898711481⟩), (51,⟨rootShift (F510*51) 0xbc4779e2bac0eab4540b8c4e23ee06e 1896 4, 3504207863, 28642873165, 6011439997, 49136615208⟩), (15,⟨rootShift (F510*15) 0xad95b8a6413a7cf6545bc54df53ce6b 1895 4, 33100825360, 62572189663, 7172864367, 13559233787⟩), (255,⟨rootShift (F510*255) 0xa866ec0a282f4e879a978dcfbcbbdde 1897 4, 1668289875, 67150276714, 911827684, 36701943837⟩), (2,⟨rootShift (F510*2) 0xedb0db1b1ac9316b38622aca1de7301 1894 4, 4642745092, 11062440723, 24519717007, 58424038055⟩), (34,⟨rootShift (F510*34) 0xe6980fa946367f4ce76c1d6c044046b 1896 4, 17236736499, 65801017294, 15531253471, 59290358027⟩), (10,⟨rootShift (F510*10) 0xd498df09bdd7a7c55894ff6a19d29df 1895 4, 3688873181, 13675165115, 16236530896, 60191074619⟩), (170,⟨rootShift (F510*170) 0xce3fe172bfce42595b1997bc6859267 1897 4, 8723684474, 28091039085, 15836080785, 50993587126⟩), (6,⟨rootShift (F510*6) 0x893b1a736973d8d9bf29dd81cd2ffad 1894 4, 30897970335, 57404917901, 7395992096, 13740912897⟩), (102,⟨rootShift (F510*102) 0x85222d294849e5dbfa0197124d7d026 1896 4, 914326027, 20009813164, 2521856412, 55190243021⟩), (30,⟨rootShift (F510*30) 0xf57c6d99967cc9cb60c76672a76949d 1896 4, 57629502491, 67335524346, 568863356, 664671925⟩), (510,⟨rootShift (F510*510) 0xee280cf582fe48c7b2d7a941b7c5ce1 1898 4, 28980380296, 46680214783, 33453651055, 53885546034⟩)]
private theorem check510 : (certs510.all fun (r,w) => w.check (F510*r) S510) = true := by decide +kernel
private theorem sBound510 : T510 < (S510+1)^2 := by decide +kernel
private theorem matches510 : (certs510.map Prod.fst) = cores (exps510.map Prod.fst) := by decide +kernel
private theorem T_eq_510 : divProd 510 = T510 := by decide +kernel
private theorem fact_510_checked : F510*T510 = factorial 510 := by
  change F510*T510 = factFrom 1 0 (500+10)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_510 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 510) : factorial 510/Q+1 ≠ y^2 := by
  rw [T_eq_510] at hd
  exact exclude exps510 certs510 fact_510_checked (by decide +kernel) (by decide +kernel)
    sBound510 matches510 check510 hQ hd
private noncomputable def F511 : Nat := 0x1205dfd172ae0f5ec1a5ea5e446aef2ac4f231925525acc4bba6248103d35659a899e80770a62dfd024357c724de261cc70994dd1e8b1a571c3d1d96e97cf840ad5f75f5ca2006382ffa2cb53f4abf1da3f8c2d40839c10aaf7b053ddbe5d850db7a3e880a6833ff29f5c9581f619eaab12fc907c45a1fd5c636347a406c1af3214072aed1241fe23675247a5b576b3adc775acc4fd354dada8a11d8588f2258fa51001c66c63920328af9430cbbc5e31f876a73354891f34b3dbc1fc00fdcdbdf6606b4531ad4e3128d5dacd0e8e36481dc282b31d10506ae9d31049d320be57616904784edde0d26e57ebc4e442be4bd7498cfdf6166198cbb3c29baa05c24669d1b2403bf85746cc2a465da3816754e53454f562d62b857bd3bdecde4f1f11c32a03328020ff9faa80c3845ed2184f02a1f1bb926619ebe19fa5e6a627f8cec3f33a2fc42399baec3c86eac08d8b67a233b1b18980baf38f8e0b450fdff422c7e6d525e7319b71c688d73169f21551493834761811e01f335802f5a504ccc4b86d5ff3c7068dcc9d648f8bbf03fa417692b3bbde6c37292ca180bde8ba2d3ae3a2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T511 : Nat := 261121
private noncomputable def S511 : Nat := 511
private noncomputable def exps511 : List (Nat × Nat) := [(7, 2), (73, 2)]
private noncomputable def certs511 : List (Nat × Gap) := [(1,⟨rootShift (F511*1) 0x3c4d2595a9baedc48f3811622f4a197b 1925 4, 169, 388, 71, 163⟩), (73,⟨rootShift (F511*73) 0x387640404e5991df7a995f80e45216a1 1928 4, 207, 247, 295, 352⟩), (7,⟨rootShift (F511*7) 0x2d9562d8d91cd98e28fe77128f50fdf3 1926 4, 227, 456, 114, 229⟩), (511,⟨rootShift (F511*511) 0x2aae62ff68a86bcdf8d3a1a7f914bafe 1929 4, 54, 85, 277, 436⟩)]
private theorem check511 : (certs511.all fun (r,w) => w.check (F511*r) S511) = true := by decide +kernel
private theorem sBound511 : T511 < (S511+1)^2 := by decide +kernel
private theorem matches511 : (certs511.map Prod.fst) = cores (exps511.map Prod.fst) := by decide +kernel
private theorem T_eq_511 : divProd 511 = T511 := by decide +kernel
private theorem fact_511_checked : F511*T511 = factorial 511 := by
  change F511*T511 = factFrom 1 0 (500+11)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_511 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 511) : factorial 511/Q+1 ≠ y^2 := by
  rw [T_eq_511] at hd
  exact exclude exps511 certs511 fact_511_checked (by decide +kernel) (by decide +kernel)
    sBound511 matches511 check511 hQ hd
private noncomputable def F512 : Nat := 0x47cf79cc64bef7eb9aefd37582f8555957dfc2753cd47185886eb5182fbf0fe0921ee1178cdd8fe243015400ceac44b8cf26f42a9a8f5b7e2eda9e2267e4d69eab09075ec74d62e7e560fa1c54e310c4d870cc3d939a25605438d85d7d65a5c802cbeca047ff3994df2e7830e6611391b8a5162abb5edb31e195bf4d4d28fbccd36fea30fbfac02d70dcf3cca86aaa95f1a66a3d68da55eb5398f9a412b2a569a7b3b6c2299a32628281ebb21fff3530b782abaa72c05acdf1bd44cc3d5ef40beaf6621c81d33b5392ce53c9ee0cbaed58cdb1e842a801d7a4c0fdeb935804984e675cf385eb45aa45078bdbc693ed278ec14e50d6d7f22f32d390717fc0a9c164fe5ec09a131b7b66cbf3c875dd53b37a89167b60ac2b83e04e5248f83b01e19e4ad27e739b5faa12af8b5842d5177ace6cc41c94d0a61adf0e3faa2a3ede97fcd8bdfc98bad9ca85efc15cbde1eb7fe75ad9a33118e72632aed84753685609a889e8129da4f8e8aee7afff1b951f6e1f50d3a3ebc5d510e30b1df22c074c4e49b9882bcacf1e401d0e949555c9f9820ceb1fab33df30a3444fca9962c03b4f0d03758a2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T512 : Nat := 35184372088832
private noncomputable def S512 : Nat := 5931641
private noncomputable def exps512 : List (Nat × Nat) := [(2, 45)]
private noncomputable def certs512 : List (Nat × Gap) := [(1,⟨rootShift (F512*1) 0x1e35ada1a5b04f09cc8249d602a65fed 1916 4, 1833403, 2341684, 3091883, 3949057⟩), (2,⟨rootShift (F512*2) 0x155c894d16aaba68e94badfb2348a4f1 1916 4, 807940, 3641111, 691351, 3115684⟩)]
private theorem check512 : (certs512.all fun (r,w) => w.check (F512*r) S512) = true := by decide +kernel
private theorem sBound512 : T512 < (S512+1)^2 := by decide +kernel
private theorem matches512 : (certs512.map Prod.fst) = cores (exps512.map Prod.fst) := by decide +kernel
private theorem T_eq_512 : divProd 512 = T512 := by decide +kernel
private theorem fact_512_checked : F512*T512 = factorial 512 := by
  change F512*T512 = factFrom 1 0 (500+12)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_512 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 512) : factorial 512/Q+1 ≠ y^2 := by
  rw [T_eq_512] at hd
  exact exclude exps512 certs512 fact_512_checked (by decide +kernel) (by decide +kernel)
    sBound512 matches512 check512 hQ hd
private noncomputable def F513 : Nat := 0x11d90b7cda296c9da3a2b26351a2d76ed9c33a97c7312a4435f250d05884a098b66f752bbbce3c4bf7cc1f78ed28b325505ecde4a9608a724c5d145ab70020df63021884f7b8f8daff164272d45bccde8336e282110f15aa23b6548b582222b94c71012806f73160e288fa9152901ca312104b2b7340d9a6f2a1135f21ed953cebd9db427b9806ff64df821bc2f12b376aba8bc47364af59ddffecca23e1a2b89ebfff8d5eae8e14c11d7b455fcca9c808e80f24bd36d1f7c474900b043725c076d645eeab383c3af80bc1e7cce9b97c3391bbacce7b372ced0421e74fec65b23e69d36898ccbe9ff8bcf8f4b045ef98033b84dfdad53c95a426dc00b5049bacc0c9636be0f5ffaabb1a53c94d61cf03522aa7992f5c29f6fa9d2df813d138c3dd0d22a62809d65c97c7f976ea3d8b02bf88745a5561cb8170bfeb4b90c080e2332fa55cf8bf3179ed95ee0404316d16bfb86f1fd2254052db7c4ca632880ebfee2b6e40ede5eacfc735ebbcd41c07214d06ccc715e1b9621e5485b0d2f016a32eab29e5e50a8f34ab88f0806f4d271e0f289be0a208c95fe9153805441eecb104580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T513 : Nat := 69257922561
private noncomputable def S513 : Nat := 263169
private noncomputable def exps513 : List (Nat × Nat) := [(3, 12), (19, 4)]
private noncomputable def certs513 : List (Nat × Gap) := [(1,⟨rootShift (F513*1) 0x3c98b17155a761ae6edda26a21cd93a6 1925 4, 251581, 259887, 41284, 42647⟩), (19,⟨rootShift (F513*19) 0x379b6c6bcf56282bbf98fc7caf28aa3f 1927 4, 75073, 94938, 184491, 233309⟩), (3,⟨rootShift (F513*3) 0x22fc41ef4d1002ae28ede96925b68e08 1925 4, 51073, 52894, 219914, 227755⟩), (57,⟨rootShift (F513*57) 0x201ad35a9bd117a92ca07dbb31476de6 1927 4, 63853, 83061, 199893, 260024⟩)]
private theorem check513 : (certs513.all fun (r,w) => w.check (F513*r) S513) = true := by decide +kernel
private theorem sBound513 : T513 < (S513+1)^2 := by decide +kernel
private theorem matches513 : (certs513.map Prod.fst) = cores (exps513.map Prod.fst) := by decide +kernel
private theorem T_eq_513 : divProd 513 = T513 := by decide +kernel
private theorem fact_513_checked : F513*T513 = factorial 513 := by
  change F513*T513 = factFrom 1 0 (500+13)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_513 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 513) : factorial 513/Q+1 ≠ y^2 := by
  rw [T_eq_513] at hd
  exact exclude exps513 certs513 fact_513_checked (by decide +kernel) (by decide +kernel)
    sBound513 matches513 check513 hQ hd
private noncomputable def F514 : Nat := 0x8f576ba6eef3bb140d6d2994e68d15f217006448a63f780491d404e09716c808fbd40d032e19e370f74e5afaa383b20452ca45045b5de86f6c779f43ae830f04efcd4a7a72ef240ea40351e0e535cecbaa0ff94e16b133b2566f7a193f09a78e3f5b49e34cf978ea68d34b8e6f394ee81ae7e9821f59bb83719b78e10698880d664cf754d41d5dbd51d8eba17c01be1860dd9d47c7562ffc95ef9ca52453a9ceea24fc3ed687777fe79eba955cc1a7eeb10bce325d95e0169ad17567df1c2ae100d6e3b768bf8a58210e678025e1a0f4aa49e79ad2bfebc55bcaf1e32f144ce84cd050f30c502673c0938bb7b13d310b39d7866994f1ca860ecb294a26da39f298c8f2ed07b89180c8367d07ac8400b9ee9e17f5477191a1a2da18cb6e003e86979c537be9c09a19b5bc0a31ac40c349cdda1ae263d24a9147b3d9ba446398761b92c1f538d598d600650d6d6b16a249059776a95c06e0533858075f8e957eea704c0dff4e98fdcc7a04436acb7a59a20ab641d9a1d59a5c7a7ec83a102a75736e4e7b645d0bff9edb5ed8e65a8f2dcfcc171362b041fe78b330b44915cd696ff91ad3b62c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T514 : Nat := 264196
private noncomputable def S514 : Nat := 514
private noncomputable def exps514 : List (Nat × Nat) := [(2, 2), (257, 2)]
private noncomputable def certs514 : List (Nat × Gap) := [(1,⟨rootShift (F514*1) 0x2ac3ba363cd5ac0686a60cd4c3b993af 1938 4, 169, 410, 54, 131⟩), (257,⟨rootShift (F514*257) 0x555cd0aa6c10ded4b9917c7b8b6e8168 1942 4, 13, 36, 173, 479⟩), (2,⟨rootShift (F514*2) 0x78f4d95ee96484a42be719bbbecddc4b 1939 4, 17, 71, 108, 451⟩), (514,⟨rootShift (F514*514) 0x78b88c285fe4c69d0f04fc16eda7c41f 1943 4, 3, 28, 55, 513⟩)]
private theorem check514 : (certs514.all fun (r,w) => w.check (F514*r) S514) = true := by decide +kernel
private theorem sBound514 : T514 < (S514+1)^2 := by decide +kernel
private theorem matches514 : (certs514.map Prod.fst) = cores (exps514.map Prod.fst) := by decide +kernel
private theorem T_eq_514 : divProd 514 = T514 := by decide +kernel
private theorem fact_514_checked : F514*T514 = factorial 514 := by
  change F514*T514 = factFrom 1 0 (500+14)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_514 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 514) : factorial 514/Q+1 ≠ y^2 := by
  rw [T_eq_514] at hd
  exact exclude exps514 certs514 fact_514_checked (by decide +kernel) (by decide +kernel)
    sBound514 matches514 check514 hQ hd
private noncomputable def F515 : Nat := 0x11f3e75fa596b02782cf4b39d0851b2c9f353fa2bf5b8a56ffdfb843668ae144149bac9b3f503061a51e10c6b46a0c8ab1a40f73e74833a64d0478aa3b4b872a02131deeb0418c563b52442abefda778ad0274bafd0a068f868ffdf2b16a003c85a491209ac6ad1714339df22fad4234985c303f42bf32fe097219083bd71556bf065571e3cd992d01c49707a9d4a8b5b960e5d341a31fc6adde34ea61d56e88f8c3e03b314484d78890e2a13670686371a1212993b2e0dc4a93d89f95288b7927fb3974889c240f7446aaabb02d6d1f578f0e214c0df2df4b57f87d80a9b601ca9a603c4df6889539fa1749676fc3ef690d3a12a1dddb98385953cf45a5c9f9214bb2283e394b5a83a381057ede493a1546be3b10a5bee8724cbae28fdd29e1a9eb6362d2666707457fe7258ae900a132cbc1fb4f7855de492ccdef4b63bee2ff88b3547deaaf944a3826c3852391f990e41f36f241a6c92a24478d76709e2284bbc91f3c8bddff2363837986461a12d8c88a52f66cb9d61895284cb67edd0590fa594f3d4960847c5c04388b34860e3dd324fc963f476bd2a6001c215641df39796a2fc5d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T515 : Nat := 265225
private noncomputable def S515 : Nat := 515
private noncomputable def exps515 : List (Nat × Nat) := [(5, 2), (103, 2)]
private noncomputable def certs515 : List (Nat × Gap) := [(1,⟨rootShift (F515*1) 0x78d6987e01430b57fd0b0925bb5f435f 1943 4, 276, 359, 143, 186⟩), (103,⟨rootShift (F515*103) 0x5f409c39f8b45919b8fce634e1d0abe1 1946 4, 292, 515, 55, 97⟩), (5,⟨rootShift (F515*5) 0x6c14be56d1606ffcfcbc44d8891bcd7f 1944 4, 85, 269, 79, 250⟩), (515,⟨rootShift (F515*515) 0x5532422a4f5bfc10fc4fc9dfa7cb5c03 1947 4, 185, 213, 337, 388⟩)]
private theorem check515 : (certs515.all fun (r,w) => w.check (F515*r) S515) = true := by decide +kernel
private theorem sBound515 : T515 < (S515+1)^2 := by decide +kernel
private theorem matches515 : (certs515.map Prod.fst) = cores (exps515.map Prod.fst) := by decide +kernel
private theorem T_eq_515 : divProd 515 = T515 := by decide +kernel
private theorem fact_515_checked : F515*T515 = factorial 515 := by
  change F515*T515 = factFrom 1 0 (500+15)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_515 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 515) : factorial 515/Q+1 ≠ y^2 := by
  rw [T_eq_515] at hd
  exact exclude exps515 certs515 fact_515_checked (by decide +kernel) (by decide +kernel)
    sBound515 matches515 check515 hQ hd
private noncomputable def F516 : Nat := 0x22f0ed16ef8d01d1c647b6c4f5c1e4e4903e609108da60f6117e07cc4fa1870863911f797d540ffb7cb96a498709e63d04429164651d93bd875009dd6568a93fdd87ddabf94eb4692770daf43462b998e75e1020ccd089b7919fc2b901cbbafd037cf285a5a15fed93c70a92dbb8c9df106c8504f2650d4f4d230ab655f0b8770dcc1afbeaf7782b887a21dfddd21c2b9b3a968c3c03096d1b4b0f58b38b32728bb4dc86fcdd27a0f82c3b169364e31084fc2c33da392d04ed83775459dd63965be8527e5db26c82ffb64e9db35a5316021723ae1c83ff4dbd3e4044c6d752b924a1c3de48e4fcd18a1fa27a85caa18c35bcb6cf44f4edff36a5f8ea7a2d8349119fb585eaaefb7087f79f6face6ce1a75b1a9790b2e9b593f6ec4638d19a9bd603cee6ed5b889d36b90da624255a3dac3897cc8ab460092fa444ff9a4355e28ac550ab9ac8ca0603f25ce969066e5748a88aac0f1aec572e08e8bed495bb6e9abf722aa0162a7caff74ccca1c3857343d0bf7928bfaff43752ee077027b80209bd357c2c4d541d902258654aacafb835ae526d65e2c75ce577da957a2c5f1853809388400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T516 : Nat := 18875488922505216
private noncomputable def S516 : Nat := 137388096
private noncomputable def exps516 : List (Nat × Nat) := [(2, 12), (3, 6), (43, 6)]
private noncomputable def certs516 : List (Nat × Gap) := [(1,⟨rootShift (F516*1) 0x2b4eef92d8f58deeb88740cf0db648b1 1929 4, 8438153, 41083716, 27538397, 134079067⟩), (43,⟨rootShift (F516*43) 0x34d5ef56755f98f5a5fbe3a156bb8f63 1932 4, 95193445, 131661458, 6555312, 9066611⟩), (3,⟨rootShift (F516*3) 0x3202173d29e3a6d8b7fa1cf0c0ad27e3 1930 4, 6227191, 23638296, 30665093, 116404097⟩), (129,⟨rootShift (F516*129) 0x3d026781eabfee633066fa43d5b14d01 1933 4, 11601956, 28327553, 55636305, 135842644⟩), (2,⟨rootShift (F516*2) 0x3d3f4b8694310bba3d45e27a80a55d30 1930 4, 1928799, 32846969, 7467584, 127171105⟩), (86,⟨rootShift (F516*86) 0x255c47c1aab62856b9d79190ae8197cf 1932 4, 399508, 25157511, 2161299, 136099661⟩), (6,⟨rootShift (F516*6) 0x235c71f8bedbc685959c8ac786f75e3a 1930 4, 24771551, 28846347, 98280836, 114447541⟩), (258,⟨rootShift (F516*258) 0x2b23e12e2448a5f96948563b3e78e7d6 1933 4, 3099482, 3467183, 120752127, 135077320⟩)]
private theorem check516 : (certs516.all fun (r,w) => w.check (F516*r) S516) = true := by decide +kernel
private theorem sBound516 : T516 < (S516+1)^2 := by decide +kernel
private theorem matches516 : (certs516.map Prod.fst) = cores (exps516.map Prod.fst) := by decide +kernel
private theorem T_eq_516 : divProd 516 = T516 := by decide +kernel
private theorem fact_516_checked : F516*T516 = factorial 516 := by
  change F516*T516 = factFrom 1 0 (500+16)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_516 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 516) : factorial 516/Q+1 ≠ y^2 := by
  rw [T_eq_516] at hd
  exact exclude exps516 certs516 fact_516_checked (by decide +kernel) (by decide +kernel)
    sBound516 matches516 check516 hQ hd
private noncomputable def F517 : Nat := 0x4883b403fee65894fa7dc83e7004b8d5bf8fe8cca7336bde6472576cc9dab10bd4161635c9e06813e3a2ac38125dcb05225dcb2c43907ff40c09c2ad66bcc82aa1ccaef82e3746f5f6003344b9609d8ea93bb839392db4936d28c1c32fb0fda03c3e00741c53a73e4accba60b5facbb0fa5575b46cb01120325c7b40b21e229e1779dd0b4e6ebf5270ae685da11fdeb30baba8a2621c4787f9f5ab7d8f03f44823939046625b0d696298222b6c2b57abba3c289aa66673539f49d12d2d25ecb1307ff2a2b85fa1b65eca49952da8e30a7999e282657464a0584284b73e3ee5ece30d2da909e2f7d7e58907b4ac3ead09dd63d7511bd360137d2368bd83db05633514cda34f3282c8e888c987b6e10d92035ee626fd67b7c9bd2b12637662724e77d12bac304af2c92baeddda42ee6e4b1e2e60f8c72db6010788f164178b74f9e80457119ff164a83c8b9f7b97e73638870008ce20e88e47ca0b6ae56fb043155d75b37ccc172bb0b60a3ae94258dea28fed47fe47abd1a890813e3209dd9e7de1ca8e4a8916fce89f75f2f23dadeb746a5a29fdb798337ba9d02c39d6fc93a7c167bc650fd145b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T517 : Nat := 267289
private noncomputable def S517 : Nat := 517
private noncomputable def exps517 : List (Nat × Nat) := [(11, 2), (47, 2)]
private noncomputable def certs517 : List (Nat × Gap) := [(1,⟨rootShift (F517*1) 0x78402e34917bbf23fbe3ffd70886c906 1952 4, 56, 59, 467, 492⟩), (47,⟨rootShift (F517*47) 0x4629563f2e32677b9541d93c2f6553a9 1954 4, 105, 346, 61, 201⟩), (11,⟨rootShift (F517*11) 0x48838f2e6f9423659a2411952abd8de2 1953 4, 45, 176, 101, 395⟩), (517,⟨rootShift (F517*517) 0xa93c5fed710f24a0ebe58bd38763d6d4 1956 4, 201, 215, 359, 384⟩)]
private theorem check517 : (certs517.all fun (r,w) => w.check (F517*r) S517) = true := by decide +kernel
private theorem sBound517 : T517 < (S517+1)^2 := by decide +kernel
private theorem matches517 : (certs517.map Prod.fst) = cores (exps517.map Prod.fst) := by decide +kernel
private theorem T_eq_517 : divProd 517 = T517 := by decide +kernel
private theorem fact_517_checked : F517*T517 = factorial 517 := by
  change F517*T517 = factFrom 1 0 (500+17)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_517 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 517) : factorial 517/Q+1 ≠ y^2 := by
  rw [T_eq_517] at hd
  exact exclude exps517 certs517 fact_517_checked (by decide +kernel) (by decide +kernel)
    sBound517 matches517 check517 hQ hd
private noncomputable def F518 : Nat := 0x23b2f3ab0609e30e4881f46aa9dd91de278e38a44accd5f99ce26e29523bcfc2de97dae73576c8b270d4645308e547bec3e220cda187fb28393f1f8deba85f22aa528b407d70bf40c8995969d59c53a9dd1f6adf5b4eab490d35fceabe3311459f84840ba2021a0d3c7ecadf732f31a663d9e15c88e45aab7284ecc9690dbb2829b4ac0a8456ac780ef1cb1cd0f885973f1fcbc2873bf9b14bc2254469756ba8782b323a1e7f8934f9d4797ede6849310b1fd980ff323896b8bc718e5a092d315e9677b20885de4551118c6480c982047ce9cfd45162de820042e55226c127dd73a23be653ad3cff284288a87780a861a15f8c1540463a3323bd9f924a29ab107f24b03b38aa60cfc71d9cc49311f4e666657fdb8704a86d5bbef78181039cb93935e094599cb07f2713189a30d5af869b6160b10f2a776f615678f5f223a596ace406e91323c5e282158c16012e8331db72ba8f5e2efe87c2222acc566239b93fe7d654e4599d7b956ebfb9748a84468bcc1ac271346c14b4e74106e6b18b2cc0b6ab830571c002194449382d67cc5aa7fd9130d36ac0a5c34871007347c6663abdf60c46921f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T518 : Nat := 71997768976
private noncomputable def S518 : Nat := 268324
private noncomputable def exps518 : List (Nat × Nat) := [(2, 4), (7, 4), (37, 4)]
private noncomputable def certs518 : List (Nat × Gap) := [(1,⟨rootShift (F518*1) 0x55b139ed2509798a5d4f08493102c92f 1947 4, 66260, 105599, 130359, 207754⟩), (37,⟨rootShift (F518*37) 0x70b3a98a9625c6d712c11f1a9ad0839c 1950 4, 57165, 91631, 138086, 221341⟩), (7,⟨rootShift (F518*7) 0x40c6fbfd79965147a5a5aab2ab85e6d4 1948 4, 14283, 118504, 22681, 188181⟩), (259,⟨rootShift (F518*259) 0x5531ce80b39ecdba5e087f55c5864d6c 1951 4, 105254, 268279, 133, 339⟩), (2,⟨rootShift (F518*2) 0x792fec4465a57c510c0eb859d0ba599d 1948 4, 56637, 124441, 88204, 193799⟩), (74,⟨rootShift (F518*74) 0x4fb134bf0e0d0944355fd53843a21dae 1950 4, 23167, 105713, 48149, 219708⟩), (14,⟨rootShift (F518*14) 0x5b9be1a05df999a23c2ce9ffc89dedd9 1949 4, 132838, 240395, 21207, 38378⟩), (518,⟨rootShift (F518*518) 0x787bb96f9833b1268784dfa76b14a9b9 1952 4, 21107, 27699, 192643, 252808⟩)]
private theorem check518 : (certs518.all fun (r,w) => w.check (F518*r) S518) = true := by decide +kernel
private theorem sBound518 : T518 < (S518+1)^2 := by decide +kernel
private theorem matches518 : (certs518.map Prod.fst) = cores (exps518.map Prod.fst) := by decide +kernel
private theorem T_eq_518 : divProd 518 = T518 := by decide +kernel
private theorem fact_518_checked : F518*T518 = factorial 518 := by
  change F518*T518 = factFrom 1 0 (500+18)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_518 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 518) : factorial 518/Q+1 ≠ y^2 := by
  rw [T_eq_518] at hd
  exact exclude exps518 certs518 fact_518_checked (by decide +kernel) (by decide +kernel)
    sBound518 matches518 check518 hQ hd
theorem band_509_519 {n Q y : Nat} (lo : 509 ≤ n) (hi : n < 519) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn509 : n=509
  · subst n; exact exclude_509 hQ hd
  by_cases hn510 : n=510
  · subst n; exact exclude_510 hQ hd
  by_cases hn511 : n=511
  · subst n; exact exclude_511 hQ hd
  by_cases hn512 : n=512
  · subst n; exact exclude_512 hQ hd
  by_cases hn513 : n=513
  · subst n; exact exclude_513 hQ hd
  by_cases hn514 : n=514
  · subst n; exact exclude_514 hQ hd
  by_cases hn515 : n=515
  · subst n; exact exclude_515 hQ hd
  by_cases hn516 : n=516
  · subst n; exact exclude_516 hQ hd
  by_cases hn517 : n=517
  · subst n; exact exclude_517 hQ hd
  by_cases hn518 : n=518
  · subst n; exact exclude_518 hQ hd
  omega

private noncomputable def F519 : Nat := 0x1272e4d7aa936bbfd778f35eb2d5a3b05e2b7587dee1a3a387a1dc1debbd0a4cfce54d52ba06a03eb9f697de289f29add0b4a4c41a13831e5dea18c6467fab5fab2c6d043e0bb825334fc1e34d88f43e27fddcc0a90da4cc0d82dee0751af35b60bd83f3deccbb4fa913e3cddc3360ca3e66a0a1bfcc5859e69ffa51ef6f31435b776acc8fc981b9384eac9ac1de4c3bebc42833cc849caecb3bb2922ddd6275629b3b0a33d054bd56ca2ef1441ba6067c3bf2fdf7b7510c2968eedc7354a26a55886f4397b773d7dc4bfb774f515b9f43bc7fc1fbe0ecea0bc37e7ba62254c05d9222e9b2f240e69e96fafa1464ba05d3be2a4f008ac90abde465c3628f46c18d884b04df54deeb287607f1de6d2f0fc4b54b26f8751c7931265335f3487aefe00c6e19e64cbdb07cad7d0a5f3b9a7f08bd6e7172d80522c76213d145ec7abe0fbdf98fb7210c976fda1a045ba504be5480b5f156bcb541d1b156bf46bbd4b6f06ad6fd180a2ae531790ee7a151a18f91ef9c8adf259d185f2a83121f5ac42589a819eafa52c13c611dd1d227e4eca4d49d3f27e371e34f769ad7436842c98d61672b4c327f3482866c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T519 : Nat := 269361
private noncomputable def S519 : Nat := 519
private noncomputable def exps519 : List (Nat × Nat) := [(3, 2), (173, 2)]
private noncomputable def certs519 : List (Nat × Gap) := [(1,⟨rootShift (F519*1) 0xee67bf822c0c221e3f9a2eece1dde5e0 1961 4, 301, 352, 242, 283⟩), (173,⟨rootShift (F519*173) 0x9101435769d8fca6a070df18106b1456 1964 4, 123, 338, 119, 327⟩), (3,⟨rootShift (F519*3) 0x89a4b2390e714d9cbb4a500798e6b44b 1961 4, 127, 446, 43, 151⟩), (519,⟨rootShift (F519*519) 0xa76ff1433b51f18a00bf8c8b2e0ca7fc 1965 4, 334, 451, 177, 239⟩)]
private theorem check519 : (certs519.all fun (r,w) => w.check (F519*r) S519) = true := by decide +kernel
private theorem sBound519 : T519 < (S519+1)^2 := by decide +kernel
private theorem matches519 : (certs519.map Prod.fst) = cores (exps519.map Prod.fst) := by decide +kernel
private theorem T_eq_519 : divProd 519 = T519 := by decide +kernel
private theorem fact_519_checked : F519*T519 = factorial 519 := by
  change F519*T519 = factFrom 1 0 (500+19)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_519 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 519) : factorial 519/Q+1 ≠ y^2 := by
  rw [T_eq_519] at hd
  exact exclude exps519 certs519 fact_519_checked (by decide +kernel) (by decide +kernel)
    sBound519 matches519 check519 hQ hd
private noncomputable def F520 : Nat := 0x880e77751492d95bc7f5dda485b59b1f0c9b05fde521325016f8cb82a6f102bbef11817dde028ac4632d5bd6bbfd2f6765bb5c4af6f7481f433d8945a57aee1833faa6fa688ae92efab809425ce37e1c3eefc4abbb40b578f1409aee1eb126d4ab10738bcc6abb26e8faf7a3a8a0f133e60166a19134eb791dc64a8ef3f56ff8e68e49bf62e480d627489291084d57e34ca095febd9e8ac94e6c64d9cfdc62fae03e1c847bb41131ae6186edd233c5236beb3a17deea2faa82f1d752eda2df5e26b9511dcc34d9ce0d91551543f9a1466343d031404a1195de3f7dd5141cfd5a28d3236b583309c74bc3202e90710a33b1a0efd695d8f84934288be108fff9054be5988e27da16e9e0d791435ca1743b907af6f1477968019c6b54f51601cc6cac90829eb771f2b4df40c579061f66749ba85ea8ffcbdd032b01084b7b8ded6bbf65a5acbf241377827b90129c7ced842fcbc0d4420461ddeff7e0a9b4bcac8ae5c7f9d052293a2dce1b9fb4604bfdd92290be11c7f32e389ac833f7941c07efee551196774c522cd7b84935e962eddc5f0ac95bc4f6873153dcf2b2e660c42feb4bede8310724000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T520 : Nat := 5345972853145600000000
private noncomputable def S520 : Nat := 73116160000
private noncomputable def exps520 : List (Nat × Nat) := [(2, 24), (5, 8), (13, 8)]
private noncomputable def certs520 : List (Nat × Gap) := [(1,⟨rootShift (F520*1) 0x2be4ff3758fab1d4c8dccc2b8e8dc22e 1938 4, 14167932232, 69132481591, 2993219319, 14605425554⟩), (13,⟨rootShift (F520*13) 0x6164a85a37856f98d3c881bf77e25a2b 1940 4, 4868339758, 39796447871, 8476201675, 69289066678⟩), (5,⟨rootShift (F520*5) 0x4e8559e921fb74443771955e8182f6bd 1939 4, 29547035415, 68417971223, 6867045092, 15901063741⟩), (65,⟨rootShift (F520*65) 0x571c7269af520faebef90e80fe0fc054 1941 4, 38123242283, 54227666485, 26788208173, 38104367088⟩), (2,⟨rootShift (F520*2) 0x7c2706e599fb8cc4daf80ab3029d873e 1939 4, 3306589663, 58390253426, 2020988131, 35688132235⟩), (26,⟨rootShift (F520*26) 0x44de0d20bc94e5f0ee961bdfcd3a5c24 1940 4, 64854737803, 73023879449, 23060924062, 25965691879⟩), (10,⟨rootShift (F520*10) 0x6f0b9a7f8470e183d48cdbac973180c3 1940 4, 32304487831, 50839947309, 38365113068, 60377998781⟩), (130,⟨rootShift (F520*130) 0x7b31983065ce6dff8df39e4d9aaf88fd 1942 4, 4305264951, 6908658839, 41648474774, 66833309135⟩)]
private theorem check520 : (certs520.all fun (r,w) => w.check (F520*r) S520) = true := by decide +kernel
private theorem sBound520 : T520 < (S520+1)^2 := by decide +kernel
private theorem matches520 : (certs520.map Prod.fst) = cores (exps520.map Prod.fst) := by decide +kernel
private theorem T_eq_520 : divProd 520 = T520 := by decide +kernel
private theorem fact_520_checked : F520*T520 = factorial 520 := by
  change F520*T520 = factFrom 1 0 (500+20)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_520 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 520) : factorial 520/Q+1 ≠ y^2 := by
  rw [T_eq_520] at hd
  exact exclude exps520 certs520 fact_520_checked (by decide +kernel) (by decide +kernel)
    sBound520 matches520 check520 hQ hd
private noncomputable def F521 : Nat := 0x9a05f62b3cecd5a7f223f6b175ec805698371f820c891275c9f185e05da1a2b2cab538d4a09bf23b13e7781240eb4a2869d5e9901487e27e2c91def7fb8d866f48fa79988bf65235f4e4faa48fba4ae389dba473e6e57d0cbdbd66ed8cb3ddb9ccc0df7cf5c7e58dc3c29aa8a30ee165e34078e8c9bbede624a48ef9782463883d54935e008f6a03276ce158d48b9e8c3f46fd2f21290b4a9381623db3fcb4344528fadb158f0e6d64100ee1b39fcc5746f6651a7a6804221eea3e648154cc351c1cc8f0d74703a1b4ff9b1222ef4a42afcbdccbe33c935b3b5055402362c0b8387794659c7e3c3cd0b05ad57905060cd6e7f26f94ada4d703c4fd23f9f09d8158b59817b66c82b472b9ccb4d2432297f32e3c4b4b29555456212bc17f2b5f73135ed55d9ebba3e4aaba9c6f791cfbdf89481529920a966b6d3660053aff86a6525bef55ece4290bff065caf0dfad178b7bba95f9bdf2e8a1ff635f29f9b136791cdf855c4209f81dac14262c82cb3b81fa0a900844329c48b3fbad12b1c84c6e823387a99e127b590276ae9107e11877fafda4f0a9f6a2553a0d07a4a559d5b6d29d22e35798f73e62e3e4f24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T521 : Nat := 521
private noncomputable def S521 : Nat := 22
private noncomputable def exps521 : List (Nat × Nat) := [(521, 1)]
private noncomputable def certs521 : List (Nat × Gap) := [(1,⟨rootShift (F521*1) 0x14a0a46298ee21f72552284a885b38771 1974 4, 1, 17, 1, 16⟩), (521,⟨rootShift (F521*521) 0x1ceb2c1711988f0ea563308ae61c66a4a 1979 4, 13, 22, 3, 5⟩)]
private theorem check521 : (certs521.all fun (r,w) => w.check (F521*r) S521) = true := by decide +kernel
private theorem sBound521 : T521 < (S521+1)^2 := by decide +kernel
private theorem matches521 : (certs521.map Prod.fst) = cores (exps521.map Prod.fst) := by decide +kernel
private theorem T_eq_521 : divProd 521 = T521 := by decide +kernel
private theorem fact_521_checked : F521*T521 = factorial 521 := by
  change F521*T521 = factFrom 1 0 (500+21)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_521 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 521) : factorial 521/Q+1 ≠ y^2 := by
  rw [T_eq_521] at hd
  exact exclude exps521 certs521 fact_521_checked (by decide +kernel) (by decide +kernel)
    sBound521 matches521 check521 hQ hd
private noncomputable def F522 : Nat := 0x8e4850ec2bd6794b47e2ec401c0375757feff1c963121efbd4771766c1739e1e385fed2bff52563b48e1a24c85cd884c852a96bdc4db0c0e2263ff31aac26d7fba5146dac07f84108abace101bd3cd60fb845d69e9fdf7cb4d7e7c9aa2639864b111e75387b4894aa7ae792a0a86217740c0e312562eff3c328ed6abf88ae7a9d8a24a3375f3d00ff1760fffadc9bc7859ca605fa2e07617207af7bfe10521c5bd65dc659c6006773d4394101ec95418a39c33227b3d36421808c35b90cac7c8f3b8e2e703312362f493d6cdb5d144f618701f62560dce9a3d6cf2e3b7eaa8b72beb678ec7763bff4c7d450aeb0804ac38465c5ab20aab419236de64e38d29e8e477fffd961b3a5a0200dc9bf0f8c37e8dbf6b8a434ccef891e99f13e9e31fbece28fa5439123127b2c0934a63642bd88ccfa9ed5f69f053d1e37ca816762c8c01a96b2a89e43c3fb3bd5f5baebf093a83c6141514e873f2ff57a77a9ca347ccb47f3b8120c322be218ca693397c0d326f93e92cfea40466a7133255fc2b63a36acadcbbdafb209477cb1fd4cd243bb76478cc7c9755015fff3bdc4a48f81a8eaf1e8f81913ebd1dda00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T522 : Nat := 20231264034275904
private noncomputable def S522 : Nat := 142236648
private noncomputable def exps522 : List (Nat × Nat) := [(2, 6), (3, 12), (29, 6)]
private noncomputable def certs522 : List (Nat × Gap) := [(1,⟨rootShift (F522*1) 0xabb1930205e6ef6218e94d4016d56556 1956 4, 101588282, 125173497, 43704345, 53850952⟩), (29,⟨rootShift (F522*29) 0xff0fca69ad05dcde79bb0c4b2965a718 1959 4, 89713471, 110137814, 36799304, 45177105⟩), (3,⟨rootShift (F522*3) 0xc6413741ed8226ddc3e589110545dcf8 1957 4, 95087502, 130135781, 50533925, 69160212⟩), (87,⟨rootShift (F522*87) 0x93428ad5b0abeed6b8a498c1f845a2e0 1959 4, 28756357, 87091708, 20100964, 60877923⟩), (2,⟨rootShift (F522*2) 0xf2cfbda64968e6841fc2d02422c0203a 1957 4, 10148618, 29425233, 42396983, 122927191⟩), (58,⟨rootShift (F522*58) 0xb45b18aba7376b4321ab4ac063fbe48e 1959 4, 59881564, 65011655, 73415071, 79704586⟩), (6,⟨rootShift (F522*6) 0x8c2ff16ea1e7fb3d467e4ac292bd92f3 1957 4, 40375292, 130608761, 3762305, 12170562⟩), (174,⟨rootShift (F522*174) 0xd041ca32a20cf0c6a0130261665393ff 1960 4, 60952845, 61542991, 137935111, 139270600⟩)]
private theorem check522 : (certs522.all fun (r,w) => w.check (F522*r) S522) = true := by decide +kernel
private theorem sBound522 : T522 < (S522+1)^2 := by decide +kernel
private theorem matches522 : (certs522.map Prod.fst) = cores (exps522.map Prod.fst) := by decide +kernel
private theorem T_eq_522 : divProd 522 = T522 := by decide +kernel
private theorem fact_522_checked : F522*T522 = factorial 522 := by
  change F522*T522 = factFrom 1 0 (500+22)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_522 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 522) : factorial 522/Q+1 ≠ y^2 := by
  rw [T_eq_522] at hd
  exact exclude exps522 certs522 fact_522_checked (by decide +kernel) (by decide +kernel)
    sBound522 matches522 check522 hQ hd
private noncomputable def F523 : Nat := 0x27f2ae14fe9f1e999d38c5208e996918c59e6301693b90ac52128f049d54d73c4e7c70d780d0765b43d573b7befbae85bb9429c1fd1d2ed5d0d40ce4120bb8b72ebdebc7d94410da4bce60046ca195a2a41e3a370a09b3170d19a6d93a535a10cbaba1aeef589aa90cdf02001f3b90e47ea8f5a4036b888fa5eeb8af92c1b31b22c526b13c55f24345aa98b1dbaf5eccf8bcebd468621ed4558229908825b9a68314851110c750a24df8fcb618a820fdfe7111a0b631a89b7003e9d2edfdb3ef41d4b4bb5c1bc48081bb5ff29c14cf630c0b983a1705b2e9846221be60b581c33fb03eba7b2ecb245771cf6d1831762dd6409c5461e029edfed3a85643d820bfdf57a84c9d71c485e875f1c8817d46d1c843d4c618c45e483dcf3e32e1794a336f0d03879636837de3aa62a916f9ed111e0174b21e47543ba88d3f7737496c66b5022573098efca7e322c0cbac9896b286ea5189c2c3ca7875d26a05b79696f047945b69d19c6492cc524a1572123d14501ef9b938edd1ee208c35567666176d7d4efb8ae757623e329d8335e705ac90a45566776a5db0e622a0c87649b5d4ce298ffde9f961515d73ba2c2be372aa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T523 : Nat := 523
private noncomputable def S523 : Nat := 22
private noncomputable def exps523 : List (Nat × Nat) := [(523, 1)]
private noncomputable def certs523 : List (Nat × Gap) := [(1,⟨rootShift (F523*1) 0x144072e000f6bfeacbae9cdaf79b206b5 1983 4, 5, 7, 13, 18⟩), (523,⟨rootShift (F523*523) 0x38accead5ef67341864312293856dd88f 1988 4, 7, 8, 15, 17⟩)]
private theorem check523 : (certs523.all fun (r,w) => w.check (F523*r) S523) = true := by decide +kernel
private theorem sBound523 : T523 < (S523+1)^2 := by decide +kernel
private theorem matches523 : (certs523.map Prod.fst) = cores (exps523.map Prod.fst) := by decide +kernel
private theorem T_eq_523 : divProd 523 = T523 := by decide +kernel
private theorem fact_523_checked : F523*T523 = factorial 523 := by
  change F523*T523 = factFrom 1 0 (500+23)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_523 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 523) : factorial 523/Q+1 ≠ y^2 := by
  rw [T_eq_523] at hd
  exact exclude exps523 certs523 fact_523_checked (by decide +kernel) (by decide +kernel)
    sBound523 matches523 check523 hQ hd
private noncomputable def F524 : Nat := 0x137ab4af955a85dfa5d382ce5010ce63b473d6b63c0e115961c40a7c4e3592871cbd263dcad7d4276e2f8b9f0252d5b81e3ebac08a75ab1a67d3c67f972ffa1eef8b492826c10443b810f975a9f8004956ef028133c7ce71a9fd155ff1b77ab2756c51c37002a11254c5b5f0b1c56b7425985da4a2005f784d736018fcd6ce58ec6be3aafda1a6ed434fae1ee7be4f31b867b27fa68e08db6acf7bc0289c3bcbd4cf18aecd1f7a46669d1f7f9806338fbca5f11d8a697492252ac473717f65003c06a2bedc229a80ddbe585895bdae164f894d13e5b189b4ebdd90ca25b302b965edc92b6b47b3be99a7e64927f2499681ec28b9aadec4dc4b63582028b8458d9473b84baac49ff936dc33d7c0c28273de518ec2f6315be79d9c1dac3d8d69cd44dfb9669e2094221dd516da68db21726ce15e3dd268723aa8340c452bb611aec70a5eba7196bd768c0606cd7040243f9a3bb07a8c68d6d8a7d78331a4cf4533183cc3f53e651ccc58f31faa07bcdfa6da3a651802570e1191d14b47f3711b47f61857737b9f0a90fc24c4637fc309fd9546543eb44e532f9c2b9ce596cae712ea183cae89256a12affad4cfc0317800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T524 : Nat := 143877824
private noncomputable def S524 : Nat := 11994
private noncomputable def exps524 : List (Nat × Nat) := [(2, 6), (131, 3)]
private noncomputable def certs524 : List (Nat × Gap) := [(1,⟨rootShift (F524*1) 0x1d006dc2b7981cfa87b4524b17d4735d1 1979 4, 1185, 2713, 4702, 10765⟩), (131,⟨rootShift (F524*131) 0x1445671eea7716c46962cf3b3aadce810 1982 4, 9271, 10994, 1173, 1391⟩), (2,⟨rootShift (F524*2) 0x1481dd29ae6db972495662e8524b46b3e 1979 4, 7761, 9613, 4639, 5746⟩), (262,⟨rootShift (F524*262) 0x1caaec80ed81bc3e1fdde9a11b16e2b4f 1983 4, 3571, 4531, 8589, 10898⟩)]
private theorem check524 : (certs524.all fun (r,w) => w.check (F524*r) S524) = true := by decide +kernel
private theorem sBound524 : T524 < (S524+1)^2 := by decide +kernel
private theorem matches524 : (certs524.map Prod.fst) = cores (exps524.map Prod.fst) := by decide +kernel
private theorem T_eq_524 : divProd 524 = T524 := by decide +kernel
private theorem fact_524_checked : F524*T524 = factorial 524 := by
  change F524*T524 = factFrom 1 0 (500+24)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_524 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 524) : factorial 524/Q+1 ≠ y^2 := by
  rw [T_eq_524] at hd
  exact exclude exps524 certs524 fact_524_checked (by decide +kernel) (by decide +kernel)
    sBound524 matches524 check524 hQ hd
private noncomputable def F525 : Nat := 0x49af02aa893833e35f7daf1aa333dfd525d49c47337b7d88cc3b344d5acbaae77b5cb596f2fc1530cd86c0d44802af2a6f3bc327282393741be111e8b1e9a8b7edd1e09f0a508bba93ad179aac8042c696466d01bafadc44f60545f5adaefac10b4a67efd302a648c1c68333045aefaad53ec4d473f4d88421b1f825cb18d8af8f58956d2ef313d581b6b7ffe62ccc0ad04b3ad3fd002285afb8124f31ce3a2065350cba1cabf516f4645ab6613bb725d0aab2d129f6380959cfd4b52816aa921e382fbf658b889db1c76a71d40ec1427bba5efeec04e2dc14c65ff3df15f2883cabac08df30c7a807fb8f9615d9218cd65a3100e57f132c2b00b81835e7a5288a1adc8d7d129ff96ef9fbddf537a905bd850c29217ff4623d930fcb7586db95ae0fb96c9ad337c95215eaf9fc2ddf0862f530c2fc86db51f6171af3cf90bdb24e3071551efbb99136f1ca3daaf72b30b1d3c89ff9f683f62244614c6a83eb6b7a657c4b4f12d02335a4f3acf7d658ce0a17907ea6055c10e087ccd9f012a5c7d9df23d99fe0bcd93fcb62a3e1809bc30bd6768f542640909f376ee184a2aa1af1a2aec83a89f41f421dff20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T525 : Nat := 20938994384765625
private noncomputable def S525 : Nat := 144703125
private noncomputable def exps525 : List (Nat × Nat) := [(3, 6), (5, 12), (7, 6)]
private noncomputable def certs525 : List (Nat × Gap) := [(1,⟨rootShift (F525*1) 0xee95f140846d06ece319a765a20fd0ed 1970 4, 117788801, 118029893, 60489561, 60613372⟩), (7,⟨rootShift (F525*7) 0x168b52b52d6a31f7265c570ed5f5f7bde 1971 4, 17431303, 45142484, 39767119, 102986365⟩), (5,⟨rootShift (F525*5) 0x1aacb8b7ddaeb08138389fe90bc712565 1971 4, 33665921, 63179856, 74656710, 140106079⟩), (35,⟨rootShift (F525*35) 0x142a073de48461cf40ed62d292c49fbf9 1972 4, 56671677, 101716168, 36040597, 64686835⟩), (3,⟨rootShift (F525*3) 0x89bf5dd1afeac5fb0f8f927ae7ff4523 1970 4, 103383347, 139645870, 24223288, 32719797⟩), (21,⟨rootShift (F525*21) 0x1a08265d80848efee47640deb402c4daf 1972 4, 31352205, 42214303, 96396022, 129792813⟩), (15,⟨rootShift (F525*15) 0x1ecd20e289246695f3bbcf97146227014 1972 4, 89292062, 130660831, 55113687, 80647708⟩), (105,⟨rootShift (F525*105) 0x174898cabbb4fe0aef59a025d92e0e80d 1973 4, 35109205, 141803803, 1068982, 4317549⟩)]
private theorem check525 : (certs525.all fun (r,w) => w.check (F525*r) S525) = true := by decide +kernel
private theorem sBound525 : T525 < (S525+1)^2 := by decide +kernel
private theorem matches525 : (certs525.map Prod.fst) = cores (exps525.map Prod.fst) := by decide +kernel
private theorem T_eq_525 : divProd 525 = T525 := by decide +kernel
private theorem fact_525_checked : F525*T525 = factorial 525 := by
  change F525*T525 = factFrom 1 0 (500+25)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_525 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 525) : factorial 525/Q+1 ≠ y^2 := by
  rw [T_eq_525] at hd
  exact exclude exps525 certs525 fact_525_checked (by decide +kernel) (by decide +kernel)
    sBound525 matches525 check525 hQ hd
private noncomputable def F526 : Nat := 0xa6bb9f6492e02542a7b3adb7846152e3ed814acfe288300ba2eac15375774f72c48d2986fb9f4488ec48ee9ba072bfc0a0c01744858b6ef07b9dba02c128d7257f20d7f084403e3981fed5c0062a58566df51e588900de9d684636e98021311072f547d0ad5f0174e5c97eb176634b3a3af5b2bae8b0ff2e0d90df9d651dfae9872297f406370cc1a3fe2c38be8619b3fbd7abadd70496e77c7d7098d2c1d5ca58544e6af0f50f9685ab88b49ec63389afb8addab3c1ae5282c7d6374f85261402a3e25117dbe3827ee31a52f0ac480e8c8d066fca09969ad3c256fdd1e8991235d268de976eb36e688a7c546a895eb8ec1179d04ee3165672134febac2d66a85a81d2e3e9b8dd87bf1a66059fece0f392e949555556f492291da1ee9d23707d363c6955b2536e29e70681bce95511404ac7a8ffeb30fd446b6d724d8670e5b93c8489d5e5d4035bdae2ad6f02eb0d2d34cd0e5dd5384f105b53a48c5a7a9bc907a7663e75b62276b7f2a9dd49c0bd57883428b25b0a82643f1f4e597029137813ca891f0b0bd15a1805dd83fab7de8bf7a96f3299a5e26362e3bcd1130f962455ea01be938cd339aad258fb5c2cb74c470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T526 : Nat := 276676
private noncomputable def S526 : Nat := 526
private noncomputable def exps526 : List (Nat × Nat) := [(2, 2), (263, 2)]
private noncomputable def certs526 : List (Nat × Gap) := [(1,⟨rootShift (F526*1) 0x27a6c6d44cc6ee9b466d460fa96ead6b1 1992 4, 109, 405, 116, 431⟩), (263,⟨rootShift (F526*263) 0x271ec77e05fc9e16f1eff41d611c9916f 1996 4, 35, 229, 59, 386⟩), (2,⟨rootShift (F526*2) 0x38135db522854924674a77ee3591b5fd9 1993 4, 355, 372, 188, 197⟩), (526,⟨rootShift (F526*526) 0x37530962c1c1fb32fec52c4bb16232d3b 1997 4, 151, 471, 42, 131⟩)]
private theorem check526 : (certs526.all fun (r,w) => w.check (F526*r) S526) = true := by decide +kernel
private theorem sBound526 : T526 < (S526+1)^2 := by decide +kernel
private theorem matches526 : (certs526.map Prod.fst) = cores (exps526.map Prod.fst) := by decide +kernel
private theorem T_eq_526 : divProd 526 = T526 := by decide +kernel
private theorem fact_526_checked : F526*T526 = factorial 526 := by
  change F526*T526 = factFrom 1 0 (500+26)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_526 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 526) : factorial 526/Q+1 ≠ y^2 := by
  rw [T_eq_526] at hd
  exact exclude exps526 certs526 fact_526_checked (by decide +kernel) (by decide +kernel)
    sBound526 matches526 check526 hQ hd
private noncomputable def F527 : Nat := 0x155ef16df9d35f3c2a94d706c6e43018ed500243d594e32fc8a10150c3241b66a62a52ae108af25eca02342c6cb126e2d665349f2d4b206352df748220558035c409f4779ee8d0248041a8776e4cf998c832f416da872ea0dd85f3c70459ee86488c78cc1fcafa03f48d2d13f7998cac0f95aaef0a1a6108ac3846818e0f4c6eac5a845b9f5d2d2ce4cccebad0db5000d1bd0b944e561a1d456ac35f2d9b0dea4d58637128e0bd20a2d41942feca02b5147c4912b1d87e0c501e5600c508d2a8bb1873dd018a6185d9d7e6a5968d92d1fd73cfe1e611f27b091ae63f6f7af5ac4428d4c0774b81636f88060724fb4c0bebe2ceac34f524ccce502d2ccb803931d115a58f070f252a35be1ba594db7ff35d37088020393469c5a0aecf9fddee13fcfc010d2e921c31951791dc8c4bd37d1948008a98e6757e9ec5f3302b4f663ddadf7f9ab6eed3ee7445f26f84886f97767290cec7feee6937308a44ccc96d836195bd8e626178fb5ca0af6f78da2882fb8e571004a24f0091b3a003ecfbd8753c950edce6cfdb9332f46fd1704be40eb8977374c8f462cbad563d0d8f12d5893cab246342329cfdf747d6b91834eccc357e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T527 : Nat := 277729
private noncomputable def S527 : Nat := 527
private noncomputable def exps527 : List (Nat × Nat) := [(17, 2), (31, 2)]
private noncomputable def certs527 : List (Nat × Gap) := [(1,⟨rootShift (F527*1) 0x37607e448632d153f356516c3474c5f8f 1997 4, 301, 373, 347, 430⟩), (31,⟨rootShift (F527*31) 0x27c8b18259c54027bb6385799989a223a 1999 4, 311, 435, 153, 214⟩), (17,⟨rootShift (F527*17) 0x35b937f569a26fa3a364bf0da2e48df04 1999 4, 139, 457, 73, 240⟩), (527,⟨rootShift (F527*527) 0x26989a9a162bbc7419b935987dfcc40eb 2001 4, 283, 500, 30, 53⟩)]
private theorem check527 : (certs527.all fun (r,w) => w.check (F527*r) S527) = true := by decide +kernel
private theorem sBound527 : T527 < (S527+1)^2 := by decide +kernel
private theorem matches527 : (certs527.map Prod.fst) = cores (exps527.map Prod.fst) := by decide +kernel
private theorem T_eq_527 : divProd 527 = T527 := by decide +kernel
private theorem fact_527_checked : F527*T527 = factorial 527 := by
  change F527*T527 = factFrom 1 0 (500+27)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_527 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 527) : factorial 527/Q+1 ≠ y^2 := by
  rw [T_eq_527] at hd
  exact exclude exps527 certs527 fact_527_checked (by decide +kernel) (by decide +kernel)
    sBound527 matches527 check527 hQ hd
private noncomputable def F528 : Nat := 0x22542866068392a0a6b8246879f1822254e419809674f8337a40d063b98771cbec5bee6b45d722deff82c4c5931115e6903aef9d58de981cb0204ee6f2842395b1b93f1f3908e863deeb5c40564c40bd84dc5b0c82f5e320cc0ae99475d37a90b9214ed0cf71951944e27e7f417e8e1e08160877ff883207ca2afa6101a6ce3d23c35a153123d1b464ccf39439cf71953f07d9b2634959a4b17889442f3b0cea13abb322977cfb3e522b80e9c0773e9bfd4d3245138886a03428097d385723b6bf0e31761532ea54625db5c7c81a9361c5a7fb1817872e3acd7022c42ce760dbd04afca7ce0f44f040940248c39a651f414359b28a21cbed26805e0cf70ef0f3318c830eca772b7800bed931298e6ed728a68c5484c0301f4a28e9d0de6b9d83e64b562ed0c9662c95740c9d73998a47bf999a81a4d84427e64256b6a01496a1436b0c4c181428ef870ec0d87387c48eb10469fbc43bb06f29e24523991c9ad4efc957108745add900ab1e4f12ed0cc1227c248ce1633658a03b5836f82435e4658313f11da36b53980d8aea426d62095a4675fcde8bacbef5f60d2102d0893224366a4a43539948b1ed8d024caee40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T528 : Nat := 1683988903155628637813735424
private noncomputable def S528 : Nat := 41036433850368
private noncomputable def exps528 : List (Nat × Nat) := [(2, 40), (3, 10), (11, 10)]
private noncomputable def certs528 : List (Nat × Gap) := [(1,⟨rootShift (F528*1) 0xaec58ba1de87888725b284dfc9d46298 1965 4, 28155925059197, 37387224437820, 21782647910612, 28924382508187⟩), (11,⟨rootShift (F528*11) 0xd2c855873cd60d10b1ddab5da7661b7a 1967 4, 26088439878299, 29088304816849, 36524042326876, 40723879285377⟩), (3,⟨rootShift (F528*3) 0xc9cf162bceef3ac8f250a96a9f166bdc 1966 4, 19214366032525, 31810936746589, 9816277376559, 16251640995290⟩), (33,⟨rootShift (F528*33) 0xf36406de5b7d98ce905178e48542615f 1968 4, 16019841724825, 30508915747629, 8936135926919, 17018384000714⟩), (2,⟨rootShift (F528*2) 0xf72a19b140b17bbd71596856f898273f 1966 4, 13045269184257, 31237531414537, 4142374481947, 9919117128434⟩), (22,⟨rootShift (F528*22) 0x950bb7d8e8f4aaf33ee6d98b0a345ab4 1967 4, 27120892833464, 32392761474887, 19966253224663, 23847374134220⟩), (6,⟨rootShift (F528*6) 0x8eb351a1dd451dd75d2ce984ccc06abf 1966 4, 12583554532303, 23210243734041, 10551037438670, 19461285757523⟩), (66,⟨rootShift (F528*66) 0xac1a6da4af2b6522047d67f9043cce32 1968 4, 12295421409789, 16362895416422, 22985790841010, 30589768260871⟩)]
private theorem check528 : (certs528.all fun (r,w) => w.check (F528*r) S528) = true := by decide +kernel
private theorem sBound528 : T528 < (S528+1)^2 := by decide +kernel
private theorem matches528 : (certs528.map Prod.fst) = cores (exps528.map Prod.fst) := by decide +kernel
private theorem T_eq_528 : divProd 528 = T528 := by decide +kernel
private theorem fact_528_checked : F528*T528 = factorial 528 := by
  change F528*T528 = factFrom 1 0 (500+28)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_528 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 528) : factorial 528/Q+1 ≠ y^2 := by
  rw [T_eq_528] at hd
  exact exclude exps528 certs528 fact_528_checked (by decide +kernel) (by decide +kernel)
    sBound528 matches528 check528 hQ hd
theorem band_519_529 {n Q y : Nat} (lo : 519 ≤ n) (hi : n < 529) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn519 : n=519
  · subst n; exact exclude_519 hQ hd
  by_cases hn520 : n=520
  · subst n; exact exclude_520 hQ hd
  by_cases hn521 : n=521
  · subst n; exact exclude_521 hQ hd
  by_cases hn522 : n=522
  · subst n; exact exclude_522 hQ hd
  by_cases hn523 : n=523
  · subst n; exact exclude_523 hQ hd
  by_cases hn524 : n=524
  · subst n; exact exclude_524 hQ hd
  by_cases hn525 : n=525
  · subst n; exact exclude_525 hQ hd
  by_cases hn526 : n=526
  · subst n; exact exclude_526 hQ hd
  by_cases hn527 : n=527
  · subst n; exact exclude_527 hQ hd
  by_cases hn528 : n=528
  · subst n; exact exclude_528 hQ hd
  omega

private noncomputable def F529 : Nat := 0x81f128a3fde95771c2b3b305e505c0bf6612e97b26b3c19cf881e975ee67e15a30507f139a2e2652ffc6213b9a74d02a83ceb4478da4cd4a516ee9b5464693188b56b171ae066f180f801d41bad0ca99ebc7ef5ebcfcf230f2e01ee1166777c239512be74020e8f3656eeada32893d45bba898ecbabb389c883e0751933a37e912db02f8294e4f648ab5af48064c396579315cf5c0777489a28fdcf192f74fc41d95ec2d69c9aadda4e217cf3a36c504816a5a3e12e2c4685dd84ad858bb1d45315eedd6e594192017a05a192c9d5164716a3803931d77e339afe81e4505a7939bb8f942d0b0a3de306ce9d9448eb7155344688bfacfc83077e1034d1d67754e42879159f1ba9c5343f43bbe249beb050f9a1d42a8790bf5ca39a5c33cfe0b48a9949dbd95dd0eee1746e710822c07483e42ee7a5eaa1366e9b85300c085b1effc5a6abdb1c10db2a7eef919e378dbedc9e0d5b752c59f71b3061b1e9c66b220dc275ba235fe9873e7e6e7c6d13030e213bd8fb2abc9ac796e381310600720a84f34cfa854ede21fd6cdc995c7b475f075f2354c757fe5197c1c635e0fc3695fa820221acad34744a8adb713f38553d159d00adbc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T529 : Nat := 12167
private noncomputable def S529 : Nat := 110
private noncomputable def exps529 : List (Nat × Nat) := [(23, 3)]
private noncomputable def certs529 : List (Nat × Gap) := [(1,⟨rootShift (F529*1) 0x59d4ad91f48b23d09868eb48bd8d2e52e 2008 4, 64, 67, 43, 45⟩), (23,⟨rootShift (F529*23) 0x4aec8e2c1e1cc401e653c3146c77e4679 2010 4, 59, 97, 14, 23⟩)]
private theorem check529 : (certs529.all fun (r,w) => w.check (F529*r) S529) = true := by decide +kernel
private theorem sBound529 : T529 < (S529+1)^2 := by decide +kernel
private theorem matches529 : (certs529.map Prod.fst) = cores (exps529.map Prod.fst) := by decide +kernel
private theorem T_eq_529 : divProd 529 = T529 := by decide +kernel
private theorem fact_529_checked : F529*T529 = factorial 529 := by
  change F529*T529 = factFrom 1 0 (500+29)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_529 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 529) : factorial 529/Q+1 ≠ y^2 := by
  rw [T_eq_529] at hd
  exact exclude exps529 certs529 fact_529_checked (by decide +kernel) (by decide +kernel)
    sBound529 matches529 check529 hQ hd
private noncomputable def F530 : Nat := 0x2b7f63f1070fbfe95e7dd0bd90b0d90d82a68bcbfd9f6009cc7488825bc56fc685fd49cb711b03a2645fb475b146e554a8ff78b9bb9a9d944bcaf73a41bdb993345892f37dec1852dbf3ecfaf5ed8dd591e7f453f24fbc287aa3861e1409e73f3fa1b158231197af799d0465c69be74ad461d30fa5dd579506909ca04a1cd170c910886ef700c96106b53aaa8f3645c61e8ce8e21d00643f7b22efc22dd88169a00a73f34807a933b714afaf119cb99c75c7319a5ea383b03f87de46fe8d9096fa9e64cb8ea6d8f1bc688c9c90a6262909e9b2b0a6ae55e86073055ba2da50fa04792b4b56350269171201c2e8bf8b6f5f3ddc5c91f3f1f3e0055f6e48171780ce0b5fb7b4a002b09ceab6a032893b502f15b91103a0549e489e1bdbaa7d0e5debf43c87b5a3275e4134b9585e8e12fcedd12f609adf99fcb14c437d5c8aafa5a89062241c92e939462e456a5b8bc7c78af3a705bbdce9aafe22488551195dcdf085c8229e6c12cc364c429abfb9235960f5ee08f2994e6795367c6535934c19d4e9a0e931e38312e51a1684ec1990c4b794419b6fa3fdaddcbe9615d8fac17a9bd7553e2516e8279a612120e86058d7d0e51880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T530 : Nat := 78904810000
private noncomputable def S530 : Nat := 280900
private noncomputable def exps530 : List (Nat × Nat) := [(2, 4), (5, 4), (53, 4)]
private noncomputable def certs530 : List (Nat × Gap) := [(1,⟨rootShift (F530*1) 0x26d0d08d86f7d2fc84b05fff42a5fd5ca 2001 4, 103025, 145694, 117529, 166205⟩), (53,⟨rootShift (F530*53) 0x554ed2cd7985858f0f5a40462136ae566 2004 4, 78683, 219784, 65728, 183597⟩), (5,⟨rootShift (F530*5) 0x22b7c1d964c5e220dd019401a88427966 2002 4, 138267, 275074, 24907, 49551⟩), (265,⟨rootShift (F530*265) 0x4c4d3ccd87f086d3d98d33b7160fd6419 2005 4, 90477, 196589, 123242, 267781⟩), (2,⟨rootShift (F530*2) 0x36e4c72ed42c150e383c161b9a1486a81 2002 4, 33754, 226897, 9589, 64458⟩), (106,⟨rootShift (F530*106) 0x78a4c2a36c643b617b51cd66e656e4486 2005 4, 24174, 64979, 90719, 243850⟩), (10,⟨rootShift (F530*10) 0x62325fa4d49565dfd7f1d330f47b06bc3 2003 4, 57177, 70147, 216748, 265915⟩), (530,⟨rootShift (F530*530) 0x6be82b5e25cd9a4b1575da593d9bf9a5d 2006 4, 34812, 151237, 41473, 180175⟩)]
private theorem check530 : (certs530.all fun (r,w) => w.check (F530*r) S530) = true := by decide +kernel
private theorem sBound530 : T530 < (S530+1)^2 := by decide +kernel
private theorem matches530 : (certs530.map Prod.fst) = cores (exps530.map Prod.fst) := by decide +kernel
private theorem T_eq_530 : divProd 530 = T530 := by decide +kernel
private theorem fact_530_checked : F530*T530 = factorial 530 := by
  change F530*T530 = factFrom 1 0 (500+30)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_530 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 530) : factorial 530/Q+1 ≠ y^2 := by
  rw [T_eq_530] at hd
  exact exclude exps530 certs530 fact_530_checked (by decide +kernel) (by decide +kernel)
    sBound530 matches530 check530 hQ hd
private noncomputable def F531 : Nat := 0xb9bcd7cae5508bfe5aac26f47425236467f5f4b36fb9d9e69e2257a4317cc5799b52e792fcde6ba78af57a052227b9e27f35e149dd0ac770190481c0b617e3303d611e1f90d77ca89e3bc9006754413b18e2e8f7735bd9cf3b4247b29a290a0f2dcd03644db2400d112b90fc817700a568edb74793a648fbb5ddd50e2b23bb1bf4fa4a871064aa57d8cf7737af0596acd482fb097d2bd82258dbac2d06dfee9d840265239e16f826406335e62d49c5c9b28c58476c5323d417cb4abc28c83da1ca21805ce52a3b9c3fb9c0f99ea656325898568df0c764ee253bb03babaa457a86db47174d0c8501958117c5d7bc32aeb7dc75c3f3648bab431265675d95c8d2f022e7f84d3ba62934507c1c68f0fc52867f374812430b10a9dc175b0df6a79fc4de91a966a1cdefb49cf8bcd043e31eb2d681a15345023c82f0ac02395b833b190447dd2d9620f7bf80d9d771ee675d44a54ba1b6800f348906e5df8f79f4d35c4b7fc157a7ce4ef6856c49e55137b988ec705c1d4625ca55120a4da8fef27002fb817aeb7664e3f3e242da58f63b57aea6b9f97597d291938823e426312bb1a5374159aa7cbd5665b1d20a66ffefab5eba79814800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T531 : Nat := 149721291
private noncomputable def S531 : Nat := 12236
private noncomputable def exps531 : List (Nat × Nat) := [(3, 6), (59, 3)]
private noncomputable def certs531 : List (Nat × Gap) := [(1,⟨rootShift (F531*1) 0x4b22e65874c17e838093c48b78a1c1b9d 2010 4, 2275, 2799, 9799, 12056⟩), (59,⟨rootShift (F531*59) 0x4e415d80f561367a167cbb96f001ce572 2013 4, 496, 1351, 4359, 11873⟩), (3,⟨rootShift (F531*3) 0x56c28c94703362fd6b7b961fd309b7bdf 2011 4, 10685, 12207, 7238, 8269⟩), (177,⟨rootShift (F531*177) 0x5a5c89a2ae688e0c7e3d0a15f160832fb 2014 4, 4306, 5611, 6035, 7864⟩)]
private theorem check531 : (certs531.all fun (r,w) => w.check (F531*r) S531) = true := by decide +kernel
private theorem sBound531 : T531 < (S531+1)^2 := by decide +kernel
private theorem matches531 : (certs531.map Prod.fst) = cores (exps531.map Prod.fst) := by decide +kernel
private theorem T_eq_531 : divProd 531 = T531 := by decide +kernel
private theorem fact_531_checked : F531*T531 = factorial 531 := by
  change F531*T531 = factFrom 1 0 (500+31)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_531 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 531) : factorial 531/Q+1 ≠ y^2 := by
  rw [T_eq_531] at hd
  exact exclude exps531 certs531 fact_531_checked (by decide +kernel) (by decide +kernel)
    sBound531 matches531 check531 hQ hd
private noncomputable def F532 : Nat := 0x2ac443bddb6c1db58f73d36cac0b6811f6f47ffb336d546ac4b26effbcbb570ff8c42801e463ef8694dd7c5d6329aa69e1188ba748a0ad5d6de4d4a6b52fb6555e09c16eb905b10eefa1779b33c5046495e4d95e965894bca1a2448fdace7ec40444fecdab6a80f6f7eed8a48f79d3a9fcdd5c4015bd7baab71ad6ec59a7a2f58b36f91d976b128f32a1ad7ce91069a133259dd06f1967a0c4024d0563984c8a1c101e5aeeb1613b6b74b937b9513d0ddd63e5b432fb67a6dd6f8bd29580bd93612b4ecb3bd6146241994cc568f188cf5a80699aea1488625e99452a072e755d044a64cc1545874ad03df919140111871d6dc0b8bf8361ee0a6840b7a0ceb615dd82035661594cd12ab640d2d680e7efaeab6c00406250c3deb2210c56d3a54dff148bd9e765885f22cc0804c9ddbad6c0661411a65f921f0a07923284e2b18bf4c1c8ad5fa50e68e08d7e894ef5ded329e7d7eb3cc86971617638e8d3a8a892824abb475f5e18b2ffbd01fcc37c3c364ed4dbd127629f9649e91ffed89bda5fdfcaac16a58237c97038a7febc70b3c0b78a7eef98021c64fd83a81d316fd5b2c8cd38eb8b29babe933644fae455fe518727aaae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T532 : Nat := 22670953897037824
private noncomputable def S532 : Nat := 150568768
private noncomputable def exps532 : List (Nat × Nat) := [(2, 12), (7, 6), (19, 6)]
private noncomputable def certs532 : List (Nat × Gap) := [(1,⟨rootShift (F532*1) 0x27255fbe91bf3baa5639c79817873cc33 2001 4, 39832187, 54636530, 85935686, 117875217⟩), (19,⟨rootShift (F532*19) 0x47d87ca9eb4daa2a2a34aec16bf515af8 2003 4, 61368046, 147325879, 48383311, 116153508⟩), (7,⟨rootShift (F532*7) 0x765dc9683c701f92ab0e498873aa2b8b0 2003 4, 65718873, 126738200, 20030936, 38629463⟩), (133,⟨rootShift (F532*133) 0x6c9ed39a82b715a3a2b549b8fa556df94 2005 4, 15102745, 147777031, 13462566, 131728241⟩), (2,⟨rootShift (F532*2) 0x375c5cef511f9ec84b7854eac900f7130 2002 4, 66284875, 148547498, 2896937, 6492171⟩), (38,⟨rootShift (F532*38) 0x659ae78e553763dc504f25da9d46b3daf 2004 4, 57882274, 127536749, 13146909, 28967660⟩), (14,⟨rootShift (F532*14) 0x53b29950e6c155ea8920f89502c5a0068 2003 4, 140095540, 150016207, 559243, 598845⟩), (266,⟨rootShift (F532*266) 0x4cce65485d5a2737d843bc1774f283d28 2005 4, 6090242, 6642519, 134736033, 146954203⟩)]
private theorem check532 : (certs532.all fun (r,w) => w.check (F532*r) S532) = true := by decide +kernel
private theorem sBound532 : T532 < (S532+1)^2 := by decide +kernel
private theorem matches532 : (certs532.map Prod.fst) = cores (exps532.map Prod.fst) := by decide +kernel
private theorem T_eq_532 : divProd 532 = T532 := by decide +kernel
private theorem fact_532_checked : F532*T532 = factorial 532 := by
  change F532*T532 = factFrom 1 0 (500+32)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_532 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 532) : factorial 532/Q+1 ≠ y^2 := by
  rw [T_eq_532] at hd
  exact exclude exps532 certs532 fact_532_checked (by decide +kernel) (by decide +kernel)
    sBound532 matches532 check532 hQ hd
private noncomputable def F533 : Nat := 0x6766dc50f0c8d553d6f533c7d24b559c23f28fc777a2866bfd310adb9b5d89b38e15442c7f8c0154575502d61c3c1ff0d7d80b47e0e39c203b9d12986fba42aa70d1d9bac92b3b4daf539a0718ede16e858f82872b1d8a2a77cd32f89b648acdf3c6beaca15296feb2204d325998960afee6324b3fdf11354530d83888ab4e33ad14827b258e0893e61d9a21af14024664f0292b09dfecce6bb9fefeb3622f6d8583ddf04a58db454035811f38def907f86070493894090b8044d28f10cb2e333c4e14c9adf286e6dae95fa249ac12b4b08e86ac85b8a8990e98248a18078ed3d167856d5762128c7b9dad1b0c481fa78c2759c6cc80377b8e0fb4d30cb937e2bce6829ac85f9900f62f9bc958f554e43229d56604b15454f710c8544720b6767ed2e1f3ca1d040ad0b425e66f61085b81f6948e8f3d5c5b6db9796faa7ed1d01e7f3a377cbac0dc3be72c1a393b239a58609aeb1fd48bfbda12a7e0f1ede165f054c37509db7d8cdbe40767ab02a3a52a22f58217bc0dc6164c9a4c15b208e105b07374cb96a309d5fb12076692564379a0506948bda79599f90d2a4be5ac3ada1786d778cb0e55263640a417c61356b35f17c419171526000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T533 : Nat := 284089
private noncomputable def S533 : Nat := 533
private noncomputable def exps533 : List (Nat × Nat) := [(13, 2), (41, 2)]
private noncomputable def certs533 : List (Nat × Gap) := [(1,⟨rootShift (F533*1) 0xc9672a1188a5ece50 2024 5, 1, 24, 22, 527⟩), (41,⟨rootShift (F533*41) 0xfba1825ca36127401 2027 5, 3, 329, 2, 219⟩), (13,⟨rootShift (F533*13) 0xdf6fc1d411b5607c1 2026 5, 366, 529, 247, 357⟩), (533,⟨rootShift (F533*533) 0x8b9467ae9b2dacbaa 2028 5, 37, 219, 86, 509⟩)]
private theorem check533 : (certs533.all fun (r,w) => w.check (F533*r) S533) = true := by decide +kernel
private theorem sBound533 : T533 < (S533+1)^2 := by decide +kernel
private theorem matches533 : (certs533.map Prod.fst) = cores (exps533.map Prod.fst) := by decide +kernel
private theorem T_eq_533 : divProd 533 = T533 := by decide +kernel
private theorem fact_533_checked : F533*T533 = factorial 533 := by
  change F533*T533 = factFrom 1 0 (500+33)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_533 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 533) : factorial 533/Q+1 ≠ y^2 := by
  rw [T_eq_533] at hd
  exact exclude exps533 certs533 fact_533_checked (by decide +kernel) (by decide +kernel)
    sBound533 matches533 check533 hQ hd
private noncomputable def F534 : Nat := 0x3162aa8fa0ff843c0fc29cf0111be61cbc4682ae42e4b526aacb7a45f3c1a3851f3296643292a5866e1ec12ac1b6cf9603fe6f91ef2e8b7202ad66b82827c9d62527dd412ae5425bc793deae586357ef67376ff57b208bab0bf683724d61bf815f8b1839498b53db068ff5202b489b29690b02756d261ac017f98c81ba95beaf980431e35cd82db4916ce257ad42fc1bbf40a1a43df30bba41aefd8febd78535d93e2fc36d1671667c8dac3612abf8bfa55aef0aad89229b1c055ba361e74fed749c7efec3c68546eb17fb120192eb701ea6bc778a10504bae1f2ebdb86d7d230453f4179c3cdc0d1c1372360498f3ed42fc444417fe5067ae4f0c7e0a53976260d6384df358629e1794442ace9c5399495260b7a74bd88a11954243fa6d61e38ed970d4683837762fa7f3ed27dbd8dd5b56b0f7532f56c014f31ff99c8b762c9d76d65134ecf707a1cabc8b32022be17817079b0e57e20c5a9d6a1508b5392da1c28969852e86feede644477230ef827b16beca25fc36a6d2833b78b211b109a4ac71baa64537457b036ba49f39180a190c34ce564637b303f350743bf39c3c9d96e16c67de318088f8a640988dd53a10f3f034dff236400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T534 : Nat := 81313944336
private noncomputable def S534 : Nat := 285156
private noncomputable def exps534 : List (Nat × Nat) := [(2, 4), (3, 4), (89, 4)]
private noncomputable def certs534 : List (Nat × Gap) := [(1,⟨rootShift (F534*1) 0x91b6b9cdf3903e05f 2019 5, 13324, 27537, 127185, 262856⟩), (89,⟨rootShift (F534*89) 0xf7214be27708170f6 2023 5, 157741, 285084, 192, 347⟩), (3,⟨rootShift (F534*3) 0xa8417a4190191f63a 2020 5, 48, 203963, 35, 148723⟩), (267,⟨rootShift (F534*267) 0x8eae3c6550b8ae2f9 2023 5, 159748, 251725, 38561, 60763⟩), (2,⟨rootShift (F534*2) 0xce12054f18d739738 2020 5, 113151, 267574, 17527, 41447⟩), (178,⟨rootShift (F534*178) 0xaebf51f31592bc408 2023 5, 84160, 166179, 142219, 280820⟩), (6,⟨rootShift (F534*6) 0xedf3189d2872ea5fb 2021 5, 95693, 106202, 183555, 203713⟩), (534,⟨rootShift (F534*534) 0xc9c7e5f1ddeaeb6b0 2024 5, 46755, 239534, 32174, 164833⟩)]
private theorem check534 : (certs534.all fun (r,w) => w.check (F534*r) S534) = true := by decide +kernel
private theorem sBound534 : T534 < (S534+1)^2 := by decide +kernel
private theorem matches534 : (certs534.map Prod.fst) = cores (exps534.map Prod.fst) := by decide +kernel
private theorem T_eq_534 : divProd 534 = T534 := by decide +kernel
private theorem fact_534_checked : F534*T534 = factorial 534 := by
  change F534*T534 = factFrom 1 0 (500+34)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_534 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 534) : factorial 534/Q+1 ≠ y^2 := by
  rw [T_eq_534] at hd
  exact exclude exps534 certs534 fact_534_checked (by decide +kernel) (by decide +kernel)
    sBound534 matches534 check534 hQ hd
private noncomputable def F535 : Nat := 0x1bf64d69ef3f7c05c3cfed246840c36660cf7cebe0dce3ea8d4cae8af8df71cab0372177babd9102e85e1c3a1bf59cca7e11efb7e4b9fb9d0abdef5c8fd8ca3edc18dbc963b591f753acceaa6e84b7c245fc7c517197fe946e18d143c2bbed5afb2d724f58bc5a8b51e00665f02d6cf4081130525a4c849d5561be7a3ffae87fada73355be73e9d7c9bab8e0fa534f767e3ef954b2a9bdc5306e59556df399aae6e8b64d2080090d126f1886b0a32f6243d617a0fed94294a4c7dea0ef643cae0e8923816f228b4498a9633982187c741121898bcb75e64aff5117c21b90900d3756eb54e1c4db2b5538fc002738425131382e550d2044557fc94bde0e7a786a0d28e9e3768a4389f7c2ffa2ec4203ff1ff25aabd25a0769d321ab48e0bfd92411596577fa9e41e6d2541f55b1d41a3aeb12a2ee010fbf493f8af507ee47e1809f34beb2f56e689048475a82413354e05c4f88307d4773f0f259aab884712a1c7bb3d4bb473f67b8bb31b0be71437a3287e8a81d012ceaac57005f1030657a56c335e9c2fa99749e53d8b63a330f78c4f0500070e38e3268688ff174fc717288736deed3f152a710e352ce12218b74cb767c111a43852d611617c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T535 : Nat := 286225
private noncomputable def S535 : Nat := 535
private noncomputable def exps535 : List (Nat × Nat) := [(5, 2), (107, 2)]
private noncomputable def certs535 : List (Nat × Gap) := [(1,⟨rootShift (F535*1) 0xc1a61aef2abe2bd8c 2033 5, 183, 535, 13, 38⟩), (107,⟨rootShift (F535*107) 0x95c413bf3116f5e08 2036 5, 111, 374, 65, 219⟩), (5,⟨rootShift (F535*5) 0xad346d7bd8f3ea7f1 2034 5, 487, 492, 195, 197⟩), (535,⟨rootShift (F535*535) 0x85f46851a12225a5e 2037 5, 5, 142, 18, 511⟩)]
private theorem check535 : (certs535.all fun (r,w) => w.check (F535*r) S535) = true := by decide +kernel
private theorem sBound535 : T535 < (S535+1)^2 := by decide +kernel
private theorem matches535 : (certs535.map Prod.fst) = cores (exps535.map Prod.fst) := by decide +kernel
private theorem T_eq_535 : divProd 535 = T535 := by decide +kernel
private theorem fact_535_checked : F535*T535 = factorial 535 := by
  change F535*T535 = factFrom 1 0 (500+35)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_535 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 535) : factorial 535/Q+1 ≠ y^2 := by
  rw [T_eq_535] at hd
  exact exclude exps535 certs535 fact_535_checked (by decide +kernel) (by decide +kernel)
    sBound535 matches535 check535 hQ hd
private noncomputable def F536 : Nat := 0xd4e25424af3c70f76bd971f4fb7198dc6dee3a696882ec696e2237b9df0881884ce335af4c141556de1bc8b3c976c0b6f4253ccd37a9cb831a12cf0c31959c28c7c61c3e81550780e54af55440b2d987d7414120e057d1c5af27d74922718a88c62e2912b38a486dd1e5ca91c99fdf7df0071538327a941045edc91e5d2bb2561224b30372997be49913962a1149742650709b488f09c9ae92a374dac0b19376ec40c03182dad57c7c2e708e46e4a09e1219d197fe50f9f6236b532df69b17ad286122f0c0ac119ff1a8a289905f877ef9249025e810f04cf90c98802c9874b3569334cd1074fe31eb04d284641a54ad048509c31b02a89f00db9279432d5cf14f4d88ea7008a99482b58c568a6b2e034f8e6d6824b5cd426b75deec4206750b324f795d13dcbbadbee04461b6799c5c6031376b97dfaf8d3425b73d620c00f61f68c5fbb4e10ba0cf715b9a464018616f6a46bfdfd94858b38340be56df3b66daedf6078a4e02c62a7523259874ee5b3e2b46a89adf9965f4de23a375e29db696b12589a086cb5a9da6d31388c04219545c5c37419e41ea3ab57f96504f2663ed353ec78156d6752a7d41833edf22d3e50b08112d68dd6ee93a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T536 : Nat := 82538991616
private noncomputable def S536 : Nat := 287296
private noncomputable def exps536 : List (Nat × Nat) := [(2, 12), (67, 4)]
private noncomputable def certs536 : List (Nat × Gap) := [(1,⟨rootShift (F536*1) 0x8c5d6653479a7a8ea 2028 5, 18834, 100399, 36643, 195334⟩), (67,⟨rootShift (F536*67) 0x892fb53301269563a 2031 5, 41442, 141727, 45193, 154555⟩), (2,⟨rootShift (F536*2) 0xc681804f45551e84f 2029 5, 57545, 250611, 12421, 54094⟩), (134,⟨rootShift (F536*134) 0xc202c4601006c7ebd 2032 5, 149533, 181330, 163439, 198193⟩)]
private theorem check536 : (certs536.all fun (r,w) => w.check (F536*r) S536) = true := by decide +kernel
private theorem sBound536 : T536 < (S536+1)^2 := by decide +kernel
private theorem matches536 : (certs536.map Prod.fst) = cores (exps536.map Prod.fst) := by decide +kernel
private theorem T_eq_536 : divProd 536 = T536 := by decide +kernel
private theorem fact_536_checked : F536*T536 = factorial 536 := by
  change F536*T536 = factFrom 1 0 (500+36)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_536 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 536) : factorial 536/Q+1 ≠ y^2 := by
  rw [T_eq_536] at hd
  exact exclude exps536 certs536 fact_536_checked (by decide +kernel) (by decide +kernel)
    sBound536 matches536 check536 hQ hd
private noncomputable def F537 : Nat := 0x79e5496b4738639d5f52e30b208f47b95117f4b2b2fd6995e776d9eac95e7915a268a92d3e2fb8a3e352b8a3e8df269225fa34f14473fc4e0d2e82e64861c63da07410cff3a2fc140fdd1fd470d627b24c62fed6b2faff665324761a1988bf71b3d31e19a1bf2be8c2b0f193b8759e91df9da2f123df993b52b9664912923f16c0da520520c38ed0e9e22431f540b15d6f5fbb3e9221183a53af4bd4b62f139bb90618f42e03cc4e3ac53dc6812fcb089d8b863037ee8c3833e14d007f59a20e59ad5f82bc3402466bd8e228b8ce2907e96dfe37e9a6c2dadfe8389a71223bbcf5f29754ca97a41d160ca1ac4e4eed586ec3328f60e1710041ae7f7c8daab027473f22947aaadacd9e28495bd777db8486393de1bd1afcb7eae4d3a63f0929a4ce4cc34973d0a96e4d1ddb5d6f45ce445aadbfe6d7a680436f8482cbd706a37d195fa2e5d73cbf4f70d8aaa4e484bbf4017f31a7ac1b17d415d387a11507f22a32e4dfe42200a981fbb661a9bae1aaca942baf874fa83cbb37dbea0ba5fcb8a434203b7fd2f43c44a8bb1a4c18de5d650c83b8cdd8a183068024b23118bdc42926e953ddcce85b72e6c88e275477cfc9dd702eee5851861a04c9836a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T537 : Nat := 288369
private noncomputable def S537 : Nat := 537
private noncomputable def exps537 : List (Nat × Nat) := [(3, 2), (179, 2)]
private noncomputable def certs537 : List (Nat × Gap) := [(1,⟨rootShift (F537*1) 0xb97f1e27c2c0c125d 2042 5, 23, 228, 34, 337⟩), (179,⟨rootShift (F537*179) 0xddd5a948ea50cadbb 2046 5, 181, 523, 9, 26⟩), (3,⟨rootShift (F537*3) 0xd63166860e8353e5a 2043 5, 34, 247, 53, 385⟩), (537,⟨rootShift (F537*537) 0x801386b66750ca291 2046 5, 97, 334, 88, 303⟩)]
private theorem check537 : (certs537.all fun (r,w) => w.check (F537*r) S537) = true := by decide +kernel
private theorem sBound537 : T537 < (S537+1)^2 := by decide +kernel
private theorem matches537 : (certs537.map Prod.fst) = cores (exps537.map Prod.fst) := by decide +kernel
private theorem T_eq_537 : divProd 537 = T537 := by decide +kernel
private theorem fact_537_checked : F537*T537 = factorial 537 := by
  change F537*T537 = factFrom 1 0 (500+37)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_537 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 537) : factorial 537/Q+1 ≠ y^2 := by
  rw [T_eq_537] at hd
  exact exclude exps537 certs537 fact_537_checked (by decide +kernel) (by decide +kernel)
    sBound537 matches537 check537 hQ hd
private noncomputable def F538 : Nat := 0xff384bb939ddf58cecd7dce4f429ac9827b9a76dec16a986a354aa542afd582a2958ff32488fde4eae4147348e1869b538e31bbe9aecaacc744f2d56eb121576c0b037c22e5a221d44d22198f60b4d9fc3e4f2015881e754213e5e7b353699e4b2071ebb04298487373c0e977e5a4bd66a9034f27804e901b275860f03c71d8626aed1e79e27c909025969a57479b879760fcfdd3315eb9f0b569652d453800322ffc1e115053e009aa928574210c494b4b37fe85bfa4135d0e45724b945b0b4a6e93bc6fd62e4dc3138e333d685677b3304ae054d44576537e390e0bb605cb956b1c3e722fb6fb76008b431201d5e9730299d4942564b704d17154d23bb24b5108459eabfcd63d5a3e18d0f63932c7662e9a55452fdb41807c7741263c13fdceaa7d3abe89a20844121f513697a5cd1b365f30a047b7ee2216fda4f23185254e4514bfef96a34f38fe63657d615442ebb2437ef112253291815e7b29e4427ce46a717b2158900e2c1e94d981a9a34bc278f7d4ddd4f0e752fbdd3fced8cc6464cf7ce7affa992fb866777149c898889d762ec7ca84d925df17ca77a19ee33a8ba339b0ffc471de16dd3455e1743388b3bff21c1b1ce4df3ee2cf22f390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T538 : Nat := 289444
private noncomputable def S538 : Nat := 538
private noncomputable def exps538 : List (Nat × Nat) := [(2, 2), (269, 2)]
private noncomputable def certs538 : List (Nat × Gap) := [(1,⟨rootShift (F538*1) 0x80320a5a90a50420b 2046 5, 265, 333, 417, 524⟩), (269,⟨rootShift (F538*269) 0x1f43ce1217e98fac8d 2051 5, 279, 511, 184, 337⟩), (2,⟨rootShift (F538*2) 0xb54bb7c77135ff471 2047 5, 472, 517, 21, 23⟩), (538,⟨rootShift (F538*538) 0x161b8b75b8d1d90ba9 2051 5, 30, 169, 79, 445⟩)]
private theorem check538 : (certs538.all fun (r,w) => w.check (F538*r) S538) = true := by decide +kernel
private theorem sBound538 : T538 < (S538+1)^2 := by decide +kernel
private theorem matches538 : (certs538.map Prod.fst) = cores (exps538.map Prod.fst) := by decide +kernel
private theorem T_eq_538 : divProd 538 = T538 := by decide +kernel
private theorem fact_538_checked : F538*T538 = factorial 538 := by
  change F538*T538 = factFrom 1 0 (500+38)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_538 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 538) : factorial 538/Q+1 ≠ y^2 := by
  rw [T_eq_538] at hd
  exact exclude exps538 certs538 fact_538_checked (by decide +kernel) (by decide +kernel)
    sBound538 matches538 check538 hQ hd
theorem band_529_539 {n Q y : Nat} (lo : 529 ≤ n) (hi : n < 539) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn529 : n=529
  · subst n; exact exclude_529 hQ hd
  by_cases hn530 : n=530
  · subst n; exact exclude_530 hQ hd
  by_cases hn531 : n=531
  · subst n; exact exclude_531 hQ hd
  by_cases hn532 : n=532
  · subst n; exact exclude_532 hQ hd
  by_cases hn533 : n=533
  · subst n; exact exclude_533 hQ hd
  by_cases hn534 : n=534
  · subst n; exact exclude_534 hQ hd
  by_cases hn535 : n=535
  · subst n; exact exclude_535 hQ hd
  by_cases hn536 : n=536
  · subst n; exact exclude_536 hQ hd
  by_cases hn537 : n=537
  · subst n; exact exclude_537 hQ hd
  by_cases hn538 : n=538
  · subst n; exact exclude_538 hQ hd
  omega

private noncomputable def F539 : Nat := 0xfe4615e04c11aef93c9a7493ef869f3feec27eabd0cb03c6d16c18b56f0afe0049e1e84a648f30c6f814a731a2f2d4bf47937816a5dee28ffe440eb602092f87984ed3586d0bfd8d92a1426bc5e9985a07634988b9429c696ad7991d4105308204fe7990f6961a440f8496afb4905bb4e452e8ee8f535146a12c59f26f7930cbc8e7e0d73295af2dd76dd7b42f7eca39179a0e769599a9804afdb832be5e307845a79352973ed95813bb9a815cfa3fbccb980b38747c591dbff59e6ab2fe53505d511e97a3c2610664368fd20ce20e964a35d3a4747fddf2d3029490ac91a1fe028125bb18219817b87f727008a331375c72f2574cb2a8255caeaa62d073a45246b215d64d4996188cbd77c4cd55a48f4057d9d85fb42075d344ebd7477a349fb495aef2b54d946e91f26ed9c93c868004e5fd8cdda3eb82aa5f6e412d3b4251535bfb9ca4753477fefbc2959431c155934a79e5c26055331ec58a011a350e15ea334ff290998093fa879a311426bf2589c8ac74706f643dfb51d385a1b563788dad9cabe2904f42a574292ff0516af4c4c0c21c43e7c4ec4014e8624322925b9c4bc26ffd7d70738e807af341302aa06f8703630b483c817064d7e4240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T539 : Nat := 156590819
private noncomputable def S539 : Nat := 12513
private noncomputable def exps539 : List (Nat × Nat) := [(7, 6), (11, 3)]
private noncomputable def certs539 : List (Nat × Gap) := [(1,⟨rootShift (F539*1) 0x806f0a5f7de1473a7 2046 5, 881, 9864, 275, 3079⟩), (11,⟨rootShift (F539*11) 0x9ae59d6797c30f817 2048 5, 9623, 11571, 1645, 1978⟩), (7,⟨rootShift (F539*7) 0xc22c6fd829cef9225 2048 5, 8300, 11411, 8991, 12361⟩), (77,⟨rootShift (F539*77) 0xea2ea16d7bb9ec54b 2050 5, 851, 7540, 615, 5449⟩)]
private theorem check539 : (certs539.all fun (r,w) => w.check (F539*r) S539) = true := by decide +kernel
private theorem sBound539 : T539 < (S539+1)^2 := by decide +kernel
private theorem matches539 : (certs539.map Prod.fst) = cores (exps539.map Prod.fst) := by decide +kernel
private theorem T_eq_539 : divProd 539 = T539 := by decide +kernel
private theorem fact_539_checked : F539*T539 = factorial 539 := by
  change F539*T539 = factFrom 1 0 (500+39)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_539 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 539) : factorial 539/Q+1 ≠ y^2 := by
  rw [T_eq_539] at hd
  exact exclude exps539 certs539 fact_539_checked (by decide +kernel) (by decide +kernel)
    sBound539 matches539 check539 hQ hd
private noncomputable def F540 : Nat := 0xa5281d518f4790c059c8d0fba0bcef8ff2a6e021a4affdb15305d2298ae4584150f77f4bddb60d2a77d850142438a33a23a13290a6c9966a51144281b028879e747e625eafe32d68a2e5e2f1d2f5a43ef23d243a71266e7c3a26ef5cb4613422651df1f63b40d621d0d2f6cbb18f507991c56dd58fd7652baa30518badf073bd36308715a0813f8f771e083309150210c5f3cd55a2369c524fc45286a0bfa8362a178301dd15c38ae3d7a7ac750a8b63c2c1eb9553d8d76026b9eb2a6b67b3646e43bf992837bd4c8603c1640d5b0eca92ad5694bb02a5e655e63cbf28849d1753039dc048e3ef6b0db788bfb0914cae936652ebcad91e34e971b09ba8ff2f99d188e7e6b5408c745d14dd35fd472872031a11f9d891eb71995e4a7e7904e5e0c3e2e63ec3d542cd6a8e3024fe68195b8e1e90bc2acdda3d9bcbc9535354420204783a5a9ec10611f9e8e21daa9669027c13d40627a24e2e2badb6b0bdfd4b32168af7bf0bb6f80bfbbe434476a3172f677176d260676a5620aac921fd2dd6caa74b65d860e4ee110686e184c1c8e413d0f616c5c6f14a0397420e0952ffcf0632a2270dd27654b7eff5e8ad6bc6d95cde43d358cfebd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T540 : Nat := 614787626176508399616000000000000
private noncomputable def S540 : Nat := 24794911296000000
private noncomputable def exps540 : List (Nat × Nat) := [(2, 24), (3, 36), (5, 12)]
private noncomputable def certs540 : List (Nat × Gap) := [(1,⟨rootShift (F540*1) 0x4fae32fa21d6fe09619dc32c65ea998ed 2010 4, 20585313114873284, 24052165875660753, 8714164187364289, 10181750519538724⟩), (5,⟨rootShift (F540*5) 0x4744b435f9b74cd021eced163934b9899 2011 4, 1325464238556515, 1590338907977536, 20552708399112356, 24659866996503221⟩), (3,⟨rootShift (F540*3) 0x5c01cfbf8b1eb29043f4f77dad382d0b0 2011 4, 4194561529708536, 9581054791296245, 8322808214036165, 19010635784301359⟩), (15,⟨rootShift (F540*15) 0x524b2b6284a936c1235f0ecc46179c11a 2012 4, 9660349971157921, 18250044567784822, 5784591694608626, 10928077817908651⟩), (2,⟨rootShift (F540*2) 0x70af68ec5b658db6511756b2d835c7715 2011 4, 9023434439792271, 16681939904229868, 10787520694073458, 19943268068816633⟩), (10,⟨rootShift (F540*10) 0x64c9e863536abf9d1c312d25f0b4107b0 2012 4, 9584055061435791, 12364118290216568, 11163654988647503, 14401915467514633⟩), (6,⟨rootShift (F540*6) 0x410f0f5212b7c5b56194f7112e6fb5b41 2011 4, 5597227976725726, 6000157684472133, 22034372383860619, 23620568847882101⟩), (30,⟨rootShift (F540*30) 0x74617a0ec9a0f335a14df15641f0fb17c 2013 4, 19683355574648120, 20370381824965081, 11482837144198681, 11883633162756618⟩)]
private theorem check540 : (certs540.all fun (r,w) => w.check (F540*r) S540) = true := by decide +kernel
private theorem sBound540 : T540 < (S540+1)^2 := by decide +kernel
private theorem matches540 : (certs540.map Prod.fst) = cores (exps540.map Prod.fst) := by decide +kernel
private theorem T_eq_540 : divProd 540 = T540 := by decide +kernel
private theorem fact_540_checked : F540*T540 = factorial 540 := by
  change F540*T540 = factFrom 1 0 (500+40)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_540 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 540) : factorial 540/Q+1 ≠ y^2 := by
  rw [T_eq_540] at hd
  exact exclude exps540 certs540 fact_540_checked (by decide +kernel) (by decide +kernel)
    sBound540 matches540 check540 hQ hd
private noncomputable def F541 : Nat := 0x138e203429e100010b578e67edec0fcacf545e91f428b1432e8114ada171ff5329dc8625759116047db702b8050c8c199a4fd362b6b28ae8c59aefaf4b54f7e4a9cad9590451a4d24246c1c274f6a6b42fe00271721592ac6af5cb91eb7d8b37e3f342dfc4807dba0ef8a5aa9838298a917431327fc8f4aac4eb717c9c3e94ac02ac92e4638930bb0f42e004dfc21f942dbe647cb406470bb83afcd855ed75721dfee15f27fdc646d9dd8532d80088b1cf817d092c5ff93714c5a5d8ced9d4514c896554638fb2eef7f3773d720e1015678d33f889da27c00c46c1f5e2c675d212c69bd8c54a9ae5134dd524ada4e634a2142051ad20b98926273e00d3232e7fb22ade12f4594ed5d0dc64397735210c6c7bc4d0c47239e606086fea0572052f8ec0c3ccbab46a45f6aea491f8b36102db335eddcfd7f9ed0fd43f051c3b411a9687f699dc587f9be106ea2d30ca708c69c9a29b2c55036211291aecee06865161c76854f440ac39c514f241d206bd79e354d01ef8f1885c019b9dc5e013f43d9678f87e4e2cd85550f29bb3b760d5651d4c70709d9557b176c0c4228945f1fde9717b7db7e57ff2e0bde9dfd3d06fc21f721b93a7c4be39bc9e2f986f4bb66605d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T541 : Nat := 541
private noncomputable def S541 : Nat := 23
private noncomputable def exps541 : List (Nat × Nat) := [(541, 1)]
private noncomputable def certs541 : List (Nat × Gap) := [(1,⟨rootShift (F541*1) 0x1cf203a0819a554622 2065 5, 1, 5, 4, 19⟩), (541,⟨rootShift (F541*541) 0x13e94d61e71e64df46 2069 5, 14, 23, 11, 18⟩)]
private theorem check541 : (certs541.all fun (r,w) => w.check (F541*r) S541) = true := by decide +kernel
private theorem sBound541 : T541 < (S541+1)^2 := by decide +kernel
private theorem matches541 : (certs541.map Prod.fst) = cores (exps541.map Prod.fst) := by decide +kernel
private theorem T_eq_541 : divProd 541 = T541 := by decide +kernel
private theorem fact_541_checked : F541*T541 = factorial 541 := by
  change F541*T541 = factFrom 1 0 (500+41)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_541 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 541) : factorial 541/Q+1 ≠ y^2 := by
  rw [T_eq_541] at hd
  exact exclude exps541 certs541 fact_541_checked (by decide +kernel) (by decide +kernel)
    sBound541 matches541 check541 hQ hd
private noncomputable def F542 : Nat := 0x1384e3afd1012cdffaca2b6d67d0b421d0d61a6181e0d2f158748feab666ec6ee092e824720b26821f049b4652803e6159519157ab064978dfb0d983fd4264120e8e7d50d2b783ed440b1d0879788ec7b13424722e54d31c8352dcaba0e6a3fea2d238d4f6ad98e3c089aa157f60adb72ef124d377fdf52909840ac86cb9450c0c1d9d03240f8cbe7e3ab8e006137a34f7d0764003fcd1c736004f81f93181fb5a65d96610c60b57b958636af4e33fb451032389280ac729483795f446709245d02c9111a2ab4d0db37a92e31e3e36c8d930d6d3b5ff110158c535cb6530d6e6f0bbd9e7f51ac33a9da8d9003ddae98f38ec69f12bdd1f372f0e9be1a6596f1f1b2ac9d3a0c4d54d64502d3ff8e07c256f1e05292de26dbf5742fd67b340373e1ca8cafee3ecc2dfcff800d79b31a18a687e601bbfdf9b78e7a6fbd56563c3d15420bee2509a75ed4db806157db08f83a6fea2c7490fe59ed0e48ad1190a4a8ea24e98c9ef1427a82fef981185983427019cec139459f16fac96223481ac017cc402aa92dac8a124fb4ebc7a3bc35eeb8a59fedfe05cdc41320bfb81e1d126eb05d30b52813d66adf154b503c88f57ef948635080c106ca27c818df8fae605e287380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T542 : Nat := 293764
private noncomputable def S542 : Nat := 542
private noncomputable def exps542 : List (Nat × Nat) := [(2, 2), (271, 2)]
private noncomputable def certs542 : List (Nat × Gap) := [(1,⟨rootShift (F542*1) 0x1cf8dc04c909b21def 2065 5, 115, 157, 293, 400⟩), (271,⟨rootShift (F542*271) 0x1c28ac8bda9b562a2e 2069 5, 317, 341, 251, 270⟩), (2,⟨rootShift (F542*2) 0x147c82f8ecea980dd7 2065 5, 257, 434, 106, 179⟩), (542,⟨rootShift (F542*542) 0x13e94d61e71e64df46 2069 5, 231, 379, 295, 484⟩)]
private theorem check542 : (certs542.all fun (r,w) => w.check (F542*r) S542) = true := by decide +kernel
private theorem sBound542 : T542 < (S542+1)^2 := by decide +kernel
private theorem matches542 : (certs542.map Prod.fst) = cores (exps542.map Prod.fst) := by decide +kernel
private theorem T_eq_542 : divProd 542 = T542 := by decide +kernel
private theorem fact_542_checked : F542*T542 = factorial 542 := by
  change F542*T542 = factFrom 1 0 (500+42)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_542 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 542) : factorial 542/Q+1 ≠ y^2 := by
  rw [T_eq_542] at hd
  exact exclude exps542 certs542 fact_542_checked (by decide +kernel) (by decide +kernel)
    sBound542 matches542 check542 hQ hd
private noncomputable def F543 : Nat := 0x293fde5e5b81aa8270464ea5c115faaad9de826701089ee71063e2426504ceafb5363881a55e2ddd8482e438a4053f776f71dd3c38cc4e770573d757781db99007cb2976369657163303b6d6031e8b7efac6f35b2b1e9e3a464a7a4f8ffc63ce3cba9fd64461962bf8f8f70f911caf76f50d082c89810bf72c3858d20f4fbfd4e64dc1a761ae176473e0f936b7457e27c28a0919d509cf17ea282f548cbd32df908fc46422c8d498b3778e62c268e03966480e10e69a22d65981c9168792019c2777c238043574b6faea2fc539ce2fdf10d22e10a896b46e3a30bb80ba58a233a3718581f32b82d62d8c67673c788ff3554869e0077d196677e31bcb61e8a75cb839db6320bcf5b74578aba5ee96eca9994c47f1eef0fddd879b2cbf8bd52a40f46b0b1a424df17ba59348e91c877e0d6709014eadf67a0d9d1d0bfda07055b5718ee530c2294ebd122fe4b97ba12eb29dfbc11e172715379ddb142e6831fbece94174f6d35b4373fb0c5b67ae40097f9a53687f08da82a6d232c19c78b90f40f4792bab1adc82ce65623af67faabef3667620b36262e2a3e9c54cded133a42af092e562c4e0c3849d730493b369eabd6b04316952999abba730df6cca0788b58103200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T543 : Nat := 294849
private noncomputable def S543 : Nat := 543
private noncomputable def exps543 : List (Nat × Nat) := [(3, 2), (181, 2)]
private noncomputable def certs543 : List (Nat × Gap) := [(1,⟨rootShift (F543*1) 0x13ee009e5ec4d27201 2069 5, 381, 440, 155, 179⟩), (181,⟨rootShift (F543*181) 0x17b3a961ccd6302cb0 2073 5, 33, 49, 361, 536⟩), (3,⟨rootShift (F543*3) 0x170348f1a4bf74caa7 2070 5, 72, 445, 61, 377⟩), (543,⟨rootShift (F543*543) 0x1b5e55093e61f4c650 2074 5, 5, 367, 3, 220⟩)]
private theorem check543 : (certs543.all fun (r,w) => w.check (F543*r) S543) = true := by decide +kernel
private theorem sBound543 : T543 < (S543+1)^2 := by decide +kernel
private theorem matches543 : (certs543.map Prod.fst) = cores (exps543.map Prod.fst) := by decide +kernel
private theorem T_eq_543 : divProd 543 = T543 := by decide +kernel
private theorem fact_543_checked : F543*T543 = factorial 543 := by
  change F543*T543 = factFrom 1 0 (500+43)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_543 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 543) : factorial 543/Q+1 ≠ y^2 := by
  rw [T_eq_543] at hd
  exact exclude exps543 certs543 fact_543_checked (by decide +kernel) (by decide +kernel)
    sBound543 matches543 check543 hQ hd
private noncomputable def F544 : Nat := 0x4486fcce79a2e97f8096965a3ad1200fc94078e4735008458e217e04fad9143e5e70c80baa4011e294e44f1e67fa9abbf33b88a732bdd091a585af8a96b75781637a0bc5ab6234db06b78967366f9430def959d657b3e94a04f43da2c16ca139022d7a3ebe15fce97d6515a6bc20eed22f3a265e37544329e2b0ea558a3a88d5e03f6abd0e2d4e266da9528ad923a52e6c72ef73c7d1a1c6a005962829cb6ae2e3c37b87fe33f9856f49e09e2f8e6f977a6c83d6f71be9ca6905ab79c3beeee11c2a73e41963fc4ceec0a1bae52960cfeca41e7e7295e3a117e797c44583465b817e3f3b0dc87013a261f908d293464449475a7169d3cb916058172768444288c9743f9e89796d522ef377dd0b0f5fae7fb49238354236690fb6f215d4fa49c67a62c3b3b941899072c7681f699eeee9f8313265399835565c5cecf09504c195ecb9c7cffce85b624190bcee2680ec3291da25f81bd29b566084bb769c8863e0ab01b69ed1af8baeba422d639ee5bc4ae3e162a88ab90e28620a1489275ab441caa7d28170af1374c382647d5f5245a80a4e15821b71fd79a6e43f5cb0869250cb4fc6f7b27d04d3e742ad4b06e5122b7d45c68dbba80e35492490515f9a2ed8f50900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T544 : Nat := 25917517364985856
private noncomputable def S544 : Nat := 160989184
private noncomputable def exps544 : List (Nat × Nat) := [(2, 30), (17, 6)]
private noncomputable def certs544 : List (Nat × Gap) := [(1,⟨rootShift (F544*1) 0x1eecc59fdfda35ec87 2056 5, 12345504, 104922631, 12982711, 110338160⟩), (17,⟨rootShift (F544*17) 0x1e00659eb26fa17510 2058 5, 47619018, 118358033, 46107011, 114599909⟩), (2,⟨rootShift (F544*2) 0x15de00ce26b6118f28 2056 5, 29641463, 157498416, 22134218, 117609049⟩), (34,⟨rootShift (F544*34) 0x1536dc5b42760bdaf2 2058 5, 90066856, 127597585, 77187097, 109350849⟩)]
private theorem check544 : (certs544.all fun (r,w) => w.check (F544*r) S544) = true := by decide +kernel
private theorem sBound544 : T544 < (S544+1)^2 := by decide +kernel
private theorem matches544 : (certs544.map Prod.fst) = cores (exps544.map Prod.fst) := by decide +kernel
private theorem T_eq_544 : divProd 544 = T544 := by decide +kernel
private theorem fact_544_checked : F544*T544 = factorial 544 := by
  change F544*T544 = factFrom 1 0 (500+44)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_544 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 544) : factorial 544/Q+1 ≠ y^2 := by
  rw [T_eq_544] at hd
  exact exclude exps544 certs544 fact_544_checked (by decide +kernel) (by decide +kernel)
    sBound544 matches544 check544 hQ hd
private noncomputable def F545 : Nat := 0xb93e15aa743a2a4e1a9dc1aad04cf416380713228a39ab099b500facd5f832fd00cc9c3c90ecd9ef1a4491cf659d14816d06c62c4bbfdf581fc69414c167f3bd3db075035691891c69bb3a271b15b40f856a30fe414e42e55882e7c2fc02d83459d50fa9d959cb2615de22710afa07fcd6a5ea61581de0164aac2f9ee234112c58b15f4ee2b77281b059d0f2cc59ebc0850b52b6f6825b0b834921bda7723246dca2141b95429574f954453ed98d221405a8f13d2f7686f0d9fbc7b508ccd175422c2dc8162c23febfbbdd0bdb20704bfe27e4173b439e16c132e1d355044760477acf7749bcd86c854f2b364f7324a0eccec9998f118abb0ac8f072ef3764748b0fb252d0d647cb2c33e25cfcc3e8789d39f63bd37c50781216d0627879b984c58896a2d6fbbacbb9e82323e003b027fb4f50a2e847431b4aef31d608e530c745d1d0929f9c2b052399a50d98863ce428e4c597c7886524ed3a5ee76183a201ce3459e374441392a1c295d4625eef21ee36d87c3da44951558142c12de5b2110aa79ea1cf812849a1f5b198ec58a86b85fd5d52ad554311eb50b3e9fa1d33a8398e63e6ff59ff57c8dea8bee1e47729a7798b5b8199f665c2e122345a9af57932261124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T545 : Nat := 297025
private noncomputable def S545 : Nat := 545
private noncomputable def exps545 : List (Nat × Nat) := [(5, 2), (109, 2)]
private noncomputable def certs545 : List (Nat × Gap) := [(1,⟨rootShift (F545*1) 0x12cf25c0b73c28737a 2078 5, 367, 385, 469, 492⟩), (109,⟨rootShift (F545*109) 0x1cd351d8338ad5b014 2082 5, 13, 389, 12, 359⟩), (5,⟨rootShift (F545*5) 0x10d2cc7ff59a8bc59d 2079 5, 87, 527, 35, 212⟩), (545,⟨rootShift (F545*545) 0x339087449f9df94ec7 2083 5, 137, 171, 407, 508⟩)]
private theorem check545 : (certs545.all fun (r,w) => w.check (F545*r) S545) = true := by decide +kernel
private theorem sBound545 : T545 < (S545+1)^2 := by decide +kernel
private theorem matches545 : (certs545.map Prod.fst) = cores (exps545.map Prod.fst) := by decide +kernel
private theorem T_eq_545 : divProd 545 = T545 := by decide +kernel
private theorem fact_545_checked : F545*T545 = factorial 545 := by
  change F545*T545 = factFrom 1 0 (500+45)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_545 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 545) : factorial 545/Q+1 ≠ y^2 := by
  rw [T_eq_545] at hd
  exact exclude exps545 certs545 fact_545_checked (by decide +kernel) (by decide +kernel)
    sBound545 matches545 check545 hQ hd
private noncomputable def F546 : Nat := 0x42e982b93f843e49610c1d135ce64ffd1a9103b770843ab44d4ffcbca3299ee965ea9d9ea9c941b6bc3433bc27225b844b4ae8f7a157d4550de611621d71815a1bfb08f7454d0f7617c24094d744e9d27a0d79a8225e090f058fef0c4a989b2bfe89919a722a42bea361cd45f655f25f46c5b973f66043638f4d83f180a58aca760f2e9a5bfab42ac3ff9d4aab5d12a49f6a66a0c8cb5136d0a2a74e8a9a6ca768f5c2981b902e3379bdae960abc2d6a648626d9d6c388dcdcc7a9f1e8661117a04fbfdb4d0a8b9b48076ec64dcc80d2d4d9d1ad7db9a64e3c029e28ee33f40a913b466aa1bb4312a87c6a9e44fd150127a6a7152655e1d6b456e811661098947f1f402e7dff074642a5f715a6f6b59098a36a35891b5010a92e5fd5f79fd00ebfcd430296385682e0961e7c2af2f59a489aaed6dcbeffff3aa3bff3f8efc334889d3a849236e9d34a63ef0d7fcf88363ce3bdf4572c4732eff0e2245221f5c2cf1c2554c1478ca631478e0bf94c96b133376a0f86c33bb0ebcaec7e2eddfbf2dd332d04bea348d602bc0be5388391cf3dbf1086149bc1855019d678e916595957a64439ad293b1b566ac4f7549746b551fac246c3bdbd3907b42b66d7bfcc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T546 : Nat := 7898436694228513095936
private noncomputable def S546 : Nat := 88873149456
private noncomputable def exps546 : List (Nat × Nat) := [(2, 8), (3, 8), (7, 8), (13, 8)]
private noncomputable def certs546 : List (Nat × Gap) := [(1,⟨rootShift (F546*1) 0x1f4bc037dab542ff88 2056 5, 5169592361, 15619032665, 27649362221, 83537784324⟩), (13,⟨rootShift (F546*13) 0x115c1ea93cd6263506 2057 5, 13875934387, 34555455640, 34479109461, 85863863597⟩), (7,⟨rootShift (F546*7) 0x17a8507b0b886feab7 2057 5, 618039947, 31665860215, 1656291565, 84861662142⟩), (91,⟨rootShift (F546*91) 0x1a3ee0a6ef4cac21a0 2059 5, 8104685097, 23530289834, 24378591530, 70778237227⟩), (3,⟨rootShift (F546*3) 0x1211962599b9c64a07 2056 5, 16794349738, 74917121203, 10224615657, 45610504865⟩), (39,⟨rootShift (F546*39) 0x140ba0a33e0c2b97e6 2058 5, 25169563357, 42642673929, 51031761776, 86458821179⟩), (21,⟨rootShift (F546*21) 0x1b513abeb2967764c2 2058 5, 7559300117, 19346590509, 27265266586, 69780262669⟩), (273,⟨rootShift (F546*273) 0x1e4e4aa12028e3cadf 2060 5, 14703264647, 47923435052, 14381351631, 46874200213⟩), (2,⟨rootShift (F546*2) 0x162129d1c099c0df21 2056 5, 34660518421, 80029995705, 8223026684, 18986697839⟩), (26,⟨rootShift (F546*26) 0x188cef38341d96b147 2058 5, 24564407965, 83493219883, 2654983217, 9024157954⟩), (14,⟨rootShift (F546*14) 0x10ba7601d317bd3ff5 2057 5, 8744965945, 32012119628, 21260215867, 77825868955⟩), (182,⟨rootShift (F546*182) 0x128ef6c08d301ea53b 2059 5, 42081783989, 77595730123, 14632317361, 26980922418⟩), (6,⟨rootShift (F546*6) 0x198d913295e04fcaca 2057 5, 12059136871, 48325447299, 15712136331, 62964375008⟩), (78,⟨rootShift (F546*78) 0x1c59379a11908141f5 2059 5, 15022118129, 31731653269, 30783869976, 65025656167⟩), (42,⟨rootShift (F546*42) 0x1350f5c165daa194c9 2058 5, 37015621595, 71129562234, 31474274689, 60481258555⟩), (546,⟨rootShift (F546*546) 0x156df0c78e45b3b3e7 2060 5, 3422213965, 10021968261, 29890722426, 87535108709⟩)]
private theorem check546 : (certs546.all fun (r,w) => w.check (F546*r) S546) = true := by decide +kernel
private theorem sBound546 : T546 < (S546+1)^2 := by decide +kernel
private theorem matches546 : (certs546.map Prod.fst) = cores (exps546.map Prod.fst) := by decide +kernel
private theorem T_eq_546 : divProd 546 = T546 := by decide +kernel
private theorem fact_546_checked : F546*T546 = factorial 546 := by
  change F546*T546 = factFrom 1 0 (500+46)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_546 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 546) : factorial 546/Q+1 ≠ y^2 := by
  rw [T_eq_546] at hd
  exact exclude exps546 certs546 fact_546_checked (by decide +kernel) (by decide +kernel)
    sBound546 matches546 check546 hQ hd
private noncomputable def F547 : Nat := 0x6fea1e1f39979e5610efa015b165714fa414822a1c8b4511438f739ee63b4b376c62ff378c7de7451af99c4fd670866f68478f4399419ddc5696df4a15348146f3e40280250a8a76129a6f5876212c8500c9c51c7cf1280e42dad748499687a99c8743463ae9400cd16cbfa4fbde0748c79868ab4ba71535322db0b0b11c1cc6dd8ad8de3eec5266c4abe24eaf32593bb3ebf4a5d16afd646854b032567a6588952a7e77139c6b6de7c7a67aa5e0e8fe74e4ebe8f5426b969c8e2c362fe533afece94f4e3259c88717ef4128c6eaacf6c7af47d1cf70bcff5cad059425fa43a2817dec61353a6dbcc728bf596f3d2e9861682b2862292c3ca2488bd6a8919f381c39318c58ae0dae042d492c5a3ec2a6b711d0dfaf79e764571f757036b632453be3ed8ecbee51aae7d6024e2bcb51a5cb032fc050bc78061390df0edca41b4e6297bc40f38ac04b25e5b8009e8a1a3ba86fbd90c70a435c804ce2c641ba1308a34611cab554fc5ade9da9561c33d0659d5dacddd9b71606215a616fcda01a61129e7149b3f0f68598efa6c9a2c71be8488252d1577e491257952d02877b8bb0f4a1d258a93e98760e99c2dd31ca695facef3b7db11b5c5d51477554efec12ad2f8e2be484e80c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T547 : Nat := 547
private noncomputable def S547 : Nat := 23
private noncomputable def exps547 : List (Nat × Nat) := [(547, 1)]
private noncomputable def certs547 : List (Nat × Gap) := [(1,⟨rootShift (F547*1) 0x3065de630c78d188bf 2092 5, 2, 7, 5, 17⟩), (547,⟨rootShift (F547*547) 0x211c0a5e951fae3016 2096 5, 1, 2, 12, 23⟩)]
private theorem check547 : (certs547.all fun (r,w) => w.check (F547*r) S547) = true := by decide +kernel
private theorem sBound547 : T547 < (S547+1)^2 := by decide +kernel
private theorem matches547 : (certs547.map Prod.fst) = cores (exps547.map Prod.fst) := by decide +kernel
private theorem T_eq_547 : divProd 547 = T547 := by decide +kernel
private theorem fact_547_checked : F547*T547 = factorial 547 := by
  change F547*T547 = factFrom 1 0 (500+47)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_547 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 547) : factorial 547/Q+1 ≠ y^2 := by
  rw [T_eq_547] at hd
  exact exclude exps547 certs547 fact_547_checked (by decide +kernel) (by decide +kernel)
    sBound547 matches547 check547 hQ hd
private noncomputable def F548 : Nat := 0x342f92bea575c510b6b3869ede329a8187db30532466dc05b44504f639bc94d3b9262ee8d0582b926d72409178b635a86ac8d590b732cc160d73c8f964fc7b2ffe481601d731fe69b6eb63207abc6408479ece136bfa0184fe2738dcd7805d602729cf2478d1b27815d1bb8e089349a0639e520180aaa8d815fad143f97e3fa3ab92369d7474e860b220c417fa82b61faf919c9efe968591d44f5f44a906f9c865bed7409885ef3bc60f1b3b391f35723871d6be2a60163c1c19c234bcca4c8f31994c5b83229f9a727764c70058ea65d7e8df75ecfc16b6ef8abe5ce572e26468d8d3cfa6e735e9851e47cb89448faa256d9c57a0e75212dcc51ee04bfc28e8b894fd110979d91184001caa39a85fe4fce9cbc5c6ba9c359bc8abd7d97601c11b7a105c566b1e4b2348b0dc6bc4ca58bd44be084db1663800112458b66e4468cd9c579e830cb8373a62b056ed4d187e91910ed6306df93f4e63d23cc6bde89ab79634840122d06e3e26a0b78823665f4ff0c216ad04e2eb777fd077c931a7ab16ef7032f40fd91982c4d53da809ceae3f4cb6ec8c5ddbd47333d7d41d4b8b9f9e630dce5e01104d872b7397fc7be68e14df042f6d013ba443be6847240dc93b07674c75169fd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T548 : Nat := 164566592
private noncomputable def S548 : Nat := 12828
private noncomputable def exps548 : List (Nat × Nat) := [(2, 6), (137, 3)]
private noncomputable def certs548 : List (Nat × Gap) := [(1,⟨rootShift (F548*1) 0x237003193b9be86f77 2087 5, 4991, 9927, 4628, 9205⟩), (137,⟨rootShift (F548*137) 0x307130566dfd602df4 2091 5, 2581, 8020, 1789, 5559⟩), (2,⟨rootShift (F548*2) 0x321dc336d0c4eee53a 2088 5, 801, 10847, 275, 3724⟩), (274,⟨rootShift (F548*274) 0x2240f6f723d4b5c6a8 2091 5, 3649, 4443, 7514, 9149⟩)]
private theorem check548 : (certs548.all fun (r,w) => w.check (F548*r) S548) = true := by decide +kernel
private theorem sBound548 : T548 < (S548+1)^2 := by decide +kernel
private theorem matches548 : (certs548.map Prod.fst) = cores (exps548.map Prod.fst) := by decide +kernel
private theorem T_eq_548 : divProd 548 = T548 := by decide +kernel
private theorem fact_548_checked : F548*T548 = factorial 548 := by
  change F548*T548 = factFrom 1 0 (500+48)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_548 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 548) : factorial 548/Q+1 ≠ y^2 := by
  rw [T_eq_548] at hd
  exact exclude exps548 certs548 fact_548_checked (by decide +kernel) (by decide +kernel)
    sBound548 matches548 check548 hQ hd
theorem band_539_549 {n Q y : Nat} (lo : 539 ≤ n) (hi : n < 549) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn539 : n=539
  · subst n; exact exclude_539 hQ hd
  by_cases hn540 : n=540
  · subst n; exact exclude_540 hQ hd
  by_cases hn541 : n=541
  · subst n; exact exclude_541 hQ hd
  by_cases hn542 : n=542
  · subst n; exact exclude_542 hQ hd
  by_cases hn543 : n=543
  · subst n; exact exclude_543 hQ hd
  by_cases hn544 : n=544
  · subst n; exact exclude_544 hQ hd
  by_cases hn545 : n=545
  · subst n; exact exclude_545 hQ hd
  by_cases hn546 : n=546
  · subst n; exact exclude_546 hQ hd
  by_cases hn547 : n=547
  · subst n; exact exclude_547 hQ hd
  by_cases hn548 : n=548
  · subst n; exact exclude_548 hQ hd
  omega

private noncomputable def F549 : Nat := 0x6f4dbff0114cc87a2735f8c631fe36607872a6289b1d1f4dcc5fab0b9a23cfb57d939edb0235c24e67e868fd47096906a709981eb25e36a3768be2a0a7c588479312390c6d355d8546ce0cf79cadcb48b256c1baf4c0c2f64871aba36179c8a2949a2c0eb83217213028874b66712b6b7fe07bf06676b32773da8bc848258e8bd2289e21a4d0c0ae9487fd4682e07ce371605198b026e354ecd47a1f53e68a458c2c5e569123ff7e435de62d0555e85d14c3453cec18b42b42304df030cbbcb98b836a1b8961a83154c706ff21476a942cf0062c2501707e69ed97e74ba1ee479acdc57716f13d0412ab3f69f1dd6f713d65e842408f2a0e6a43e89767ace41eddd958a830c3cfe9156b4f5be9072e52b62f2a8d9c285f3d4a3fc9f66894f08b0386c88822dfd30186fa899e75e9f2921698389b23f67e103949591117f5947d74331b4b73dd7f66c116c573049a26325d5f602f6a1114181d6b8abfd18eb71e181487744f35bb4558fa186ddfd3a0a767e5ea92525cd6466ed6bc5a5523624783f6855ae60f0bdf87cfb9f5eaf98daaf97e4f1cd74a6156351e3e942efbb1e0d3d999500086d581634eaa15a0b955dc3bd0261405bae7b8e4dc1a035488f6f20dab5c3dba19f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T549 : Nat := 165469149
private noncomputable def S549 : Nat := 12863
private noncomputable def exps549 : List (Nat × Nat) := [(3, 6), (61, 3)]
private noncomputable def certs549 : List (Nat × Gap) := [(1,⟨rootShift (F549*1) 0x3087d197fd23ad6f70 2092 5, 8677, 12781, 74, 109⟩), (61,⟨rootShift (F549*61) 0x31b5a7e88397e9fcfa 2095 5, 1485, 3571, 3946, 9489⟩), (3,⟨rootShift (F549*3) 0x3809ca48a4ee27a0a2 2093 5, 3694, 7925, 2387, 5121⟩), (183,⟨rootShift (F549*183) 0x3966525b8a5ebe7099 2096 5, 5587, 9281, 7591, 12610⟩)]
private theorem check549 : (certs549.all fun (r,w) => w.check (F549*r) S549) = true := by decide +kernel
private theorem sBound549 : T549 < (S549+1)^2 := by decide +kernel
private theorem matches549 : (certs549.map Prod.fst) = cores (exps549.map Prod.fst) := by decide +kernel
private theorem T_eq_549 : divProd 549 = T549 := by decide +kernel
private theorem fact_549_checked : F549*T549 = factorial 549 := by
  change F549*T549 = factFrom 1 0 (500+49)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_549 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 549) : factorial 549/Q+1 ≠ y^2 := by
  rw [T_eq_549] at hd
  exact exclude exps549 certs549 fact_549_checked (by decide +kernel) (by decide +kernel)
    sBound549 matches549 check549 hQ hd
private noncomputable def F550 : Nat := 0x17fb806deb0056ac0824042223d91e79bde818243b16377277085bee31900821d4025fb9a35a999fc4ca3947a181a9fabcfb663649bcf9b75fab752cded74ca9fb43b3ec7f6597c6057a6ff0b20d8f397fce62d7fa5765e0285511efe119af9a9a3395ac5e4e4b78da68ebc7d32876eb52291ff0f0b935c3ab55d92abdd086d3a42712c5c221f4f2f5c6f1c0ff88c2b48fcf3caef4aab5c00b20eda07990162205a6903a9d47999cf684b70440f1ed648c2edb860cc54d0d03834909cd9e65d5fe5873783fdf97d3165339b11ee7fd82d8e82b415516268f5deee6f6cd43850b04ca1cc236434ce65be1bb415ecc145f4226c433b0c5f8164f9d06be52d3cb0d2d45d98c60dd9dddd884aa8f1decebc5a0fde66dfee725bd366294ed895606941ebe2780f2529ea7ff42bd22dfe27b918e5f6511e29cac531d2feb423343b4071072b51eeed26ac5a5af7c4ce67a71c4eea42c1f9222224c88ac5513b82d97bb736e2c1308197c5d0f1fe1c5301e37c391c24cd06b6f33cd4d7c5677c9cf96a343c0ad75a38a6f5008b9f72fc695bee8ec9fddaf98aeb652de25f3518074c494617e755ebdc1158979c903e9bdffaa5121c520a67677c160ac8e5afb156ce032d8de2d6d125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T550 : Nat := 27680640625000000
private noncomputable def S550 : Nat := 166375000
private noncomputable def exps550 : List (Nat × Nat) := [(2, 6), (5, 12), (11, 6)]
private noncomputable def certs550 : List (Nat × Gap) := [(1,⟨rootShift (F550*1) 0x3446613c4a61278b66 2083 5, 21687840, 49259287, 54338023, 123417190⟩), (11,⟨rootShift (F550*11) 0x3f0bc1e10c3258ac11 2085 5, 17853126, 120877999, 12408565, 84014559⟩), (5,⟨rootShift (F550*5) 0x2ec1907c4fe386f532 2084 5, 69200383, 165914110, 10909909, 26157483⟩), (55,⟨rootShift (F550*55) 0x3863d67b739137888c 2086 5, 16520672, 159509485, 11401093, 110079207⟩), (2,⟨rootShift (F550*2) 0x24f6c58290df5239b2 2083 5, 149775103, 161881702, 9722207, 10508071⟩), (22,⟨rootShift (F550*22) 0x2c9488281b0d3c6b79 2085 5, 16123613, 145729626, 10618019, 95968561⟩), (10,⟨rootShift (F550*10) 0x210fc29960c5ca5259 2084 5, 90881069, 91511158, 77662049, 78200489⟩), (110,⟨rootShift (F550*110) 0x27dfadc6da287c2980 2086 5, 6389519, 36884176, 23453108, 135385553⟩)]
private theorem check550 : (certs550.all fun (r,w) => w.check (F550*r) S550) = true := by decide +kernel
private theorem sBound550 : T550 < (S550+1)^2 := by decide +kernel
private theorem matches550 : (certs550.map Prod.fst) = cores (exps550.map Prod.fst) := by decide +kernel
private theorem T_eq_550 : divProd 550 = T550 := by decide +kernel
private theorem fact_550_checked : F550*T550 = factorial 550 := by
  change F550*T550 = factFrom 1 0 (500+50)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_550 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 550) : factorial 550/Q+1 ≠ y^2 := by
  rw [T_eq_550] at hd
  exact exclude exps550 certs550 fact_550_checked (by decide +kernel) (by decide +kernel)
    sBound550 matches550 check550 hQ hd
private noncomputable def F551 : Nat := 0x447c4207a9d17cbaf1968b377aec45039071f06606d10ac0362d8a6497df3bfa31e99b8ca77092246609057dbbc639d2b363e1e4d44b858129f4e6d88882114cbc9138578a9b0db0400a2bafca6496b1b9d69f25a73825da2ff2d11f3445923efd447dfd78639abf9030d27e0a4347c87e13f8b399f83a0f68413d82e0e54aeb982999bfee2e5d6b59e35953319dc305ca256442e5534c15f96aad90b7fd8feba539553c669071bea035e616363d0b8204ad7a0bea02ef51b2c6e2532ef32b2147ae12bd09983fc417c02f36ac59d147e00ea9fe83872374a4e9608d90aa2a6b5cf83ca12cc83352ee8227a4800f707eee651e0edd2acf6c8a4042aa39741c31013f60fa34e8bd17b22377a58a92affe3fd1fcaaa999eb5438a3a39230c0d7b832997771303f2101cf94ad8e23185ff38e8dc4e93da12830275ca17e3bbcd5dfc34d1c4cb9400ed25779f92c76c649d4e31d82e51d0c0f6807363ef0a9e1c6874a911bbbc886a521bdebd18d1d7b7046c70ef2705e79f21c8bf1ae302894ccc170b63db9e244b2c8f57a566054055ea05a1d9240d5f39e42a5ac63c27474262dab4f0c6ed1fc24a2a4c318e143184514e1605b66472923cf988a2f56bb54be30e0af7bed41d3ca27430ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T551 : Nat := 303601
private noncomputable def S551 : Nat := 551
private noncomputable def exps551 : List (Nat × Nat) := [(19, 2), (29, 2)]
private noncomputable def certs551 : List (Nat × Gap) := [(1,⟨rootShift (F551*1) 0x3dde636103bc69d7a0 2106 5, 500, 511, 91, 93⟩), (29,⟨rootShift (F551*29) 0x2df4759bf96288612f 2108 5, 381, 391, 343, 352⟩), (19,⟨rootShift (F551*19) 0x38c64d434b318842fb 2108 5, 25, 191, 61, 466⟩), (551,⟨rootShift (F551*551) 0x2a2bcef087341d1890 2110 5, 285, 419, 134, 197⟩)]
private theorem check551 : (certs551.all fun (r,w) => w.check (F551*r) S551) = true := by decide +kernel
private theorem sBound551 : T551 < (S551+1)^2 := by decide +kernel
private theorem matches551 : (certs551.map Prod.fst) = cores (exps551.map Prod.fst) := by decide +kernel
private theorem T_eq_551 : divProd 551 = T551 := by decide +kernel
private theorem fact_551_checked : F551*T551 = factorial 551 := by
  change F551*T551 = factFrom 1 0 (500+51)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_551 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 551) : factorial 551/Q+1 ≠ y^2 := by
  rw [T_eq_551] at hd
  exact exclude exps551 certs551 fact_551_checked (by decide +kernel) (by decide +kernel)
    sBound551 matches551 check551 hQ hd
private noncomputable def F552 : Nat := 0x176c5acd23cf8f00db0006215fafce7fa7d1e8020df814bba440ca28de77a66497ccc791ab1f4feff6b347b16a481b5081d784639af7135e21e132cb08fc3125a58074beb0bca748865b81cbf076943918e35a5dec0ca8e960755d49b689ebfed5962474104e37d1f21d3769d286f86aee155d5759d93b2519bb36e4a87d306cde811dc499bd4618c1c78d948c2dad8da2d112b5b9232ea1c089a5db0c0bb12513f1969230c4f8419fc1bf60ecc9c5073836a2da08008074d6256ad29932df8e1c0ea76d4c34dc4385db7930ff37c5b5a6699ba017560c086907a68588cfd27f53d488e7e51e64dd2fb72109a38c75cd046153d08a23dc50dc0096b5bf26a1fc9e7423dac9ce7a39bc73771c975ffbbaa360504b8f5db66c70c0075312b66694457fe5ae219671714e467437ef17c81514c5790118aa6ae1a33c02ecb937bcd281dcec6e630d71843146235381dfd581a56436573441ddc97c1abfb363eb4df9603290a8d25689a0a4f3ae0450193feb73e726d09f88417e6cbaeb0fc1d4c5ad8be685c282381d29f577730876b96464c888be58377d9f1e20e2c84fa6a175dcf295f26bdb0c0313206c63f13ac80f58a01dc1402a17deff8badf3b226defd9dd624cc2c3922cae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T552 : Nat := 8620106308238186643456
private noncomputable def S552 : Nat := 92844527616
private noncomputable def exps552 : List (Nat × Nat) := [(2, 24), (3, 8), (23, 8)]
private noncomputable def certs552 : List (Nat × Gap) := [(1,⟨rootShift (F552*1) 0x34e52c0bb383b0df75 2083 5, 21512591177, 26276279319, 71456994271, 87280231624⟩), (23,⟨rootShift (F552*23) 0x2c1e1e4407d813448c 2085 5, 49898742014, 75941579845, 39278330057, 59778229226⟩), (3,⟨rootShift (F552*3) 0x3d13ffa83731537f6b 2084 5, 13122000703, 34770719817, 27801470047, 73668425066⟩), (69,⟨rootShift (F552*69) 0x32f1530b96b2fd6e12 2086 5, 3182243207, 62533398175, 3844296821, 75543234182⟩), (2,⟨rootShift (F552*2) 0x25670df93c32a72ff7 2083 5, 49474486973, 77943485521, 17146551927, 27013155742⟩), (46,⟨rootShift (F552*46) 0x3e644b903ccc3dc0d7 2086 5, 11909328082, 18648113135, 51022912643, 79893764022⟩), (6,⟨rootShift (F552*6) 0x2b3052184fecdab2eb 2084 5, 37673144150, 56434902933, 33382814297, 50007928114⟩), (138,⟨rootShift (F552*138) 0x24059be1e75b6e6299 2086 5, 1475610608, 72174352379, 585715619, 28648239075⟩)]
private theorem check552 : (certs552.all fun (r,w) => w.check (F552*r) S552) = true := by decide +kernel
private theorem sBound552 : T552 < (S552+1)^2 := by decide +kernel
private theorem matches552 : (certs552.map Prod.fst) = cores (exps552.map Prod.fst) := by decide +kernel
private theorem T_eq_552 : divProd 552 = T552 := by decide +kernel
private theorem fact_552_checked : F552*T552 = factorial 552 := by
  change F552*T552 = factFrom 1 0 (500+52)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_552 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 552) : factorial 552/Q+1 ≠ y^2 := by
  rw [T_eq_552] at hd
  exact exclude exps552 certs552 fact_552_checked (by decide +kernel) (by decide +kernel)
    sBound552 matches552 check552 hQ hd
private noncomputable def F553 : Nat := 0x13cb0c7a7370ea3c241609e30d76ae465fe793f5d807fd9af75cf5f77753a27aec4ab244128e4e36b0f289caf5a60b7666b22a7be8e737d4c79791be42cc7346e2d529f5357b7242db14becabff4e573ee41935388c8a0f55b1aeab32a7266900c4dbdec3bb58915791cb9cf43edbb66e225bc0d02b167297961bb9893166f6beead3968a390324887c748e167ae55ea73198f28ea33fe24240e84562c5c5db57bb7e35d873f2ad1ba2e429c22f995a9dc80d630bb0ada491c58b513697b9312fa3964f3c9148ec2b2b168424faae5c1996ad07b8b417226156f810e1d9b7d7343bca4b12eeb88c2aa898e03b9c27a9ab91076ec04626679baf6c13a0041a62e24d4a4504e014a21985aa9886949ba6ff1d74a5cb242fec996eee02c7ce1214664bd22fde4c69ddb6a923cd189979d5d33f36a484557700345cc1fda0c597d14b15d4e6ff232d745e4dcf93f5c626ad0b23321362ff1e28cfc3ee99db6a28621795066a4831cdf787098335b1a35e6b2638e80fb4667c94e8ac2d16b4d265864c8ee6093dd792265b432eb4389d355d2d9db0e7a4bc5ca8738e87a7065980c027876a7706f901bce23ec50e18cdeeab0c93cf2bc151423eee744c99d5b9385c34302603005381b6823427893e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T553 : Nat := 305809
private noncomputable def S553 : Nat := 553
private noncomputable def exps553 : List (Nat × Nat) := [(7, 2), (79, 2)]
private noncomputable def certs553 : List (Nat × Gap) := [(1,⟨rootShift (F553*1) 0x731554d034fffe8419 2115 5, 447, 523, 100, 117⟩), (79,⟨rootShift (F553*79) 0x679545191cb667d4e3 2118 5, 23, 59, 200, 513⟩), (7,⟨rootShift (F553*7) 0x56feac518dc363dfb4 2116 5, 70, 281, 71, 285⟩), (553,⟨rootShift (F553*553) 0x4e4d2c017ce3c117e1 2119 5, 395, 456, 136, 157⟩)]
private theorem check553 : (certs553.all fun (r,w) => w.check (F553*r) S553) = true := by decide +kernel
private theorem sBound553 : T553 < (S553+1)^2 := by decide +kernel
private theorem matches553 : (certs553.map Prod.fst) = cores (exps553.map Prod.fst) := by decide +kernel
private theorem T_eq_553 : divProd 553 = T553 := by decide +kernel
private theorem fact_553_checked : F553*T553 = factorial 553 := by
  change F553*T553 = factFrom 1 0 (500+53)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_553 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 553) : factorial 553/Q+1 ≠ y^2 := by
  rw [T_eq_553] at hd
  exact exclude exps553 certs553 fact_553_checked (by decide +kernel) (by decide +kernel)
    sBound553 matches553 check553 hQ hd
private noncomputable def F554 : Nat := 0x2aaddc0d7caa1060a85fc25ad7852839bc261560c78bd7f67cfe01520742d94579db230123a0ea76ef7d6e004e683d3b7b66308c785b2fc37c0a28050e027f49e4c9ca98b122ae99339abaf878351c99b9b7d1ebb1930c2dfd2d5a0ffa3409c6ac59719a83d4cccbb08982437063f027472e3ffa8b850e9e701d61a5d53b200ff2c1358b593f645db288f4d0ac7974a9323217a6c6efe58f05d76567e9af8fe321a6b22f228d80b04225fda1b6c96bdb0a014ad889b1b3de18c71100824c4b4d15a176ec3a31571963ae0c5d08d76db2dfbf58aa30bd0d27683964c5bee26b49c6ccce1607f2319147ed96c53a7509b2de2b42128e629fbd5dc95eb8d24664db30f181c2d3516b6dd462f4f068201ea4d61e8c5ef12df33227ce61700aecf09e1cfbef849e6ba3ede0bb580659d75ea6bd8056379407e5a45ee92a21bf5abe6a7294a1966f61a4e5299913410397baa824a9c6a2e8938ea04b04c2a64f8cb14821a122c8495574474eb9994adb6cb4744d5846d5f53b95939169016d8d382a0c1384e7b90054c21956e74db0a39e617f17584cfc1de31602f4ea8659734b2ebbc2a809500e55a2ccccd96ef11def970bc52f3f9b97f4da1c024bb36ef57c4497533d03389581aef3a102c55419300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T554 : Nat := 306916
private noncomputable def S554 : Nat := 554
private noncomputable def exps554 : List (Nat × Nat) := [(2, 2), (277, 2)]
private noncomputable def certs554 : List (Nat × Gap) := [(1,⟨rootShift (F554*1) 0x4e5f49a91eddf0bac7 2119 5, 117, 274, 196, 459⟩), (277,⟨rootShift (F554*277) 0x4b57c72df77d86a2c9 2123 5, 129, 247, 211, 404⟩), (2,⟨rootShift (F554*2) 0x6ed5c60c2bbabf6d81 2120 5, 95, 382, 48, 193⟩), (554,⟨rootShift (F554*554) 0x6a8d098c75958556a9 2124 5, 299, 462, 288, 445⟩)]
private theorem check554 : (certs554.all fun (r,w) => w.check (F554*r) S554) = true := by decide +kernel
private theorem sBound554 : T554 < (S554+1)^2 := by decide +kernel
private theorem matches554 : (certs554.map Prod.fst) = cores (exps554.map Prod.fst) := by decide +kernel
private theorem T_eq_554 : divProd 554 = T554 := by decide +kernel
private theorem fact_554_checked : F554*T554 = factorial 554 := by
  change F554*T554 = factFrom 1 0 (500+54)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_554 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 554) : factorial 554/Q+1 ≠ y^2 := by
  rw [T_eq_554] at hd
  exact exclude exps554 certs554 fact_554_checked (by decide +kernel) (by decide +kernel)
    sBound554 matches554 check554 hQ hd
private noncomputable def F555 : Nat := 0x139d87f8aa70161476c9c101d89a2a8489b7ca70f38873b3f23811703a1371e56aa07cf49d782a71afe9e491f90ac2b2f7d49880fe4141ac5d36498855b88a2f2dacf565ef892e5e8ec868c11244324b03593314653e733506897dd4ede146b45c0004c189396e3428518b389a83b53647655c7b73dee34989eb0ff085adf9cbbf7239a4e070db3e58d44623909d1a201dd7ca3921ae95ff7517b3bf938c2c1b0995eaf9e2120bbc881df050e35af4667fc165b891f361168bd87665d6a0e7dcb8bd42d2461ec9452ac43ca9799793f9e5468f84d962276762208738970c511aeecb9fd6691b2d64c4e3dd3393887cc96e0dc96c224330fa0512ff57ec5c43e05739596977fd73b466a34a6b1067205046060397bea4115b0da9ab0245efb433572803c2ef61dcaa56a47b972c6966ee4f33f20cbaa11f0ef13b1bade08b8708cfabc69cd315120cfc7ecebbd48b1b6fba0ef1be15aa2ce4e562c4d98c67cec6bfb96d6d3ed1f9c09957ad37d44565bc9cc1dc795ea515898aed3efcc953c3ab2d1169d9d6e929053726723ed8d66705e6e0547b3a28e84b156e045495d62f2a0fb660d507e143abfa9cf8f093dc2888719aeb8fe6d813edf92392cea8f64acae32e397d83c49a81b89e52ae400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T555 : Nat := 94879400625
private noncomputable def S555 : Nat := 308025
private noncomputable def exps555 : List (Nat × Nat) := [(3, 4), (5, 4), (37, 4)]
private noncomputable def certs555 : List (Nat × Gap) := [(1,⟨rootShift (F555*1) 0x739a8e56c927d2b331 2115 5, 68404, 150985, 137001, 302396⟩), (37,⟨rootShift (F555*37) 0x4c05429957d8174d37 2117 5, 190952, 279217, 77681, 113588⟩), (5,⟨rootShift (F555*5) 0x67662cf448a8b80d4c 2116 5, 15003, 221392, 8173, 120605⟩), (185,⟨rootShift (F555*185) 0x43feae24f4214c2905 2118 5, 10467, 206398, 6742, 132945⟩), (3,⟨rootShift (F555*3) 0x42be6cc4ee56ff1a57 2115 5, 468, 150239, 851, 273191⟩), (111,⟨rootShift (F555*111) 0x57c7ed75956d553169 2118 5, 202595, 202973, 187052, 187401⟩), (15,⟨rootShift (F555*15) 0x77652042cadcc0044e 2117 5, 161209, 267716, 53421, 88715⟩), (555,⟨rootShift (F555*555) 0x4e8380c862d9b8539b 2119 5, 43607, 48253, 237905, 263252⟩)]
private theorem check555 : (certs555.all fun (r,w) => w.check (F555*r) S555) = true := by decide +kernel
private theorem sBound555 : T555 < (S555+1)^2 := by decide +kernel
private theorem matches555 : (certs555.map Prod.fst) = cores (exps555.map Prod.fst) := by decide +kernel
private theorem T_eq_555 : divProd 555 = T555 := by decide +kernel
private theorem fact_555_checked : F555*T555 = factorial 555 := by
  change F555*T555 = factFrom 1 0 (500+55)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_555 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 555) : factorial 555/Q+1 ≠ y^2 := by
  rw [T_eq_555] at hd
  exact exclude exps555 certs555 fact_555_checked (by decide +kernel) (by decide +kernel)
    sBound555 matches555 check555 hQ hd
private noncomputable def F556 : Nat := 0x5bdcd1b1bae09755bbf1e36053166e9e97a0f4d2ec6bac720ae9292823482dc5f7f780a6dc7532b9a86f389c0988a4a96aad5df3861a79f4742011f512e30815e78e55f1dfd2a80017769be24f335ee715a2301b2e602ffc1177952c4af825c4fae31f8b666942750477f4f312fbddbb1e4b249ce5fbe5afa336ba86d1bbab79f59815103eb24b18497430e2ee1c6ced485e276ced03c5e1a088587cb50e65e98f0d45af8b3378735669feb537a4690a0994bf6337644426abc6c54e09c4f2b3bf800fafd15cc3fd9e779dcdcf0c6ffbfd867bd40fc9d340c7873240ec1c151943c13dd7ad47154dc169f9c05b9826ec8caf28ee15a9a45f4afd41db136afec3448ef4ced63723044d98a9f6666642125ff0001781fa1db6da4fddb7856f399762e3473888aaf5cf12db8abe6bc4c8f9870958f1beb53e11315dc08022a8202673f90c701fa47f70f691b0d7eb3133595f272f159a815883d99375c27fad913df286b6b8eb736369bdea8ee4242c4787bc4301f4326f022b0e50ebc1a43b42dca148cb37e5d4c5b836228e27b1686214034c59cad46e64438c157d9be905adc1a9c82335ef217d79d8715e745e2fa757676041dd8bd52d8dc96c5cf227964ccd75d1c792187d219a440e11bec61fc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T556 : Nat := 171879616
private noncomputable def S556 : Nat := 13110
private noncomputable def exps556 : List (Nat × Nat) := [(2, 6), (139, 3)]
private noncomputable def certs556 : List (Nat × Gap) := [(1,⟨rootShift (F556*1) 0x6ad6d62c89703a2554 2124 5, 3385, 8664, 3469, 8879⟩), (139,⟨rootShift (F556*139) 0x487ef1041aa5601756 2127 5, 2221, 7936, 2139, 7643⟩), (2,⟨rootShift (F556*2) 0x4b8bf648743f36c469 2124 5, 7391, 10999, 1985, 2954⟩), (278,⟨rootShift (F556*278) 0x66864e85c3756736b3 2128 5, 2124, 11225, 653, 3451⟩)]
private theorem check556 : (certs556.all fun (r,w) => w.check (F556*r) S556) = true := by decide +kernel
private theorem sBound556 : T556 < (S556+1)^2 := by decide +kernel
private theorem matches556 : (certs556.map Prod.fst) = cores (exps556.map Prod.fst) := by decide +kernel
private theorem T_eq_556 : divProd 556 = T556 := by decide +kernel
private theorem fact_556_checked : F556*T556 = factorial 556 := by
  change F556*T556 = factFrom 1 0 (500+56)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_556 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 556) : factorial 556/Q+1 ≠ y^2 := by
  rw [T_eq_556] at hd
  exact exclude exps556 certs556 fact_556_checked (by decide +kernel) (by decide +kernel)
    sBound556 matches556 check556 hQ hd
private noncomputable def F557 : Nat := 0x3ad1da8fcd8b7290e3a120a4ec23fd25f7a875d6586cbd9e0a9b4f05f9f3313c685100bf11691a19f85eb8edb9cf0f5744fee64c15d97eb738915d4903591cb840e6bd58fd1675e17ce60a5e1982717ed1a0301e85b54b6e01c3f934d917d29cafe4e89d94c3b72321c3b62c42776b878604a5233f06a2c3827efed9f369a2daf17f8221c98dc6bf2ecf79ddc3fe95154cc52ed56be4d9508b2358e4efc90a5456c8537f0b9ee5aa8d6e62ecab0af3806afa7775a578892ed10764336ec784573ca2d1a555838a6b8de71d179ab42da9b7ff2bcc6090ec922c99159301b96f40c00c1b00d7c0839ea0333b04372ae2d970d09f46960889fc1ad5bc2e8017737c76274b2d6289bc65af3e8f98e5dd0f23948825e24d51cb1de5d21d24286407aaaa3bbce53572d3afc42a090b033c8bb7653739c8ac465c281b9b849a4096d5c3d89c38fb388c02b87fce294139095e160c32249f04a4ccb5ee96d625fceb35df83c8d2be1c8d0b6525cc34b8c96f0ed817f0e983aae16009db32eb7c4670289cd1a496745a5f19869268473cbf85413b928c9397103618069fd58e4035f9da83a895f2a7029de20ff62d1f3ec59b2a2996106e4cf907184acb2718bd7e9dd9d4cb05fdb59c2a7a49a71e1863e6ab58b6783000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T557 : Nat := 557
private noncomputable def S557 : Nat := 23
private noncomputable def exps557 : List (Nat × Nat) := [(557, 1)]
private noncomputable def certs557 : List (Nat × Gap) := [(1,⟨rootShift (F557*1) 0x42c23f8de8a7059bef 2137 5, 1, 5, 4, 19⟩), (557,⟨rootShift (F557*557) 0x5a8462c9c186400443 2142 5, 15, 23, 2, 3⟩)]
private theorem check557 : (certs557.all fun (r,w) => w.check (F557*r) S557) = true := by decide +kernel
private theorem sBound557 : T557 < (S557+1)^2 := by decide +kernel
private theorem matches557 : (certs557.map Prod.fst) = cores (exps557.map Prod.fst) := by decide +kernel
private theorem T_eq_557 : divProd 557 = T557 := by decide +kernel
private theorem fact_557_checked : F557*T557 = factorial 557 := by
  change F557*T557 = factFrom 1 0 (500+57)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_557 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 557) : factorial 557/Q+1 ≠ y^2 := by
  rw [T_eq_557] at hd
  exact exclude exps557 certs557 fact_557_checked (by decide +kernel) (by decide +kernel)
    sBound557 matches557 check557 hQ hd
private noncomputable def F558 : Nat := 0x299e5a9a9f07682f7d8b383195cd3e464788df80645282e6f30f82627b7a6a0bf5dea4d53022f780b384767a056679bf820e80219e57f12b70207a97e532622c58cdc130efbfde2b19366663bc756786960c591b151f4b3b8733af8e9c208bb684331132405d0aeb72d78a8cff60ec7da07cbc7ab31dec669d0f4b800d9fff4065d754cc5a988072d7aff9759cb652f2d90ad0979599e0f0ceb1bb67463c11278682c893446c5fc7813ae94b33f7a14f4ff00741812be6d680b8e3c728f8e80ded85dc64c50b1eb2b704ea47054925ae94cc515132d1e066158bbad981be2416269cac6a48514257952f02a5f2af32bd25e35c226dfc92449d8f0d4fdb97b3834db31b0c570c89648b71c32aa57f73a533b8273fb05251f7d78ee613136d8e763fd6ddcdb051359759c0b006f6831bef080055bdda4d0de87157ea533fa7f7f08833aff34d3fc422a4744af79fffdf7fff1b9ca6f467f87eec62b7fa00463cb29b4d6127cfb145c5960f5a7a4ebc7476692aa14ba254c21d16038045d610a0463cb8fd62566b2653e70d28846d5b8be2eb7e610163b7a54f90433a73adee5ac09205056ba37ef2ff209863ea5ccd3e60bf42ccb0be0079be6bd05e9777aa12199e4aa1d2971b6a6d403a8645bb880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T558 : Nat := 30185973998996544
private noncomputable def S558 : Nat := 173741112
private noncomputable def exps558 : List (Nat × Nat) := [(2, 6), (3, 12), (31, 6)]
private noncomputable def certs558 : List (Nat × Gap) := [(1,⟨rootShift (F558*1) 0x4f5d51102916467177 2119 5, 14277765, 21091364, 111813629, 165173047⟩), (31,⟨rootShift (F558*31) 0x7208c8481e926811cb 2122 5, 91615733, 147215336, 38198548, 61380419⟩), (3,⟨rootShift (F558*3) 0x5ba46a9e443b69a3ca 2120 5, 91164174, 98316929, 136523135, 147234761⟩), (93,⟨rootShift (F558*93) 0x41d675f39bebd74fc9 2122 5, 59419458, 125789051, 29922485, 63344923⟩), (2,⟨rootShift (F558*2) 0x703d0656c49b2e9c4e 2120 5, 26296514, 45692665, 96052873, 166900896⟩), (62,⟨rootShift (F558*62) 0x50a26a139be7f4737c 2122 5, 58046130, 139484291, 16840631, 40467874⟩), (6,⟨rootShift (F558*6) 0x40cd05033d1f132e72 2120 5, 141112043, 153504276, 18925329, 20587321⟩), (186,⟨rootShift (F558*186) 0x5d1bce9609fd6c037e 2123 5, 11240045, 33528378, 48952932, 146023651⟩)]
private theorem check558 : (certs558.all fun (r,w) => w.check (F558*r) S558) = true := by decide +kernel
private theorem sBound558 : T558 < (S558+1)^2 := by decide +kernel
private theorem matches558 : (certs558.map Prod.fst) = cores (exps558.map Prod.fst) := by decide +kernel
private theorem T_eq_558 : divProd 558 = T558 := by decide +kernel
private theorem fact_558_checked : F558*T558 = factorial 558 := by
  change F558*T558 = factFrom 1 0 (500+58)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_558 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 558) : factorial 558/Q+1 ≠ y^2 := by
  rw [T_eq_558] at hd
  exact exclude exps558 certs558 fact_558_checked (by decide +kernel) (by decide +kernel)
    sBound558 matches558 check558 hQ hd
theorem band_549_559 {n Q y : Nat} (lo : 549 ≤ n) (hi : n < 559) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn549 : n=549
  · subst n; exact exclude_549 hQ hd
  by_cases hn550 : n=550
  · subst n; exact exclude_550 hQ hd
  by_cases hn551 : n=551
  · subst n; exact exclude_551 hQ hd
  by_cases hn552 : n=552
  · subst n; exact exclude_552 hQ hd
  by_cases hn553 : n=553
  · subst n; exact exclude_553 hQ hd
  by_cases hn554 : n=554
  · subst n; exact exclude_554 hQ hd
  by_cases hn555 : n=555
  · subst n; exact exclude_555 hQ hd
  by_cases hn556 : n=556
  · subst n; exact exclude_556 hQ hd
  by_cases hn557 : n=557
  · subst n; exact exclude_557 hQ hd
  by_cases hn558 : n=558
  · subst n; exact exclude_558 hQ hd
  omega

private noncomputable def F559 : Nat := 0x7fbffc902178e0fc4ebab112459bb01e22ab58f966ece366039be57acb40e9bc8a3fb34ab6b80f069810bb5ac863c860b4c0ab49176d1f6a980b15ebf7d38532f0b5415fd6b578e0247c652ddaee7f0ce483bc33b18c3d09b03c3828509e48ba74222f1186a5479329477171d2a974dd9d9f9eb077f1c014ab1c99a16a43b75a57086fc606bc851e8c534f1bfe65b8f38d758c276f4822e71986e7ffadecc1610390eb030b75eef3e08fa1056a749c78dbfaf0e5f90a73d21cfa82e362599b95535e7d8f5eacb70e2b2098e099b86fc12687808454f36e83abc28924a192c85db506d4144ba8bfc097bc8c426ed0e1facc1a1cf693421fa33600dc2b5cb4893cf996e4ed143c48ee52550f44e1dd38b0c93d17f9c82e0945b7d5efa0bb25048ee060224e65486a1f01fe422c6c36adeacc2228a6f84efb73eb1a0b141970959ad74227386fa033b82cd95d9623c252e19c0a7539d03a93e4ae83ccef4e9c3b648ef465f5c4579d27384cc4b964ce115fba6ff99f1f71c87eda23dcc779af5dfcdd7d432654852691cbb9f907e09af6bf7a50401b0b626c589b08e9123139031260875bdcaab5c7f1dbb913b6e448b999cc584d28121cdf65902c5be79c7f0e743dda61d82c0b6242c378f015e950514014e5e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T559 : Nat := 312481
private noncomputable def S559 : Nat := 559
private noncomputable def exps559 : List (Nat × Nat) := [(13, 2), (43, 2)]
private noncomputable def certs559 : List (Nat × Gap) := [(1,⟨rootShift (F559*1) 0x5a9923f0280eb1fbf4 2142 5, 113, 165, 276, 403⟩), (43,⟨rootShift (F559*43) 0x6e875db228d62f6ba7 2145 5, 29, 85, 188, 551⟩), (13,⟨rootShift (F559*13) 0x64827aa29577a13b49 2144 5, 105, 481, 31, 142⟩), (559,⟨rootShift (F559*559) 0xf53dc7c10a23e70129 2147 5, 243, 287, 359, 424⟩)]
private theorem check559 : (certs559.all fun (r,w) => w.check (F559*r) S559) = true := by decide +kernel
private theorem sBound559 : T559 < (S559+1)^2 := by decide +kernel
private theorem matches559 : (certs559.map Prod.fst) = cores (exps559.map Prod.fst) := by decide +kernel
private theorem T_eq_559 : divProd 559 = T559 := by decide +kernel
private theorem fact_559_checked : F559*T559 = factorial 559 := by
  change F559*T559 = factFrom 1 0 (500+59)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_559 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 559) : factorial 559/Q+1 ≠ y^2 := by
  rw [T_eq_559] at hd
  exact exclude exps559 certs559 fact_559_checked (by decide +kernel) (by decide +kernel)
    sBound559 matches559 check559 hQ hd
private noncomputable def F560 : Nat := 0x87f5d04d6f2de181d1c82424149d3010cf0a30e42bc81d925e20afe116be299d59a2bbab0ba239a9fd09cf035cde97b8108547f3920311b5c2ace4770e129514bc1b8a564555cdfbf90aa068ec0b076588bbbce20bf83759296e6b2118a8665ad28cf1b07e885ae1434a90db391ae9f61e767c9bae3447e356df5d36ed90faa1cba5ab40543a16b34bd52ac0ba30f6b52fedb6f903348f9d7b0b395914b1710790b82a344112a0d8167f3382f6320d50ce498fa5b1cc51ab328273608d685c195611ebc4386500d9937be9c2275b21e749a5e4a25d603b8456344b4a42ff1ee0371c70e71b6f23c39c34a6924a905422fe161b13e13fdf173fa6ece78fed4f7b9723b6da2cb02427e7d65d93281c0f11b8be7d2710bcb33caabfea0d0f4968fe38c31f45f9880c2dbfddcd8101b9683f9dc5dea65cdd97ebbd103506bedde644ccff2ea4dfc1cbfe582f02cd90da3c951555c9a3e428b539a291a223f66aa99500f2d86f6636814e7d17b2ed83cada78feb709f98fe848371830284d351e3a0323ecfac103b813edab8e4d9b63a8dc113e036a442cc6f8de89c7b6d17839676c77eff6d6ee67637f1a1d6a4c7690d164d3fb3185744d0c82f340bc03c67eada037364653c7d98d0bbf04375297af0a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T560 : Nat := 3033054890961141760000000000
private noncomputable def S560 : Nat := 55073177600000
private noncomputable def exps560 : List (Nat × Nat) := [(2, 40), (5, 10), (7, 10)]
private noncomputable def certs560 : List (Nat × Gap) := [(1,⟨rootShift (F560*1) 0x2be8f9cf006b688627 2110 5, 27365011080445, 50748069073106, 13194195510116, 24468469723731⟩), (7,⟨rootShift (F560*7) 0x2131610623c2ab899d 2111 5, 10446375119093, 36630081423673, 14587992249888, 51152609190211⟩), (5,⟨rootShift (F560*5) 0x27463c03175e3e8e55 2111 5, 5549998582811, 28841601075524, 8240694292198, 42824302351541⟩), (35,⟨rootShift (F560*35) 0x3b6092db5a1bbd46e3 2113 5, 6924568128343, 9443524013606, 39069681451218, 53282091843149⟩), (2,⟨rootShift (F560*2) 0x3e1923f4a3d9e8f066 2111 5, 4955176951873, 18084354173184, 11654113798057, 42532713472319⟩), (14,⟨rootShift (F560*14) 0x2ef11bceef6c6f6ee4 2112 5, 40121149608567, 46696484926294, 21397126950418, 24903838146573⟩), (10,⟨rootShift (F560*10) 0x378ad5ad87b8a46506 2112 5, 12260553740795, 26380418300394, 18948562576974, 40770671336689⟩), (70,⟨rootShift (F560*70) 0x29fc6dc01bbb01647c 2113 5, 7148403016277, 34628430346829, 8646024066133, 41883234824528⟩)]
private theorem check560 : (certs560.all fun (r,w) => w.check (F560*r) S560) = true := by decide +kernel
private theorem sBound560 : T560 < (S560+1)^2 := by decide +kernel
private theorem matches560 : (certs560.map Prod.fst) = cores (exps560.map Prod.fst) := by decide +kernel
private theorem T_eq_560 : divProd 560 = T560 := by decide +kernel
private theorem fact_560_checked : F560*T560 = factorial 560 := by
  change F560*T560 = factFrom 1 0 (500+60)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_560 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 560) : factorial 560/Q+1 ≠ y^2 := by
  rw [T_eq_560] at hd
  exact exclude exps560 certs560 fact_560_checked (by decide +kernel) (by decide +kernel)
    sBound560 matches560 check560 hQ hd
private noncomputable def F561 : Nat := 0x7e9d5677d2a113a998a771ae4ed33cb1352451488c96cb41bfd04119f968ecf980e6ecda1760dfa010da2d4a93c0e04d4724bf5a66d6295b9cd66861d4bcfc3501a93c623e52d613ee3229a90e4786c219b59f51865a99c8125f7109554f353369595054aef65722594bf915f6e2f15511209144b8a179b464c23413410beeff2a026c2822674ef464318410808b20a0a1c479f28cfc924580dff0d6dd6342b7c156adf4d96fee16754429628f50fb25dbcbacabb35389add703b57bfb999de5996f87f3b20cf1ebd207148b3f4c4b1ec629afc1390a8f1b646a22f72f4007bbc874aae5c6bb7a81846db32e0fc21d5c32ffd629d1ea4d4b0bf480fffd1a97de3f5af86ea97bb46e9bff27d15a57994db1479f49c88b33e64efa2b6fed5c37f0dd3d539372ede51a8a1373a1500c7dfda9e33156f22dc8029150bcee9302e084f629d591adb4ddfa69c68a81968aa3a134b8bcba4a78cfc9acfb66e80da36d1a638127fd57a0e359b1df5a7f574d21008216babf9f471d7c3775d62b8142d7a59b61d27c51c33e3161f2c9c14e504e23c197ab0828bd5b7dcb9013059367b2148af77c4a65c3eb22dfde4ff4119453e4a9ad1846be856f32ce3293c3161ddafbf71f7593e01a0c9fc0afccaef2900956087a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T561 : Nat := 99049307841
private noncomputable def S561 : Nat := 314721
private noncomputable def exps561 : List (Nat × Nat) := [(3, 4), (11, 4), (17, 4)]
private noncomputable def certs561 : List (Nat × Gap) := [(1,⟨rootShift (F561*1) 0x5b00e4e9934f43fe58 2142 5, 199519, 238166, 74899, 89407⟩), (17,⟨rootShift (F561*17) 0x58494ea2f82174a056 2144 5, 161584, 302629, 15341, 28732⟩), (11,⟨rootShift (F561*11) 0x6dc11c8f9282216a47 2144 5, 19115, 78788, 74202, 305845⟩), (187,⟨rootShift (F561*187) 0x6a7a33ba493730624c 2146 5, 63651, 255256, 16108, 64597⟩), (3,⟨rootShift (F561*3) 0x6914efaee96f14cf0c 2143 5, 150469, 252930, 173302, 291311⟩), (51,⟨rootShift (F561*51) 0x65f1bdd704300670e3 2145 5, 29830, 160891, 30361, 163755⟩), (33,⟨rootShift (F561*33) 0x7ebbbff64aa4acc48b 2145 5, 149582, 164007, 187763, 205870⟩), (561,⟨rootShift (F561*561) 0xf5e61f065b5e5581be 2147 5, 45123, 183844, 45298, 184557⟩)]
private theorem check561 : (certs561.all fun (r,w) => w.check (F561*r) S561) = true := by decide +kernel
private theorem sBound561 : T561 < (S561+1)^2 := by decide +kernel
private theorem matches561 : (certs561.map Prod.fst) = cores (exps561.map Prod.fst) := by decide +kernel
private theorem T_eq_561 : divProd 561 = T561 := by decide +kernel
private theorem fact_561_checked : F561*T561 = factorial 561 := by
  change F561*T561 = factFrom 1 0 (500+61)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_561 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 561) : factorial 561/Q+1 ≠ y^2 := by
  rw [T_eq_561] at hd
  exact exclude exps561 certs561 fact_561_checked (by decide +kernel) (by decide +kernel)
    sBound561 matches561 check561 hQ hd
private noncomputable def F562 : Nat := 0x5321577c17a4b41efc815d99f2693a6b9d00a5d5e8fefa792577d7eab3c7c6123db0a78ba83e370c9f9bb842ed6a2a3dceafb86542742f25f5d0c62db77150045fb83989984de9414eaaa39ca175e6cc871c3ad4497604eb361f89eb311d45e3ca97b5c0f1130b50babbeac2a36c478936ef5b6c0d3e0f6c05a87b1b5c22c114ba7ec01547ec9ba59bf3b686c424884f9519325e91850e7196c9fdbe07804ce8ff8cf7e9d1e76d588ed13e8e14ab0d7aeeb81a099d6435943a82da6ffbbe22ce9d73b3f058ca87515714876ab4b261e9047af56d38c638bd8c3b5a308714c20529734ec594dbd2bd8771994e5e9a999963adeec50c7f427186f376a122bbeed2702a2a0ac48ec1560ff36cd45d528fa1bb9f46d430aae7a12f938edfce37871b3e29aeeea61ecb9e69c497e83658cf10835b87729f0953d937398d9dfac91ecb13a3842a8c550ef205c8f0479258831ce7ce7a1055101656d9293ec2384d20307cf6da3f022672f3e3fd8254e19420779fc1c32df7ba8ed0ef57fddf9754b3d2130021293e246a18a7908ed5e825ca47867288e0e225b70672a51a7618775cea7111d8165a2e522425c288f24cce481829ee545f97f13796723baf0a3c38cf77242adc09b75ee89dae0adb9e2d260908d364c3396850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T562 : Nat := 315844
private noncomputable def S562 : Nat := 562
private noncomputable def exps562 : List (Nat × Nat) := [(2, 2), (281, 2)]
private noncomputable def certs562 : List (Nat × Gap) := [(1,⟨rootShift (F562*1) 0xe09efc6c594f49874f 2156 5, 26, 49, 277, 522⟩), (281,⟨rootShift (F562*281) 0xd66572e741ffe10ba6 2160 5, 64, 553, 25, 216⟩), (2,⟨rootShift (F562*2) 0x9ed4c059115b5c2c62 2156 5, 219, 475, 148, 321⟩), (562,⟨rootShift (F562*562) 0x9799df8120d146bfd5 2160 5, 102, 211, 175, 362⟩)]
private theorem check562 : (certs562.all fun (r,w) => w.check (F562*r) S562) = true := by decide +kernel
private theorem sBound562 : T562 < (S562+1)^2 := by decide +kernel
private theorem matches562 : (certs562.map Prod.fst) = cores (exps562.map Prod.fst) := by decide +kernel
private theorem T_eq_562 : divProd 562 = T562 := by decide +kernel
private theorem fact_562_checked : F562*T562 = factorial 562 := by
  change F562*T562 = factFrom 1 0 (500+62)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_562 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 562) : factorial 562/Q+1 ≠ y^2 := by
  rw [T_eq_562] at hd
  exact exclude exps562 certs562 fact_562_checked (by decide +kernel) (by decide +kernel)
    sBound562 matches562 check562 hQ hd
private noncomputable def F563 : Nat := 0x190a33be3a8e261a325e466de226a6af10994533a3efa77994236e6b2bb96d5f181171237ec4076c5f26735b36cba1abc07ce95a8e2987809ee02be59eb893526545f962bc3e7dc1a21e418aaa9947ae3cb5668f58059ac0ca3c3576b5f9f9807a52bce8d70d54c147d320d933221a372a6a4e6956a820bcb15f4cded07b5ee90aa1b44318fb5aacfceec38b6d5e2207faa0c82e40b494470263a51c6879eb0a919399dfafb005ad73fab267e3653aee369e37a5c3e6c26c7f34d0a44993b8337ca8ad23e5fab70ce5eb08bf09e01822644fba636f6122f0c61893ad4c7c2665f68981aadf13cba503275d65bd5a70c2962890c2de00e8073a9e5f0c4eba9c1266758f4c60cf20e7b88b7a58a281218fff07dca1638dc6878ad8e201d5393543da7425b755cd18249e0b4da29bb8b594d11506972c3bdaffd654a7b2651d6af4bad1198c21e791e1b1f293b20aea85b429a9af3fe1e339be9666dead97dde93162f009e289198d518afd28ed29b7725c9040a8d69d55b34b1a8be0d20470ed2f07a5a2bd107e0f6e1f9ef8aa19ee3c0315d5094f3ed64cb662f1cfadb0e41a1e84e15836d19762516fd8ade87dd70572b9474fed90401216a2b60ebc24fe3babbac6a1e9b43a083098bfb8c14fc8ec2a26cea296cf75d2d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T563 : Nat := 563
private noncomputable def S563 : Nat := 23
private noncomputable def exps563 : List (Nat × Nat) := [(563, 1)]
private noncomputable def certs563 : List (Nat × Gap) := [(1,⟨rootShift (F563*1) 0xcca30fdf854af75f07 2165 5, 2, 9, 5, 22⟩), (563,⟨rootShift (F563*563) 0x89fd9f73c6d76e6f66 2169 5, 1, 13, 1, 12⟩)]
private theorem check563 : (certs563.all fun (r,w) => w.check (F563*r) S563) = true := by decide +kernel
private theorem sBound563 : T563 < (S563+1)^2 := by decide +kernel
private theorem matches563 : (certs563.map Prod.fst) = cores (exps563.map Prod.fst) := by decide +kernel
private theorem T_eq_563 : divProd 563 = T563 := by decide +kernel
private theorem fact_563_checked : F563*T563 = factorial 563 := by
  change F563*T563 = factFrom 1 0 (500+63)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_563 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 563) : factorial 563/Q+1 ≠ y^2 := by
  rw [T_eq_563] at hd
  exact exclude exps563 certs563 fact_563_checked (by decide +kernel) (by decide +kernel)
    sBound563 matches563 check563 hQ hd
private noncomputable def F564 : Nat := 0x10f9bf3d99ba8ce355d4485403ecde16b9d2e98642ecc4175e4d97d0c622c4f483194e1bee11c408d12546cb5c8657b3d530cbe4cfa57ebd132767b3327a54acca8c92776a9562f7f97272bf15811b052acd7049deffa7ecc1dd12e89535166f9d344b80f33d64af016505f56ae65c9ad1696343ba0741c21aefffa961f0b069949a24517ffc72b7fe5fc333bb011148e379cc6ac554fedfd2d3fa94d54b1ceb4aba65c9ee05a9ed487d1abb241d3d9a62776b62608d0becd4c0cc93f6718df7c85c10c18eb5072fe3c1ffa5a90fc6e553b7cd20f6885496e556bb8e6c4e8639cb38386d2bcefbe5dd4a2c0a6c215682bffddb9041be34e4b2310a0043ee2700e8548ae0e22eb609c81ab97ed6b6e4af7971d887257b3095997cdfdc6504b9d1693b972c9f08d0c3ed7466ed1004947186e6dafef6dec7212ee77ade09ed8516978320a230cd4f27d2dccc0e4986575eb468ba0791267ad974743afb79d93b76c4a8ed2029d051191c22c5659bc1cfbcdd2d0755fcf2b0afc328764d91a8607c3019a7a2b5ebcd79730ab0497c09fc0a722e0dbfb07b6e99df701a37a590f429ecd7fc601d393bbbed87bde10d47160368ae9108bdd8208d82ca5168364b0f109f9ad813b383f5b130ca54d13cccd65dc246485db00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T564 : Nat := 32186564504948736
private noncomputable def S564 : Nat := 179406144
private noncomputable def exps564 : List (Nat × Nat) := [(2, 12), (3, 6), (47, 6)]
private noncomputable def certs564 : List (Nat × Gap) := [(1,⟨rootShift (F564*1) 0xf888fbcd43bad01cb1 2147 5, 29518250, 145558019, 9610329, 47389681⟩), (47,⟨rootShift (F564*47) 0x9102a17a02500728b5 2149 5, 117467779, 148454872, 80072397, 101194877⟩), (3,⟨rootShift (F564*3) 0x8f7de6c2bfacbebff3 2147 5, 87638154, 100568759, 116561465, 133759571⟩), (141,⟨rootShift (F564*141) 0xa771859058f441bda5 2150 5, 9292559, 50428186, 24376736, 132285905⟩), (2,⟨rootShift (F564*2) 0xafbda8488cfb4a895e 2147 5, 2188123, 16251621, 22438942, 166658447⟩), (94,⟨rootShift (F564*94) 0xcd1353f173c244300a 2150 5, 7898635, 167902041, 2185866, 46465163⟩), (6,⟨rootShift (F564*6) 0xcaed94e1e17c268d82 2148 5, 8431281, 154404682, 7786426, 142595251⟩), (282,⟨rootShift (F564*282) 0xeccd008fcbf52f2fa5 2151 5, 96048451, 174063024, 16779273, 30408101⟩)]
private theorem check564 : (certs564.all fun (r,w) => w.check (F564*r) S564) = true := by decide +kernel
private theorem sBound564 : T564 < (S564+1)^2 := by decide +kernel
private theorem matches564 : (certs564.map Prod.fst) = cores (exps564.map Prod.fst) := by decide +kernel
private theorem T_eq_564 : divProd 564 = T564 := by decide +kernel
private theorem fact_564_checked : F564*T564 = factorial 564 := by
  change F564*T564 = factFrom 1 0 (500+64)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_564 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 564) : factorial 564/Q+1 ≠ y^2 := by
  rw [T_eq_564] at hd
  exact exclude exps564 certs564 fact_564_checked (by decide +kernel) (by decide +kernel)
    sBound564 matches564 check564 hQ hd
private noncomputable def F565 : Nat := 0x36f87c4880ace43302e4b2fbb8d27578eb4cbd85363388fc69adecc6d090076ef8a3a0fa6068b2b425fbab140f7e6dc603aa025ad7490f866f5c6608279106c2da7668b6fe51b6699e83c458741203c158a8c4a0ee45395ca1b14dc0aa6a1ef931b17cf2ba5ffde17d37f10a5c4f8ba94a6ea14e929f44dde70f90ce1b24ed730afc68c82c011f0e4576e5b5859943d05ea0c8e7f9ac99a6d91343509f9c5ba8d9e9026ee89bc000ff98b0d1ee3aed57e96b61991cc1fd95b46630bf8bbfa4297f7715de84b216fec20fe448b745c78f4bc703d698cc22810b5a45d771299c9818d53fa8373fe920613974b0dfb6a70cb5cf4537b0df008ca443237aafb2268792c20a2060391f2ec52be9ae1f41a4ea7f583b95879293f8b22e6883717b929adf28d26e5e02d627e437fa9c8f80852bfd61dc6c1d436e3bc5252fe4faf6dc7ecc46aac49ed96b4f20a471890c9f70c7af9917f1afd8f1a9deecaa2afbeae978885f42aba60e102c4b74887b00223ca765f1105547b01908b50bd088dd8efd7b42942f06eaa0a3226a5c26c8dab9700ceb17e5902be1759e95e360e456a608609b3bedffa6b2c9762a25f0b3b62f744b0e59b6f3812c08723ea5fa04cfe185d7cab885f5365a8e82a4a118d54ba29cd485b7e20152805899700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T565 : Nat := 319225
private noncomputable def S565 : Nat := 565
private noncomputable def exps565 : List (Nat × Nat) := [(5, 2), (113, 2)]
private noncomputable def certs565 : List (Nat × Gap) := [(1,⟨rootShift (F565*1) 0x8a1ced1077cb892dab 2169 5, 10, 331, 11, 364⟩), (113,⟨rootShift (F565*113) 0xcfe198d8bc30a66ee7 2173 5, 227, 318, 232, 325⟩), (5,⟨rootShift (F565*5) 0xf710645e866603de1b 2171 5, 335, 491, 131, 192⟩), (565,⟨rootShift (F565*565) 0xb9ef440e95f4dd6928 2174 5, 275, 402, 288, 421⟩)]
private theorem check565 : (certs565.all fun (r,w) => w.check (F565*r) S565) = true := by decide +kernel
private theorem sBound565 : T565 < (S565+1)^2 := by decide +kernel
private theorem matches565 : (certs565.map Prod.fst) = cores (exps565.map Prod.fst) := by decide +kernel
private theorem T_eq_565 : divProd 565 = T565 := by decide +kernel
private theorem fact_565_checked : F565*T565 = factorial 565 := by
  change F565*T565 = factFrom 1 0 (500+65)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_565 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 565) : factorial 565/Q+1 ≠ y^2 := by
  rw [T_eq_565] at hd
  exact exclude exps565 certs565 fact_565_checked (by decide +kernel) (by decide +kernel)
    sBound565 matches565 check565 hQ hd
private noncomputable def F566 : Nat := 0x791b8aacac3ce70e951f2df30116367c4a1d1de27793b298532a34bd7fc52535fb131c57d6bcc50785ec0940b22b9c9cbdb562852b81cefbaadda466a3f635cf22bf3c1509dd350f99e5185710b8cc58f81f0e1a7952a059655a91973ba123444c18f7c2753dbbba176c21bde8a5f85e71f34512b0e04045aa44864d5802c663e8a5a299de058b6b0b4c1a8ad2af000fe411769bcea0fbcef08bb6717956f6986aabe58839002430388a4ddacd352808797d2465d6575d981a86b7071a748c659bef1479ced484964ed9263eda5899db293fee79c40920c9902ddedcf5bf97cfdfcc78e02ed3224c98be0fc234decd37560e52173d86fa61b992ca9f80372c3d3659a1ee8df15a283d95f11bf0d827968067b71a1dfc831073d9a3a715cbe8d19685c3ce2e8cc699fd191318c58830edbe700fd71daa5cc5b695253736d299773b8374a520be4af9e53e05ac8a48f5255cac4b48a66d6e77567f6bd79f2e4f879289a18a15565f294df2b194fe5236822670d41cedd90663d5c7bbea482308f72bd8a600a2b1543d9809efe65d24c5fcc5912d090b3819ad59e8b2ff5ee7c0cc98a88faef1fc141ab9062d6e465846a378b20803ad7a8d8a85e61dffd214bddf335e3522477d1db7d94309c05cfd4d1c764b8edd4a8dfd50f4680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T566 : Nat := 320356
private noncomputable def S566 : Nat := 566
private noncomputable def exps566 : List (Nat × Nat) := [(2, 2), (283, 2)]
private noncomputable def certs566 : List (Nat × Gap) := [(1,⟨rootShift (F566*1) 0xba195ed7179aa73b23 2174 5, 485, 566, 6, 7⟩), (283,⟨rootShift (F566*283) 0xb0ffc4af85c106e6b6 2178 5, 349, 477, 379, 518⟩), (2,⟨rootShift (F566*2) 0x8397893f6cc51f3a81 2174 5, 497, 536, 51, 55⟩), (566,⟨rootShift (F566*566) 0x1f4a108d78ee395b737 2179 5, 11, 158, 36, 517⟩)]
private theorem check566 : (certs566.all fun (r,w) => w.check (F566*r) S566) = true := by decide +kernel
private theorem sBound566 : T566 < (S566+1)^2 := by decide +kernel
private theorem matches566 : (certs566.map Prod.fst) = cores (exps566.map Prod.fst) := by decide +kernel
private theorem T_eq_566 : divProd 566 = T566 := by decide +kernel
private theorem fact_566_checked : F566*T566 = factorial 566 := by
  change F566*T566 = factFrom 1 0 (500+66)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_566 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 566) : factorial 566/Q+1 ≠ y^2 := by
  rw [T_eq_566] at hd
  exact exclude exps566 certs566 fact_566_checked (by decide +kernel) (by decide +kernel)
    sBound566 matches566 check566 hQ hd
private noncomputable def F567 : Nat := 0x1899d7f10fa90c4b0947ca2bad9782242f3b61385d256a211c4e061967645d01613d274e96e69cd8be70e3feedacbbb3a10255a0de396ccc0d86fdcd3b177c351159de63f817dc413197064a148c6cd027aa2e0acc72a9746495583d5ac10a855b373af94d25e3503fc894ccfdad2660d2e1ba30ed7f7e3e6fd2e36371eef91ef0b10d75f878718985743741761b0cdfe910a62c636a05c055f2ce669b0b229b216f5735577f41fd21d0e7ed1562f8a6bf67ccc3da830170427874847bc2bafa43932ca7977fa406895e777723a09ccc4605b59437981c6c4b47b7b4be92424a47840c5490b7dfff13c93f907bca1da7658bfd315e178ea4900607f8938f2dc3027e69b1f0e8f9c363ac873077d7912d0cd8f97edfa31f35b5f8f80b32bd6b8f65d8d48c26afd50bbdb0800b85e47b06e76f72fd52e985986249578d13c46eb9bad5e7ac90a6a605f0c2f34b447a69629edcebe0161b08c43a0994a8e5014499f89825ba47a2c4a43dd2c50a4e677663fd0eca0a9f9694b8b72876222230c02f971934bee288253dc139b2e4e2c8c9c5e3390a9b2e3b1c323012bbb9b11bad4df8e01d18f44a5b7614dda1c7f4f0f824a2f7ebb5a12f2f43bd54195676ae5db4a12a673061ae6cf2dd14832d22b234f9fdf7b13d8790cca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T567 : Nat := 58602385427607
private noncomputable def S567 : Nat := 7655219
private noncomputable def exps567 : List (Nat × Nat) := [(3, 20), (7, 5)]
private noncomputable def certs567 : List (Nat × Gap) := [(1,⟨rootShift (F567*1) 0xce744f4ca359e1095f 2165 5, 4542993, 7516258, 3977275, 6580293⟩), (7,⟨rootShift (F567*7) 0x9c10973f9474098f7e 2166 5, 529804, 4118623, 609503, 4738192⟩), (3,⟨rootShift (F567*3) 0xee64972d8148a1f840 2166 5, 4449036, 7633625, 59045, 101309⟩), (21,⟨rootShift (F567*21) 0xb43547330890f220c5 2167 5, 242085, 383852, 4682288, 7424275⟩)]
private theorem check567 : (certs567.all fun (r,w) => w.check (F567*r) S567) = true := by decide +kernel
private theorem sBound567 : T567 < (S567+1)^2 := by decide +kernel
private theorem matches567 : (certs567.map Prod.fst) = cores (exps567.map Prod.fst) := by decide +kernel
private theorem T_eq_567 : divProd 567 = T567 := by decide +kernel
private theorem fact_567_checked : F567*T567 = factorial 567 := by
  change F567*T567 = factFrom 1 0 (500+67)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_567 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 567) : factorial 567/Q+1 ≠ y^2 := by
  rw [T_eq_567] at hd
  exact exclude exps567 certs567 fact_567_checked (by decide +kernel) (by decide +kernel)
    sBound567 matches567 check567 hQ hd
private noncomputable def F568 : Nat := 0x780b642c82d18510e80871ca7192712b9aaeebfb82193e2b3ba29145d9a1304b3b168c66cc6124df081f92be5c743ce82f21dd0609c82e6421b1e8279daf88fbf3745471a4c9159afbd5ece9dcbcbd418abba296d3a88df49cc863185ee1b4a6499fe30afb4050dfb8c4c79113040e22bae54efa9149735f479c0c972c8abadc8b12152d1f26c53c2ad382195b116fd304bed3e021a2db67e8312b34e32a98d84f139288f1b1e9f97cff9b7096cff12acd48aad88fc51bd033935a879253446bef21db51a7bf00232392046d3924626540238066705a0ff8dd3d20b478cd3f24adc612ea46ca3de9d6779f11d0e71026598beb52c8c049dffc638dedb70b99e450fa7a7d882c29f93938c8a3079c68badf49acd21b1b0293662004ce87666a0cf89dd925369d6b09a76a7db6d2c9d2b2954737a6ccb883394acf7f06bd8b130aec50d56ea6afd78d888cfe62c000649623d8ed4e5c174c943977e477beeadcf00670b5697875703efd96221c2879bfaa5c2184f0a12ca711317589537e450159e5776b772b6ff7eb3fbea40518a7798816264320bf004fbb3123b1111011e4493b860087cb303e69ebe3c1391a172479ce7c4ada6e07a12b9dd2e3bc641f7079dcb0509149e688563e12216a31402dea0e13f518edc1cab8939e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T568 : Nat := 104086245376
private noncomputable def S568 : Nat := 322624
private noncomputable def exps568 : List (Nat × Nat) := [(2, 12), (71, 4)]
private noncomputable def certs568 : List (Nat × Gap) := [(1,⟨rootShift (F568*1) 0xbaebdb30313cee13b9 2174 5, 162950, 234573, 113587, 163513⟩), (71,⟨rootShift (F568*71) 0xb177c3a2cc4beabf72 2177 5, 85038, 111763, 213583, 280706⟩), (2,⟨rootShift (F568*2) 0x842c5f3c540e0cbd07 2174 5, 68490, 220909, 45799, 147721⟩), (142,⟨rootShift (F568*142) 0xfafa3793bf8810aea4 2178 5, 29593, 124004, 58298, 244287⟩)]
private theorem check568 : (certs568.all fun (r,w) => w.check (F568*r) S568) = true := by decide +kernel
private theorem sBound568 : T568 < (S568+1)^2 := by decide +kernel
private theorem matches568 : (certs568.map Prod.fst) = cores (exps568.map Prod.fst) := by decide +kernel
private theorem T_eq_568 : divProd 568 = T568 := by decide +kernel
private theorem fact_568_checked : F568*T568 = factorial 568 := by
  change F568*T568 = factFrom 1 0 (500+68)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_568 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 568) : factorial 568/Q+1 ≠ y^2 := by
  rw [T_eq_568] at hd
  exact exclude exps568 certs568 fact_568_checked (by decide +kernel) (by decide +kernel)
    sBound568 matches568 check568 hQ hd
theorem band_559_569 {n Q y : Nat} (lo : 559 ≤ n) (hi : n < 569) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn559 : n=559
  · subst n; exact exclude_559 hQ hd
  by_cases hn560 : n=560
  · subst n; exact exclude_560 hQ hd
  by_cases hn561 : n=561
  · subst n; exact exclude_561 hQ hd
  by_cases hn562 : n=562
  · subst n; exact exclude_562 hQ hd
  by_cases hn563 : n=563
  · subst n; exact exclude_563 hQ hd
  by_cases hn564 : n=564
  · subst n; exact exclude_564 hQ hd
  by_cases hn565 : n=565
  · subst n; exact exclude_565 hQ hd
  by_cases hn566 : n=566
  · subst n; exact exclude_566 hQ hd
  by_cases hn567 : n=567
  · subst n; exact exclude_567 hQ hd
  by_cases hn568 : n=568
  · subst n; exact exclude_568 hQ hd
  omega

private noncomputable def F569 : Nat := 0xb5d36e76bc19b6ddbede324594a343f2486bf78a79b808358c21dd22256d5c5c060be88c3f4317099f865497cb233048b8778461ba103df9039d28266a0da27b20e6ea263556a1e9b020ff0346db7c4b899789150bb1b3361e423380174299526376ee097715d3b23ac0d2488c2b5c9da3effb30e87bf18c656db6341a7c68681c723444f1f5120b9299a8880bfb44a179cefe37093a58915712d82bfc72cf14c5afdb29569b1db80cbbb00ca2531ead5ed0088e0c7edb5a49a853e9ad2efd5408606d8cc1ed7d04982dbaaec2fa3eafa52e23089c533a435126a21d835d42299321a8fe65e39819900d49728f6fbadda340359ca7bb9df5de85a8da86c6e4b2f6f6e5b68b6a752bf853309372cced834f62a61e2709c56bfde8d8f9f367a06ef3bfffd9ecc0089184e23459036776c07670491ae0aaac53f0c87dff14b8f3e97da692d0f9d7c3e540402f0b7eb4031a8ee8b504a1e6fb22560f8212ccfd9b7b8b78293734f0d767e8200440093b13646aab52042b7e8f1e35f74a7dbf89a7a40ed2b0f7ffc2ff37febd2415f43d98ab5499049158bc2122e5e3bd101e2e909cb367f6db7435c68636b05a4b897b30624352e99d7084d20eb45db33d80f1008c7da23aa6de35fa00fa2ca3a176c23234943869d211fcb8e37f66f99afc5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T569 : Nat := 569
private noncomputable def S569 : Nat := 23
private noncomputable def exps569 : List (Nat × Nat) := [(569, 1)]
private noncomputable def certs569 : List (Nat × Gap) := [(1,⟨rootShift (F569*1) 0x12fc2d376ca67621633 2192 5, 1, 13, 1, 12⟩), (569,⟨rootShift (F569*569) 0x1977f9794cebe3d5a54 2197 5, 8, 11, 11, 15⟩)]
private theorem check569 : (certs569.all fun (r,w) => w.check (F569*r) S569) = true := by decide +kernel
private theorem sBound569 : T569 < (S569+1)^2 := by decide +kernel
private theorem matches569 : (certs569.map Prod.fst) = cores (exps569.map Prod.fst) := by decide +kernel
private theorem T_eq_569 : divProd 569 = T569 := by decide +kernel
private theorem fact_569_checked : F569*T569 = factorial 569 := by
  change F569*T569 = factFrom 1 0 (500+69)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_569 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 569) : factorial 569/Q+1 ≠ y^2 := by
  rw [T_eq_569] at hd
  exact exclude exps569 certs569 fact_569_checked (by decide +kernel) (by decide +kernel)
    sBound569 matches569 check569 hQ hd
private noncomputable def F570 : Nat := 0x17d599bdcd176977a47ddc45f0459de3902006b3d2e6b21723aea6a68eb07c9490d411be18b4bf462c84fcfc467d86a867f34449a29d97526d0a614a2e7c4d3cb80ca23382ae0b82475827840c5c4500d69cb2655b7ea08a7ff348a9a08e8e33db3aff5978c89552f67ed59150eeba8c300802bb08b589241058b93b4fc3b466d41418d00ebefc897a6fa18b1d165ae6884c572d12700d99b183141cf3031a111b0aa9189565fb20849f7b417be37ad3a6365476532267e92c8ce9a2fa928c584f62fd51a8e61b682fda6b58221ba85617771a27cdca6708d3b180e03efdc9dbe3e2ce06567396722c245b916cd7675ca22fdc84fbf7e9643a981ce5340b6260c9697e7fbc7412f120abeac76d53469f2e32a4718709ab784e08e37581bea6893cdfb0cfb40ea429379aaf2751afa1a5e0d6b12b08ffbeaa1555ff91a62498604247676e5aa1c7c7364cdd932e97b8f23b73a5f30b9e22436eef2920ca9ff506fb8eea8f11aae2156729fa98321db1e7d091ef397e33cf83de0cb89c56983269a279f39257f04d3cab3baf4c9964245853bbc1f327cbada3c1ba2dc55c4504669ab086e3cdbd07d61beb191b7e704ea13c5e279a661cf6b7f7a995a1b5ec9ae1335d17108bb28a76497af7bf6382ed1cac5cad95d48cb4d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T570 : Nat := 11142915711200100000000
private noncomputable def S570 : Nat := 105560010000
private noncomputable def exps570 : List (Nat × Nat) := [(2, 8), (3, 8), (5, 8), (19, 8)]
private noncomputable def certs570 : List (Nat × Gap) := [(1,⟨rootShift (F570*1) 0xd1bf8408e9725e663c 2165 5, 53109491903, 87582685793, 35730436555, 58922943638⟩), (19,⟨rootShift (F570*19) 0xc07a627628a034f3d2 2167 5, 46853415488, 95347997429, 6373455389, 12970158135⟩), (5,⟨rootShift (F570*5) 0xbb9abab5764145dfac 2166 5, 11919217646, 88962765593, 4477978747, 33422778695⟩), (95,⟨rootShift (F570*95) 0xac285973945df15960 2168 5, 5385465500, 38163675429, 11661228169, 82636371349⟩), (3,⟨rootShift (F570*3) 0xf2323daf68662fecb9 2166 5, 53899696072, 93679738361, 39403458257, 68484721233⟩), (57,⟨rootShift (F570*57) 0xde41288fc575ad7170 2168 5, 30399691807, 80801514375, 14253871734, 37886384807⟩), (15,⟨rootShift (F570*15) 0xd8a07d7ec42ac67ec4 2167 5, 22199901943, 61418139788, 28001143615, 77467826533⟩), (285,⟨rootShift (F570*285) 0xc6ca5d982434eb2bfb 2169 5, 21842640099, 63000850295, 26069764829, 75193170046⟩), (2,⟨rootShift (F570*2) 0x9450769bbd66c3c23d 2165 5, 35581735207, 63815993913, 55828255998, 100128215339⟩), (38,⟨rootShift (F570*38) 0x881a40625447ed8502 2167 5, 14251759819, 45179975298, 22387250300, 70970562821⟩), (10,⟨rootShift (F570*10) 0x84a806a72d9bea4498 2166 5, 14753955681, 17524336658, 80277910751, 95351861197⟩), (190,⟨rootShift (F570*190) 0xf377b6dabd60251ee5 2169 5, 77799280882, 99830126227, 4769352075, 6119915432⟩), (6,⟨rootShift (F570*6) 0xab42347cd882f02fdb 2166 5, 17098985186, 23857401791, 62497253781, 87199449445⟩), (114,⟨rootShift (F570*114) 0x9d285dd742454ac452 2168 5, 15721688459, 32422199884, 49057872823, 101170059609⟩), (30,⟨rootShift (F570*30) 0x992da908e935edc439 2167 5, 2715738221, 70038789715, 3219061054, 83019467229⟩), (570,⟨rootShift (F570*570) 0x8c90ec307b29915b2e 2169 5, 15085980334, 41367339271, 29526456103, 80964637368⟩)]
private theorem check570 : (certs570.all fun (r,w) => w.check (F570*r) S570) = true := by decide +kernel
private theorem sBound570 : T570 < (S570+1)^2 := by decide +kernel
private theorem matches570 : (certs570.map Prod.fst) = cores (exps570.map Prod.fst) := by decide +kernel
private theorem T_eq_570 : divProd 570 = T570 := by decide +kernel
private theorem fact_570_checked : F570*T570 = factorial 570 := by
  change F570*T570 = factFrom 1 0 (500+70)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_570 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 570) : factorial 570/Q+1 ≠ y^2 := by
  rw [T_eq_570] at hd
  exact exclude exps570 certs570 fact_570_checked (by decide +kernel) (by decide +kernel)
    sBound570 matches570 check570 hQ hd
private noncomputable def F571 : Nat := 0x383d5cb8a26bf19d5c0974bb60ca94340459c20db12835ad04ff18e86fe4d08b582046ae8210b9b40a5b21f1ffd53b2f1c2b7a9ea4b786552197c7e34ab945dfb6d420502fab32de5a89e2b474d68314d2b7b286d611178af711b0b32861c9d1995310fe06390cadae777442afb7e8fa63cd0a193786971d317ed4556369b720a4bd6c6e0bb931d3fb98fe3e4d79b8d1347fafc6089f0f953b574c8431ea48506029c5c90c21442c15933d02d664b6daf695974764ba2c4b900c9c2d64e0aadbd203c85e639b1b754fec53f00e3f7c2bdeb6b256c9af27a3428d93b06229d4470139cf27e8c68a83771bf615dac0da63cdfeac1d1b6af24a8492e63350642c8ca14e6b9aeb64fe6c28c3c624394805de4789c69acf49e013e825f97da6a2ef41d56d64cc3920011e7782a1da40c32c5d655a38c29bd9d6438a179965a9fa39747a2ce9c4fa69165fcc74a2351d91807e42d016fe65ee443115afb5b6ddeed8ab916a5b7a8b0456d64bee88248902e95e6514cbc3196e7a172387e426bf427d2dc8d437bc031821a6032f235578de9dd4cd4f80c74f5ad77d4dec65f2485fdddb71e741fd0e94a28eb31221bbc16eedfe02ac191162059b034b9683e0bfddfb10145b71c56d36e0baf5a156e020ee2e9c9e90e76e196f83b560bfdb2809b6e412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T571 : Nat := 571
private noncomputable def S571 : Nat := 23
private noncomputable def exps571 : List (Nat × Nat) := [(571, 1)]
private noncomputable def certs571 : List (Nat × Gap) := [(1,⟨rootShift (F571*1) 0x11117785e5881581247 2201 5, 1, 2, 12, 23⟩), (571,⟨rootShift (F571*571) 0x16db686ec095db4e726 2206 5, 7, 8, 15, 17⟩)]
private theorem check571 : (certs571.all fun (r,w) => w.check (F571*r) S571) = true := by decide +kernel
private theorem sBound571 : T571 < (S571+1)^2 := by decide +kernel
private theorem matches571 : (certs571.map Prod.fst) = cores (exps571.map Prod.fst) := by decide +kernel
private theorem T_eq_571 : divProd 571 = T571 := by decide +kernel
private theorem fact_571_checked : F571*T571 = factorial 571 := by
  change F571*T571 = factFrom 1 0 (500+71)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_571 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 571) : factorial 571/Q+1 ≠ y^2 := by
  rw [T_eq_571] at hd
  exact exclude exps571 certs571 fact_571_checked (by decide +kernel) (by decide +kernel)
    sBound571 matches571 check571 hQ hd
private noncomputable def F572 : Nat := 0x240a1cc26118a0b6e7ac1d0bcf7ca4ac4b4ac78a752a29ae38f53bf3699ad3e2ef0dac92dbd5ba183860f64e5a862bc9b5bf9c7b651c307ee5d895dadce24f77dc1473767eb2cd0f388cc6bffc6bbae93858ca3c5052068161c60818236828d3414742cf01b18900d966d5e48a39d94fe2d83e8671ac6a6b9d2120f201d101b80fd0e95bf5c1d26b1a7bd15a371f692f2f31845f2f6ed0c55f7121f1b48c6123163aa83a7ecafeb91859073f89ada857321cc367df159327b23e37b0e0faa0ac8e83ca7f349127b5a48ab4524937c81929b27a5bc28170aa3b6808564aa0338e1f0a5386f3d373786afcc4b694ccc29ea1098b23843fd636c7e18be1d1030bcdde7b506c70f9ed47f7894f9ce0f68b7a423b6694af1e8cce23755b15cf613ce7ee49b7a269f5b0b1191631d9622917aaaff3f7e45aded6f2b9807f0ce452e0081672c20ca17a0ba89174e5f194c4dc3df3860365bc648b3b52f7062dcaa1b58ac14be4ce9cc8e96549d7284519b47515922d9b0d1de04c63b530f6164569ceb701eb51e5e45390e04e21d38a526c2f525b13f2ed4c190eaef98837d16fb105f97f5107ca156448de7d2aa2e0af50a0bb2109acaefc746f9bbd826e2da750533d80be91bda55d0e4c9348d4e2a53e83a3a53ca5c6054da73c2e78709be8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T572 : Nat := 35024841026965504
private noncomputable def S572 : Nat := 187149248
private noncomputable def exps572 : List (Nat × Nat) := [(2, 12), (11, 6), (13, 6)]
private noncomputable def certs572 : List (Nat × Gap) := [(1,⟨rootShift (F572*1) 0x155256ec982c52514da 2183 5, 22043488, 61515843, 59541227, 166159220⟩), (13,⟨rootShift (F572*13) 0x17a77be9cd4c7296d0f 2185 5, 125682332, 145432855, 75483287, 87345212⟩), (11,⟨rootShift (F572*11) 0x19b70153c8a5d6f6f20 2185 5, 153678901, 174739923, 16116756, 18325487⟩), (143,⟨rootShift (F572*143) 0x1c873043db16098bd50 2187 5, 128817107, 159037727, 34588248, 42702685⟩), (2,⟨rootShift (F572*2) 0x1e27420040067197b26 2184 5, 129333983, 165170635, 120304101, 153638698⟩), (26,⟨rootShift (F572*26) 0x10b9dfb305e153b7678 2185 5, 107148319, 113368617, 134286775, 142082546⟩), (22,⟨rootShift (F572*22) 0x122ee33a30fd85d0c5c 2185 5, 87247228, 96650401, 103445733, 114594719⟩), (286,⟨rootShift (F572*286) 0x142c2256d88d4df3fdb 2187 5, 91363323, 165228560, 91480025, 165439613⟩)]
private theorem check572 : (certs572.all fun (r,w) => w.check (F572*r) S572) = true := by decide +kernel
private theorem sBound572 : T572 < (S572+1)^2 := by decide +kernel
private theorem matches572 : (certs572.map Prod.fst) = cores (exps572.map Prod.fst) := by decide +kernel
private theorem T_eq_572 : divProd 572 = T572 := by decide +kernel
private theorem fact_572_checked : F572*T572 = factorial 572 := by
  change F572*T572 = factFrom 1 0 (500+72)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_572 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 572) : factorial 572/Q+1 ≠ y^2 := by
  rw [T_eq_572] at hd
  exact exclude exps572 certs572 fact_572_checked (by decide +kernel) (by decide +kernel)
    sBound572 matches572 check572 hQ hd
private noncomputable def F573 : Nat := 0x7d38d2b3c245bf8d18704793d61c3032d7ad2fb805a86b81a397be03b228c66d533c317b9b2a0054a67ffb52d2af83f3c6f3e17d6468be5570801d96cf06fb478346fd243e775811ab966eed02d60f68a9331c4487bc44fc4028146a9bb1946332934acc47322a9df0b3578c05887a4139d104826fe233dc0d434f53265948337b89fb7c97b00e88ba94ec51b03b98791230e22505550987e29210411edc55db737d669aa0cb9b108996a4c46d11eff70cb427756f27281d0c8364a5f05e0a479e29710fa6c1e548d3dc5a23c962bac0b3d8d71fb0a1e5d91a35b7890f2cf454a1b071c040f3c193a473ab036941854ff0a1b89087aa602f42907e0f47e07f415c690f215dac6c7774dfbec13a353aea8468bca5145efb2ba766ed3f9fefafd2e248a27388fe86f593301035a0f75efa25236b683554e24da7d9879c163af904546ab7d5d70625498fb090f537f558a96fd5e035a41d86e60f096a91c1cb708c4007a765e6053e23637820e0982fc9ce22abaf9ac6057d582b642d7f4ae6c5b376e718457e09b76e3635cb49b2289484f0b4ef90e387e2b8c07f497f608c042c86ef110cf3923fc126e1e2f86cf4aec4365ad8d947bf426cea31b2052b34ec72d16755f107c9d56d1fcd0ca39ca5184d21413acedadaad0ae8cb92b63c8e0a6f08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T573 : Nat := 328329
private noncomputable def S573 : Nat := 573
private noncomputable def exps573 : List (Nat × Nat) := [(3, 2), (191, 2)]
private noncomputable def certs573 : List (Nat × Gap) := [(1,⟨rootShift (F573*1) 0x16e085444d5eecfd182 2206 5, 109, 275, 153, 386⟩), (191,⟨rootShift (F573*191) 0x1a7c35119840e99ac49 2210 5, 95, 176, 251, 465⟩), (3,⟨rootShift (F573*3) 0x1a6a870790f94a201be 2207 5, 113, 274, 186, 451⟩), (573,⟨rootShift (F573*573) 0x3d2a37d1612ed636d4a 2211 5, 346, 437, 327, 413⟩)]
private theorem check573 : (certs573.all fun (r,w) => w.check (F573*r) S573) = true := by decide +kernel
private theorem sBound573 : T573 < (S573+1)^2 := by decide +kernel
private theorem matches573 : (certs573.map Prod.fst) = cores (exps573.map Prod.fst) := by decide +kernel
private theorem T_eq_573 : divProd 573 = T573 := by decide +kernel
private theorem fact_573_checked : F573*T573 = factorial 573 := by
  change F573*T573 = factFrom 1 0 (500+73)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_573 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 573) : factorial 573/Q+1 ≠ y^2 := by
  rw [T_eq_573] at hd
  exact exclude exps573 certs573 fact_573_checked (by decide +kernel) (by decide +kernel)
    sBound573 matches573 check573 hQ hd
private noncomputable def F574 : Nat := 0x37a758eafd9f4efc65118478ce3d91f64d47f5a98fe52b5b10033f421d89025689bbc5015eb5bfdfc13bcb5470b3116e523bd2440cc2837670d7fc5125cea26a29e6c06a458859d77883d92cb3428bd2102c1f9b298878aa0a19ff61590e12b0c19aa52db71d8c53561c188a6d4230a7f051c1d13368520156c3065895b2ce1446cbd36a9c71374c74fd4c8ebbcc17e3f1b9a408ff4bd2e84c6c2e3989b313ff5ed8bbd06c7cd8217000334c14433da7805899183cbe829468dfc3acd8fd611ecd52fb0bb8b93fa9477497f2e05212a509d4cbee630147540b8f535e570d5d22563c2e4d59b83e0805a58620fdc88c90a91681f73e4f1098ef007adfa22c1f2b09f6bd470b5b169012844da332696a944f780db678e69dc4753a5893b7aad87c9da9889b1c616f85111b84c6c690bc295043dfc48c3970f8a898df17132a0e26810dcd20491f8a45af5f23cb981438487323967b52e5062e0bfa2249012ca06d1ff1f35e78f2af8f8e7aead863e0fe21c795373d14fe67f3031ff66f41470933a5512bee8ee7ca7cb59cc3205177f98e6408e61a70db68d3cb3da2b234ab84da55bcb43c17e852384f5ffdf29a9a3f07447dc1f5a7319446d4408aebbdbd5a6c4a85805aa32a4990213f026640309e2c6369868f6d9908fb83e075e95f7a3637000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T574 : Nat := 108554434576
private noncomputable def S574 : Nat := 329476
private noncomputable def exps574 : List (Nat × Nat) := [(2, 4), (7, 4), (41, 4)]
private noncomputable def certs574 : List (Nat × Gap) := [(1,⟨rootShift (F574*1) 0x112869103f65757f5fe 2201 5, 80719, 147885, 129366, 237011⟩), (41,⟨rootShift (F574*41) 0x156fd58478ff9cb55cb 2204 5, 37489, 222515, 30670, 182041⟩), (7,⟨rootShift (F574*7) 0x19f0b34920ff885d462 2203 5, 33791, 56220, 172735, 287389⟩), (287,⟨rootShift (F574*287) 0x103469a0e549d551c5d 2205 5, 11798, 46243, 80025, 313663⟩), (2,⟨rootShift (F574*2) 0x1843ce6df1349416cc5 2202 5, 80986, 326035, 1007, 4054⟩), (82,⟨rootShift (F574*82) 0x1e50f82702fe983a625 2205 5, 188663, 259759, 191107, 263124⟩), (14,⟨rootShift (F574*14) 0x1257af2a3fecf8993f2 2203 5, 35583, 140219, 53585, 211158⟩), (574,⟨rootShift (F574*574) 0x16eabdcae64d3875b7b 2206 5, 129550, 225259, 80239, 139518⟩)]
private theorem check574 : (certs574.all fun (r,w) => w.check (F574*r) S574) = true := by decide +kernel
private theorem sBound574 : T574 < (S574+1)^2 := by decide +kernel
private theorem matches574 : (certs574.map Prod.fst) = cores (exps574.map Prod.fst) := by decide +kernel
private theorem T_eq_574 : divProd 574 = T574 := by decide +kernel
private theorem fact_574_checked : F574*T574 = factorial 574 := by
  change F574*T574 = factFrom 1 0 (500+74)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_574 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 574) : factorial 574/Q+1 ≠ y^2 := by
  rw [T_eq_574] at hd
  exact exclude exps574 certs574 fact_574_checked (by decide +kernel) (by decide +kernel)
    sBound574 matches574 check574 hQ hd
private noncomputable def F575 : Nat := 0x116d242c3000cc46291e0c4dac195e6b791f54a0d7fec26f6e234ffe00546241586e720646e84ea0dfa98e532da2cd4ff095a9e783b5926854398afb87c39648b1a06af6bf5f697d0ec4bea383b94d22c50bdb9a4e675da36840a10e20a24d6cea6d4de64de0e408c446fbee7e234488f936f813c29148a2bc66bfb02b4ba5a003df4e9ad2665839ad3798f93678d0a0c9a7e2e2a68fd1ae2b6348496ae51c850169faf8d2375df1bbd0ccd5e399135dbd4f2e8d556b01dd747ce444dd816dff45ff44f317eadcf003aba64c06a5b7858d11026246cfd2a769397dbeddcc045b45601c6588fe63531a8114dd2bebf9bb93f632bef6354aef874635be2bd94d512a396607bff69d5dcafc9c63480387469149dbf0d5ebe128e1cd3515fd16686f10bcf7c8feec7328b17ff7d3e70997c651e60882006698a64ff2f352674dd6d1f9ecc3ca1930f22b1eb2f8fdcf343d5a0016820ae3b57280099e466b1058ce85fac1d95de9e331a5fe345968984e96a0a87ae65e42f3e44ef2b253dc33ab1b56dc9e86ba2aa02fe5f5183a700d11024fe71f0bbcccd77ca2edf21e0a86f609cb445be8c38fdbe3f6dacb1e2ffa96c98a760193b621db4db36d2f62d42ff3497ab8f9c708d7b37c457987a9bde90315bd209a933e72ea95d29ac4f37aa38c1ae36e370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T575 : Nat := 190109375
private noncomputable def S575 : Nat := 13788
private noncomputable def exps575 : List (Nat × Nat) := [(5, 6), (23, 3)]
private noncomputable def certs575 : List (Nat × Gap) := [(1,⟨rootShift (F575*1) 0x3d532da9852c291817a 2211 5, 1904, 2491, 9267, 12124⟩), (23,⟨rootShift (F575*23) 0x3326051919d70d24dc2 2213 5, 10759, 12715, 5374, 6351⟩), (5,⟨rootShift (F575*5) 0x36d9c5a25b81bdd08f7 2212 5, 850, 11287, 373, 4953⟩), (115,⟨rootShift (F575*115) 0x2dbfa5bf561013a40a4 2214 5, 3596, 9843, 1583, 4333⟩)]
private theorem check575 : (certs575.all fun (r,w) => w.check (F575*r) S575) = true := by decide +kernel
private theorem sBound575 : T575 < (S575+1)^2 := by decide +kernel
private theorem matches575 : (certs575.map Prod.fst) = cores (exps575.map Prod.fst) := by decide +kernel
private theorem T_eq_575 : divProd 575 = T575 := by decide +kernel
private theorem fact_575_checked : F575*T575 = factorial 575 := by
  change F575*T575 = factFrom 1 0 (500+75)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_575 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 575) : factorial 575/Q+1 ≠ y^2 := by
  rw [T_eq_575] at hd
  exact exclude exps575 certs575 fact_575_checked (by decide +kernel) (by decide +kernel)
    sBound575 matches575 check575 hQ hd
private noncomputable def F576 : Nat := 0x16cd9e2ab48d8f2ec17cc9f9e762897799ec5295ef56cec6fff4b1102ca324badc2626446264847d66a8a9e1debace1a1e8d604e5fd3f71957b366e6dbfb13e0f54ae6c20319400539865477c49fd7cba19c164f8008aa8584cfd5caeb046bf1ebfa296aa9025d2045cfd20f169d748ad323d942cc21f5f0c4a7b066ad15e13f8546af9a45da4517c20149a2f3759021d027bf8b927ad31b2b3eaccf2debc2b75c54a4231fd7be53b33a7c26afd27548afdc553cfe4291669b5273c55e735ae1c98ea14393c522a3c8625bdb823e1f7e7d2903e2346b69f16afcfe564848dbe2c1b920564c756e2e8f5b04ebf7f14282ea360fdab8205a0fb41a41295a941e14707e5ffe3d3e90dd1a4497b82c001fdc2dac3b0d64b0802bbd501ebbc556e2be0601dde278bafe0d6b9574b2c2bd47d7c0568398cde1770f078a63415e8c784b10b92132cce2e8a5abcc5699bee48e3094f3c1abe5b76a38e3d134292750197e4742a00616701fc66ae45cb7d699a9250f85f97fce3a8b3a24a449dd0517fd19d154e0f0000e429541e2acd280d748b479c7b5834712529e65bd94f6e6d12463b0370087928d15c2aad7f8ff1c962168839a3b11554a0470bcbad728ec8d167ac94c5c85d22fa5becaeaf31e2d7f8160a16010b05073da0ad9820e350108dbd60f580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T576 : Nat := 96479729228174488169059713024
private noncomputable def S576 : Nat := 310611862664925
private noncomputable def exps576 : List (Nat × Nat) := [(2, 63), (3, 21)]
private noncomputable def certs576 : List (Nat × Gap) := [(1,⟨rootShift (F576*1) 0x1ace058e731adc1ad86 2181 5, 9602242872213, 180335377063636, 13402673423425, 251709543034823⟩), (3,⟨rootShift (F576*3) 0x1ef394852acf4c94ff0 2182 5, 21840332327909, 81337936354825, 71995408540306, 268125863186061⟩), (2,⟨rootShift (F576*2) 0x12f42e9cce16c9448df 2181 5, 24254674951669, 69273815687234, 108720322496518, 310516285915519⟩), (6,⟨rootShift (F576*6) 0x15e2d137f8100964503 2182 5, 72857911019540, 85787377077231, 254158501545791, 299261822146468⟩)]
private theorem check576 : (certs576.all fun (r,w) => w.check (F576*r) S576) = true := by decide +kernel
private theorem sBound576 : T576 < (S576+1)^2 := by decide +kernel
private theorem matches576 : (certs576.map Prod.fst) = cores (exps576.map Prod.fst) := by decide +kernel
private theorem T_eq_576 : divProd 576 = T576 := by decide +kernel
private theorem fact_576_checked : F576*T576 = factorial 576 := by
  change F576*T576 = factFrom 1 0 (500+76)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_576 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 576) : factorial 576/Q+1 ≠ y^2 := by
  rw [T_eq_576] at hd
  exact exclude exps576 certs576 fact_576_checked (by decide +kernel) (by decide +kernel)
    sBound576 matches576 check576 hQ hd
private noncomputable def F577 : Nat := 0x1bc4bb702c419cdadd2e3fd2210c130f7fb98cb09a62fa614c9b6446bca2d102000d01638dc078392c257ed7e264d029fbd1a9f3036f5940a187fb90b948bc70296a865bb666b8d6fd579a5a50bfd42761e81f86233015e369c80eed68038a7fe28f87da6112debeca010264ec786c56c53fbbe4f464ea87d5dcb6ed445aa87f5c4735d829b21b8e8531834a24f2dacffea8155b5c1cbf60117364609aa41750955d4b1cd3a1bcb820438432ab23c45d8673d628215625971e67b616341852a6be524cfc97dd5d2f69f60df2273d677805b0fced03077b6771abf4c90208e5f19c53de7c3756086ce06972c5037420113a3139aa047487e0792f90fb455891f00b6ece92aca6bd9d8d95e1bb036c58bb880b885ba66ef1033baea7697087d5318a856e5634f11d6e03b8619dd3b16871d27805cfe6d82fdeb5b53f406127fde3866764a759a5f71ce7419d4c56d23cb164b02b08aee30d8f229efb02dc4bd01a66e0f6e9bf32c98a6e68a51d17d5ce2bb22cd97ad2b060ccf16ec45c727e24de55e3994fc96471630b7774ebd52e4b55bbccd254c229fdbf074c1358704a81b74e01ca8a01f89003f8d674b40a7402c74d4875579b5ba58c6d09a9b24f86bdb7259a313dd8ada92a6952086dabbf7f24bd8faeb3625a8665b0b6e569ced6fc567d516f1b754400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T577 : Nat := 577
private noncomputable def S577 : Nat := 24
private noncomputable def exps577 : List (Nat × Nat) := [(577, 1)]
private noncomputable def certs577 : List (Nat × Gap) := [(1,⟨rootShift (F577*1) 0x3094a9836029d6ffa8c 2229 5, 9, 20, 5, 11⟩), (577,⟨rootShift (F577*577) 0x205beb9a42181e50194 2233 5, 5, 7, 13, 18⟩)]
private theorem check577 : (certs577.all fun (r,w) => w.check (F577*r) S577) = true := by decide +kernel
private theorem sBound577 : T577 < (S577+1)^2 := by decide +kernel
private theorem matches577 : (certs577.map Prod.fst) = cores (exps577.map Prod.fst) := by decide +kernel
private theorem T_eq_577 : divProd 577 = T577 := by decide +kernel
private theorem fact_577_checked : F577*T577 = factorial 577 := by
  change F577*T577 = factFrom 1 0 (500+77)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_577 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 577) : factorial 577/Q+1 ≠ y^2 := by
  rw [T_eq_577] at hd
  exact exclude exps577 certs577 fact_577_checked (by decide +kernel) (by decide +kernel)
    sBound577 matches577 check577 hQ hd
private noncomputable def F578 : Nat := 0xc470e962fbf7cdeb835d24b3247af8a23d81bff87f0e346603bc784de46ea38778320c6b19bf5e77b904c3d15d63166f5cafae02eee6421f55157d4ced1736f6c6775be422303bd66ff937ff3d6855c22f6b57ea055b37e4942426cb01bb46c2beee5ce1906b280892dbbabc0e46b9f1243294876d236cb7c896bb9fc7ffa76b5dfc2f7022e600088f6dea99d411c7a162e00473123e76f9a4dd0883c1c08a73b726f219756bdb1eeb9a9b29f14d1c1862ee1c8139e7a10cfcb86cfed336b34038faea4e5da671c1a2a9a56c7e9b0db76f4d44d76cd960e162a064a56ca30de3878de9142fb761afbc259f8ac051c17397005bb5d019b9b44fed9506b1dcf0c8422447987cbc270cf9dd5198993877ddaa99a52d07e7d01d4be26e972f3b62f0b46890a6db0b23bab8a4760a28ce97b2c6c403a2e5f71a922820e08377c9ec213cb2d733ed31842a6c7c14eabeef7617d0a9d7d5f93c437d1bc54e780ab3a87dd6d2f6fa3d6fba9e5c07e8e8905d6555c3fe1a11d4c85966dd17f2d63b8be53346ede3927d3d0f825daa8ec5d561869e70389e8a208a74a2426d27cf7c9de7f3feb047a9a4ab4c17287aa4222a10abd4f7e58c460ecfb2e0485242c661da406207f1f630bee95fb57302a6b9a77b3d3dcadaff8da4b737e04938ccdd604295436c225595100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T578 : Nat := 193100552
private noncomputable def S578 : Nat := 13896
private noncomputable def exps578 : List (Nat × Nat) := [(2, 3), (17, 6)]
private noncomputable def certs578 : List (Nat × Gap) := [(1,⟨rootShift (F578*1) 0x2487c4f9249d3a386c8 2224 5, 12451, 13874, 35, 39⟩), (17,⟨rootShift (F578*17) 0x23708c897344b1499da 2226 5, 380, 5763, 567, 8599⟩), (2,⟨rootShift (F578*2) 0x33a9662f0ae8855acf3 2225 5, 2055, 11087, 863, 4656⟩), (34,⟨rootShift (F578*34) 0x321e8594d01e30dbac7 2227 5, 3701, 5072, 8992, 12323⟩)]
private theorem check578 : (certs578.all fun (r,w) => w.check (F578*r) S578) = true := by decide +kernel
private theorem sBound578 : T578 < (S578+1)^2 := by decide +kernel
private theorem matches578 : (certs578.map Prod.fst) = cores (exps578.map Prod.fst) := by decide +kernel
private theorem T_eq_578 : divProd 578 = T578 := by decide +kernel
private theorem fact_578_checked : F578*T578 = factorial 578 := by
  change F578*T578 = factFrom 1 0 (500+78)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_578 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 578) : factorial 578/Q+1 ≠ y^2 := by
  rw [T_eq_578] at hd
  exact exclude exps578 certs578 fact_578_checked (by decide +kernel) (by decide +kernel)
    sBound578 matches578 check578 hQ hd
theorem band_569_579 {n Q y : Nat} (lo : 569 ≤ n) (hi : n < 579) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn569 : n=569
  · subst n; exact exclude_569 hQ hd
  by_cases hn570 : n=570
  · subst n; exact exclude_570 hQ hd
  by_cases hn571 : n=571
  · subst n; exact exclude_571 hQ hd
  by_cases hn572 : n=572
  · subst n; exact exclude_572 hQ hd
  by_cases hn573 : n=573
  · subst n; exact exclude_573 hQ hd
  by_cases hn574 : n=574
  · subst n; exact exclude_574 hQ hd
  by_cases hn575 : n=575
  · subst n; exact exclude_575 hQ hd
  by_cases hn576 : n=576
  · subst n; exact exclude_576 hQ hd
  by_cases hn577 : n=577
  · subst n; exact exclude_577 hQ hd
  by_cases hn578 : n=578
  · subst n; exact exclude_578 hQ hd
  omega

private noncomputable def F579 : Nat := 0x3e7abe4a859120eddebcb8a79a0115b4837808e8ec8f6d6583ea0e0a80a959eccb4908cea587dfdbb13bc1e4a1647ef116cb0486bd12885181c686a13f3bd71aa36e9ba974ce54dbf6e4d2336cd2d29fa4d3addd8f15529351f1b1f9416680b33b544e929ed15eb15c6404d67c4f6ffa6ef4c7cfbc1f2708a84a8c6e3f6cb6e68c875704f31f2531d7f311cc16276a126c3b2d89e009bb8408a567e28c78266f340d1ed323038540c260504162118258a3038c968033e8547a8b0ee3aa205b6e64f38895e47edceea69e294ac93583a7f0ec4eead206581de695c0e4f29790adcb046e23878bef3834fdf373d42afc8111b1800904a47f0ede27af4555d277173037cebd777ca060d400b358f5725ad0417349f27f4d8970578a2c2054fdd6faed02ea75a2869845c86b4032b39fed456f48091207c95fa1cee3ede44e390bbf42c269597e5952eedfbfdf29c39c89f2d3935bafdf4d11b24b6841ece2a20e1536eecf0a240f8f7ad1c4b3fa4ad7871dd53ed6ea1ace5a307efdedb46332fd64afab647598dcd576c9573522f1d358169acc480bb3d5ddabed6024460f169038d960eda1fe8012ee76c074c0d32add1751d608b6609f19d48430893c575d17def24f03aa29f35e29841bddf81d7370a420b109e78fc448925da79f5718631b19b0d04f0da3afd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T579 : Nat := 335241
private noncomputable def S579 : Nat := 579
private noncomputable def exps579 : List (Nat × Nat) := [(3, 2), (193, 2)]
private noncomputable def certs579 : List (Nat × Gap) := [(1,⟨rootShift (F579*1) 0x2063154fa911530c72b 2233 5, 57, 328, 61, 351⟩), (193,⟨rootShift (F579*193) 0x254ce23a16d94faea4f 2237 5, 446, 533, 405, 484⟩), (3,⟨rootShift (F579*3) 0x2565b7e1c640a18a625 2234 5, 16, 63, 143, 563⟩), (579,⟨rootShift (F579*579) 0x2b1219e4d5fa49240e2 2238 5, 139, 513, 42, 155⟩)]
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
private noncomputable def F580 : Nat := 0x55a9c82d923467a3202376d7e934bf31e072e305f169f50ef85ed94400b7b50ba71d8ccf0cfefea156757f3eb8a010cdbf67d765f95593cc1de1a69cd6c3de71d3e8b984ef3f225de262e0918a74110dbea562fbed18350197c3265cec4fcf13a45663e618b8c423164d6cb6e9f51820124fee0fbc496b79c5f051db545f5a89dd1c3ed858fa7a5878566e659fb37bd18f68de4543819310caef46bfe7468c7cb75ef16ca65a857b6aabbeb4936f44614df53e83b0c8ac6f45e211ba1fe526c0c9bfd9b4a508213159e0bd804d8ebb3d70a5d078600a7e3f0c2dfbf85c91e01442caa7656bc730d7d705f694e1637e0e9463ee5f31f5c1b3f609390bb6d0ce70989870a3c5f6d35ff02c90696d4a555291bf49809e71cfa292b118a64effed4853c28d5c3ca1a0f4bf5362ea2233e2749218d113a9f7ab9b00cf42c8802ebb5541f3b62315aa5ae0150bf0374a90f92b9ddd3de4a00e04e085d907f84ae7aed14286aaf780051a395670336396c1c3935c6e7eafe83515ce6d0a0ecece81bc9654f5746ebf459d1bdfbac92aa23dc32c7560791ba9d5b6cd281660b727f74a973d4792905d6fcc923a67012257f9d2017c065867b7dc12bb62c8d9a1645c367c5acb562368259c6f853ded8c75687af7d1cf36b37490cff77065233029212765ecfddcbc6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T580 : Nat := 38068692544000000
private noncomputable def S580 : Nat := 195112000
private noncomputable def exps580 : List (Nat × Nat) := [(2, 12), (5, 6), (29, 6)]
private noncomputable def certs580 : List (Nat × Gap) := [(1,⟨rootShift (F580*1) 0x37519d2e10abfd6413e 2220 5, 56120047, 144429284, 34750615, 89433397⟩), (29,⟨rootShift (F580*29) 0x2916fb983c3f3241e79 2222 5, 2219414, 69641585, 5628821, 176623206⟩), (5,⟨rootShift (F580*5) 0x317a885983708944eb1 2221 5, 144821884, 154268513, 180034561, 191778088⟩), (145,⟨rootShift (F580*145) 0x24c076d7cffa23abca6 2223 5, 12264515, 91498401, 20514666, 153047971⟩), (2,⟨rootShift (F580*2) 0x271dc5f5b9f55738e26 2220 5, 6919813, 8664838, 149724359, 187481557⟩), (58,⟨rootShift (F580*58) 0x3a1c168f72f499a1b05 2223 5, 64699105, 82085541, 96382976, 122283743⟩), (10,⟨rootShift (F580*10) 0x22fc9752c675eab7a13 2221 5, 41004932, 191732171, 41428487, 193712643⟩), (290,⟨rootShift (F580*290) 0x33f993e530e186ee14e 2224 5, 135585011, 178005185, 20615073, 27064864⟩)]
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
private noncomputable def F581 : Nat := 0x13f0e3b9dde7d6c1ac327aaeb6f4e58661571db1f243388941fab641601a6e82bfcd65adbc506b943df3ff66ecd98878dac4c4c30b1cb33a0e777a8beb409bbf5b34863c54f506a5db3a4a9a087aefcb077caea8715ac729a80ccc3296560d1e3e8dcc2206146245c3125b160b843c0ca324fddabde4aeb6171aaed735b69926228af9be492dcc127f10c5bf8d71963dae61b362fa7a87e7054a59c7f0d46799bbdc8ef756ee771927e946c4dc58ad030e019e2d0abc4ae2bccc737bb1a6ebd2ded9951bd4cf9efa9db5eb834ded079feadb798355727bf1f0ab46d3185308e8f3438bef887ae81bc61481bf54cba7a588e964b2797270b215585cbe35ecf13afaff7f183b61cb417682a2d8b2ec01d5462c2457be553e7bf7344a126bb7b8035423de1e5b8acafb0cde7ca4bc99a2bc785440c83e3e7e1a3cfa779c4c9c2247bcb83d25515f442080db2d2c3fe19e4936ffb62f8f4dd12600d05108cc9d1d843d72c3435c40cde5c9eeb9a31e301e1e708ade179bfe501549007801b8190ebccec4f27be751cbdcbd8a52736dba32ad7733e9e957958e9883236a60e47d4311d35aee2caa7399e1a82140a225932364a78a74d59b404cca3e4a1589130728f8c37bb46a58d00a4b3d5685b1e9701e75becf57e2ba6a4c9f94cc3201fd096eedbedc490402dbe05d4e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T581 : Nat := 337561
private noncomputable def S581 : Nat := 581
private noncomputable def exps581 : List (Nat × Nat) := [(7, 2), (83, 2)]
private noncomputable def certs581 : List (Nat × Gap) := [(1,⟨rootShift (F581*1) 0x72a7ef4d8777383cc38 2243 5, 411, 436, 148, 157⟩), (83,⟨rootShift (F581*83) 0x64ae58e21e31666c6bf 2246 5, 19, 402, 13, 275⟩), (7,⟨rootShift (F581*7) 0x56abfa247f188b301ff 2244 5, 284, 347, 275, 336⟩), (581,⟨rootShift (F581*581) 0x4c1b933aa22b9fe0f1c 2247 5, 12, 53, 125, 552⟩)]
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
private noncomputable def F582 : Nat := 0x8bdbd712e3d37a181391a007ca0e530313c1dde1fa77f956ae4715d22bf850a466f56427580685cb7750de52b972439530a67e5628f9ee64d3156af1c245fbf306bea9b59dec4b4f6809bc71c20c2339ee91c33380eb36cbf33dca94e6c87364b10af291d4246165d35a4892550de3004f99f6ed8a66752071b86fbef89b073078200d6e8c03f85627255ebb47c586a498bd65790e21ea0fbc9e8c939ca80cfbe4b9bcdd4654c2ac59f9560849635821402eed3d971711f67367e0298f098d98d8d79993137c30e72d108ab3685fdc8d9ace8f5ab1dd46be4e333a9285c9f5e19a25ebc3d864b329f81911c623e8c5da35b1701be3ee8b74e7fd8a4ea93b4e8bf32cba7a33a6b22936e26e2d2789881b4e36eceaada6e7dcb15984f89f8d783c217187851854073b63d9dd12f783a5b220e10b08eb81dffe7843e3df4bdf94b3c8eec875d28d95da7f4acfeaeeef81f30f50eeb649bee9fc6de55656e0d7bea5fc866a7ba24099f1016d67b06cad91c09d101aba4c5ea01b5b3ab5c313a17d484a37001ab6f41274902b612b3d2383e73dabe11d3e35df25989537fb09ff798e4fb8776b9b6e6794dc9aa216ac06a1c7001edab583b1fd3395d603d6afd511e6c60001aaac9467e4080d589223298b318bb9fcbb716ff38424acb3c3fe9ce40a880859ae34f556f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T582 : Nat := 114733948176
private noncomputable def S582 : Nat := 338724
private noncomputable def exps582 : List (Nat × Nat) := [(2, 4), (3, 4), (97, 4)]
private noncomputable def certs582 : List (Nat × Gap) := [(1,⟨rootShift (F582*1) 0x2b4b32c4d3b9e6c0887 2238 5, 36967, 304307, 10127, 83364⟩), (97,⟨rootShift (F582*97) 0x232aa056e553f439580 2241 5, 495, 1376, 121661, 338193⟩), (3,⟨rootShift (F582*3) 0x31fdc66a7b12b960a63 2239 5, 47459, 139812, 69366, 204349⟩), (291,⟨rootShift (F582*291) 0x289b566421732721f84 2242 5, 98517, 125812, 210865, 269287⟩), (2,⟨rootShift (F582*2) 0x3d3a02664066e3a933e 2239 5, 47305, 83174, 190614, 335147⟩), (194,⟨rootShift (F582*194) 0x31bba2e11706c16a440 2242 5, 50885, 60116, 247981, 292967⟩), (6,⟨rootShift (F582*6) 0x235964be6c5f0716219 2239 5, 64475, 78469, 244829, 297968⟩), (582,⟨rootShift (F582*582) 0x72da74575b323f62523 2243 5, 207498, 338567, 177767, 290056⟩)]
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
private noncomputable def F583 : Nat := 0x66890570f2c7d45e20e7ff0efb83fb0b0c29336121b51d37e0dce599a613aabab9069544b7345912ddab879c8749f422096399c49324269abbb803e78f8ff6ddef9fcc27ae3f6235c7453760e4956f20bbc1312f349246bc71b32ad899e0524f632c5753efd76e8ddc6472377f158ed5f8c862bce09a01a0d2f0ff28ef1d4567583418bab43b32aecc9a6636eb68b15691d449a92b1ad391f48a88fc6bdb4fc33c6c5a9756d66f09f7e831235496a7a82a8a4b6388c98de585111689f31750b9cefbf44087983982ea929f463ed8666c0406b84378b5b4db5e4016724e5dd68bbb200e0b0498c7d56f6496fb8ceaa8d35171abe34c750c662009c562bd256175ea871a7f6144410ae0e41e4a79645f55d42974d430c69cdabd95d4e3bbd062f563d36a05505ce24e63858b2de9a0bb411b60e6e84ba2a9081f1e25d213878b21c7259d394f4b9c2cc81ca2f1ed65dc574e84fd3243d15083bb5fc9e42a78ead7d2351900f8504557cb20b8101c3b5d6a4984ac02b6e24d94a62f500c519aa0c46bf39a5ee38cd87d02a99e796696416588b144685bc3f66a35ac1af8aa706002631c2772e0c82b92c1c713546e2b877b49cf48838f65f0f474f01f60ecb1aa551d962e793434ff8c42ab1120025b1a13b72a39ffa74c6ebb2b834423b13908df7b2dadc105ed60332a4b2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T583 : Nat := 339889
private noncomputable def S583 : Nat := 583
private noncomputable def exps583 : List (Nat × Nat) := [(11, 2), (53, 2)]
private noncomputable def certs583 : List (Nat × Gap) := [(1,⟨rootShift (F583*1) 0x652049f8c5ee92a2197 2252 5, 111, 571, 7, 36⟩), (53,⟨rootShift (F583*53) 0x6f203d60fcb615a9e6e 2255 5, 337, 425, 180, 227⟩), (11,⟨rootShift (F583*11) 0x79f67384ace2a67c089 2254 5, 268, 525, 73, 143⟩), (583,⟨rootShift (F583*583) 0x4302ef1d6901d3d5e8c 2256 5, 506, 531, 81, 85⟩)]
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
private noncomputable def F584 : Nat := 0x2ccb0c682ff3393d1f0f5a6e8cce5822818d93aefa29b87133a5fc2a07d35fcdfb47af3d97b9866ad31ec2e388b96c72d212423e0734343851a160322418219146049392938112569aadbaabaf3e9fe526d80acf71b0c38a5d38b42d5663ae0f89224100670a3a4b6d52873c14c15fbd77ffdb2300ed2a6c1e5e7174494adda99ab4eda0025d96e6de3fe2dcf5e5ebeda8c25c76ac1e17f44e3d91f8a45a5405f5fa79449b32a648308205f7fe2f9353cde9c415cc69d6d36db114fafe2f1d024cd20467926d71b87efb514823a73b356baaa1c6d935d27a7c9d30f074c74a4dee827b322f908a169f6d329d64e307eba9822f2feb49980908ec1fe8ec8f7c816a3855251017691c34a0de54e0165c82e28fe82c5680befd2300eb45e4e7c497cca78b54e1a55b50877c0c42deded309eb0642dc4259c1817d2583e15db6465da2712081d8dab7654763e4f41f4426db62190f601545ba1eedd4ab9c7f3aa7c2328948926b007ec40b91cc622009848aa06e89e1019826a81ba97753e47723f81b5f05fc7f8579ef4f4f514f9a819c399ebf56692921f715ca0954d3870add50938e804e10343718f14374e4f9a8d1482e7a59921e8e7f57024a38f5ce60bad492e2ca4b0c1c42063877f0624a4f7755d4fb3142b0a48c50a5a1548781ccaf2b541df2b96e9a11695366260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T584 : Nat := 116319195136
private noncomputable def S584 : Nat := 341056
private noncomputable def exps584 : List (Nat × Nat) := [(2, 12), (73, 4)]
private noncomputable def certs584 : List (Nat × Gap) := [(1,⟨rootShift (F584*1) 0x4c801efd5593f266ab9 2247 5, 31301, 208638, 26281, 175177⟩), (73,⟨rootShift (F584*73) 0x47a12f17f0834b227dd 2250 5, 191177, 197478, 195273, 201709⟩), (2,⟨rootShift (F584*2) 0x6c30212d7e25515d7aa 2248 5, 104521, 240282, 61023, 140285⟩), (146,⟨rootShift (F584*146) 0x654cb1ba684d63e6706 2251 5, 37819, 250487, 15246, 100979⟩)]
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
private noncomputable def F585 : Nat := 0x1377d5ce5d1134455005607e40206dddb3fa37b2e6be9c73ffcc054402cd1a570ce5955b177d1ed8f082430b4276fdfcd254fd2d595647fcfefdf2196346843e24eec4ae42160e504713e08fbd8e31b8ae3011eddee7a5e63d9fe90ff5e43c4872d64e85d8060abb96a9b1e3c24c26a8858eb133ec24bcbc75aebdef4876b592d3b3b825e321e2a70fa62780d29208925f049ce277899a1c77c22b553ca4e769ffbbb7b83bda0128a389e91e8b7ede4b6c142281218b0d2554426ce10c50ead5d260a51b2ee612477941550ce7caf020941cc2300bde2e44efa5828ce112e348a89c25ee89ed75903d0b65f8df128592c82c2d4cf9d11d8cdc5d31190329eaba9f7c12c140611210764c657a1bcda79e5e40961d8929976b863b14d69ac94a05b56bbc27f0d1d2990ccd554dbab19e684362360fa02fb75a198f8d775487414f37ae6d3f798fa79f45ea6dec3d84eff635754df66362f8a60e4631a49ab15b708f62880fcecd0f5abe632e277e47f3f0b2b50e4eff1f3fa04cf83201df1a0b2e0e8a9f7e52cecd6a77cf36849325f1ef5a1b0bea8c041169c629d350c42b9cd203c098f40f1c039b6008dd79ea9c6375bd20921556714e9eea55e3df54be652f8a39e53cbf2f2599ef4c4d98e2d03759df80d29fbac404ca337999d873089c0039dd092cb27ad64f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T585 : Nat := 40080690652640625
private noncomputable def S585 : Nat := 200201625
private noncomputable def exps585 : List (Nat × Nat) := [(3, 12), (5, 6), (13, 6)]
private noncomputable def certs585 : List (Nat × Gap) := [(1,⟨rootShift (F585*1) 0x740a443b17f54662aa4 2243 5, 27840035, 185962544, 19282774, 128802773⟩), (13,⟨rootShift (F585*13) 0x405e12662b4d8f518cd 2244 5, 45238355, 174832979, 41101199, 158844084⟩), (5,⟨rootShift (F585*5) 0x67ca17afb0a9cebc71c 2244 5, 92109641, 95736898, 133420694, 138674771⟩), (65,⟨rootShift (F585*65) 0x7324defeb804b28e4db 2246 5, 2329085, 136072649, 3094899, 180813970⟩), (3,⟨rootShift (F585*3) 0x42feebc5120b9d84ad2 2243 5, 53577502, 136626423, 34605933, 88247579⟩), (39,⟨rootShift (F585*39) 0x4a533d0bcf34bba8f4d 2245 5, 33198262, 123183363, 48358595, 179436332⟩), (15,⟨rootShift (F585*15) 0x77d880095d8d574460e 2245 5, 94459266, 105714331, 120629065, 135002329⟩), (195,⟨rootShift (F585*195) 0x427a7abd34ca6fdbf26 2246 5, 32408273, 140236506, 45483683, 196816189⟩)]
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
private noncomputable def F586 : Nat := 0x4bb0c5c966a274809fd5898f4f2a3cc757550ffdb4056ac4e53aec38e85e4db785acd2a1f1804905e56b209a01b9e3d1d3a40fb5998330f79adc62debd532049f60bf277a2b1a785d3adfc0d314381971c7b402298ee39d86615320bb1e124f05399c23614722f3310b9d98a94a14f07fe031b028c7edb342545a24b1c6fc9ff64b234e3d28b10628f939d5286220bb9dabcdde1225296e395e28961f681d4cd3a3a7e47fd1911c51c90aa1299232b2c06a7d299d7c02afda030c71d008ad8a342745cc173870b07b59ba82b7dc6c21f6088967bf85f19f507e6c5e7df6a09162b7c9aafb3677ee2746cf90cd87075302011f99540254cd6c7dac090b70c42faa03e63cbd96b4cf9453c27a409a63bab0a1b4b0716611dcd7576148901235512e9daef4a54f06697755ea21389e3dd8528a4b760643f91b6620d0756a8927c471bed0a790b5bdffda041d4fdd0827f2a9c313b2788f69a381ae3bee854c9e2d1dfaa32b5e03e521b99e4c37928f6a3627f1f3bf42eb5b246ac7afb40f1d2a02bbe0aac8d9fcd65d51278cbc31bc43dd962e16f52ae1a5f2b81130acf8b4258a229e3191cdeeaf057ea0482ec0eba7afafc26f5ac0991908d1a0110e86e8bef49a1e7fda9ea2146eee1fb0ef13a9937f2f52616efd893bddc3199a8972661da0854902ddb762ebfe9717b403dabaf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T586 : Nat := 343396
private noncomputable def S586 : Nat := 586
private noncomputable def exps586 : List (Nat × Nat) := [(2, 2), (293, 2)]
private noncomputable def certs586 : List (Nat × Gap) := [(1,⟨rootShift (F586*1) 0x75b3642273a3d7d8024 2266 5, 424, 535, 191, 241⟩), (293,⟨rootShift (F586*293) 0x6e04b6f436b04537365 2270 5, 229, 498, 63, 137⟩), (2,⟨rootShift (F586*2) 0x533a1c6b19f808f9eda 2266 5, 1, 286, 2, 571⟩), (586,⟨rootShift (F586*586) 0x4dcb75f25677e77e3e6 2270 5, 350, 411, 241, 283⟩)]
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
private noncomputable def F587 : Nat := 0x18c9a8d1d414d13bb478000fd6dab2cdff256b1fe371ab26719af326a5f70c1f0b2ea82dc954f54a0690fc79f77336aff1f99126068142ec026ecefff64be649c0ac0b1c765f827ed761d11479035dc332f38bf1a489ba2112744e76ecf59da7153cd1665263a1dd8ee901123e6b309ffbcb57db2e6f363cdc79c5256d94cb0c9ba3cd4aa0ee0b326b09854c2bcdcbcb92368c80afcbc08a9190a3623d28a626e2a2f26586ceb2fe077a0f365db710ae27c0fb3be2341e8435b321610b32b870bd2e17f5595bb8587b15350b982d7488230ed31a22c77301eae1af0d4ebe1b704ae74b2f6cb673815cc544f2992c9a1cadecaaf684f50721318caf4294762bba5034d6921cd88001fd10b2725c29f8b7e42c0eaad6eff770ce48d6bb1b07a86714e6330fdd7f8774f74fa8ff7a8f07c650deab4eb8ec8271d4adc8c87cee12e39090f987427c8b4370f8b726cc061071be0d2e61933e5462c22c57ffd96e6a801fa99ea1e86b20c72a7eb714e06e7f632c6604541841005d5d91b962d581ac74bb394260d45695aa8e8fdfa8ca0a9d0a3e3e18433964c26d4101f2b11658cf03414c2f7420afbc0c267310b91ad5c970cc4e2941e25533f0f9855bdfc25de331e2ddf7a6225cfc5910b106357762f7ded89104907572e834099d548259f199156ce38488883cd0d8ccea2f3a8246ac35c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T587 : Nat := 587
private noncomputable def S587 : Nat := 24
private noncomputable def exps587 : List (Nat × Nat) := [(587, 1)]
private noncomputable def certs587 : List (Nat × Gap) := [(1,⟨rootShift (F587*1) 0xcdacce6ee0ca6dd0d5a 2275 5, 5, 12, 8, 19⟩), (587,⟨rootShift (F587*587) 0x87d36c1de7bf0f0ef67 2279 5, 19, 20, 20, 21⟩)]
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
private noncomputable def F588 : Nat := 0x12c8920423cee14a8b3157fd0245e9fa27ced3362fe487d4175a3678d95df0bad1bd88f353e23d728a7c19e152a95f5c1628ef7dd3cebc593a4847469c837e2d074f4dd550f3aff996a53b0efdbc5f336c5b75d3768d373634091dca2d691799e5f206ee659d0aaa570b1b254039855e64b9323305378394482a34d91f72ab7607eaef81b84a473f9efc1f313628131fc1839c5273461360697fa9debc1a523de208166d5140db6f287222d9555d588740ac863cc0b668b8bc713c6ef6077416d9f63bebba776de78a2e88b12d64ae190326f27c9d2a74246ce2eb0ac93bd4e1ba19bb9e395d94d01e5a85c9f0f1f4a851be4321440c7ae45151651c0e881eebebe1406e78f48e735261bada00d957c49b92738594311107d40dc8d7b2b26c2d63d7610391fbecf47c0f5536095b6d65ae780f550854a63c1e61a847c6ee68a2ee5e97a67959d604026dac87de8a61d264d7054c82ab88e9f38861b3761931284fc54ff95fb447970d6130057c294c40b7c8f927ac1d5683c71133c464c54f7d22e63494e2e7586f94fc94ea29acb4eecfdae633907574fabfed94381872ca6e37df072544e5cc5fd01478bb8efc8a57dead11ffa8c0927fde72064c2e09754dfbaeb1d591e008c71567b4a7d6d1103c10b7e183433178c6f74164f64838574dcada2ffff76aa858a9974000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T588 : Nat := 8402256487427963005698048
private noncomputable def S588 : Nat := 2898664604163
private noncomputable def exps588 : List (Nat × Nat) := [(2, 18), (3, 9), (7, 18)]
private noncomputable def certs588 : List (Nat × Gap) := [(1,⟨rootShift (F588*1) 0x7622cb6e931af5ed6a0 2243 5, 129188187731, 219043163924, 1704426055604, 2889914956245⟩), (7,⟨rootShift (F588*7) 0x594d6765442cdb84401 2244 5, 1841888283181, 2396183822159, 440575248241, 573161408278⟩), (3,⟨rootShift (F588*3) 0x4434af85d1e461ca5ac 2243 5, 2219049378123, 2289564858857, 794832977201, 820090652872⟩), (21,⟨rootShift (F588*21) 0x671e134c045acdba020 2245 5, 196171269841, 431017486944, 1248355478459, 2742822848495⟩), (2,⟨rootShift (F588*2) 0x5388e29b5f1351643b2 2243 5, 416540902587, 700400481470, 1437824348462, 2417656608697⟩), (14,⟨rootShift (F588*14) 0x7e4ae84da306bd1952a 2245 5, 629016830824, 883764082003, 2007835247123, 2820993949657⟩), (6,⟨rootShift (F588*6) 0x607523706e567b96d2d 2244 5, 1637897181993, 2724711452030, 853371758687, 1419620125913⟩), (42,⟨rootShift (F588*42) 0x48ea421388391a7d84f 2245 5, 1097968518751, 1717195786628, 1118017618787, 1748552086485⟩)]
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

private noncomputable def F589 : Nat := 0x38bdb1fc66c7e91547c68c0a2de01f1fd0495e52bd8bee5b39fc8f365ed3a47c9a59d10ac3b7584dc6bb68ba961cdc2be491579e1cd6ded8abe5f9a96a0156d3e51bdb94918bacc591858da7ea8cc3da140de400aef9e1ddeb1e9131930cb804343f6836f13a074be7622c212f2a98585fc59717abff1a23272a0e19d6b0b89764c99c401b7a37b72e135e7fff84403a44a989eb8b74bbc004e9159e12501913136eed28d9abc580b985bd4b53d8618ec368319eaad0da6b09f1df8d324e417c256bc5eebc8016310f0b061024adc146c22dcc81639080073c1d03c89d68b99476535d28497837ecd020c43785dde6817ff9388adc9d237a6d68ba1eeb52e01dd8ceaeac46b745c7b3f8ac2531d7ca74a46dc9a47f6ac67c2f04ed54000342d680674f8bff5d99ebf4671324234bee26635143e274c3cc94a98fae08452549c1f8e8003007d52c116f2bbf0294e9e366b37bd2ade755536811ade2f1e8e899e9cec7be16e5d9ade076829e135e04fa6776b61a07ce7923b899a4ce666dbe99392472697fffeb47513573cf498937dfb8915ef7d9ef839c451422907d956358132df092f44dc861bc2a75658a45bf2c8c964735769a6b40d1ca0efe58f12da3895ba451455c2ca946d9fda49a5ffce385fb7568fce794523d954668a74299e28e55a601df065d31ec783770f5688a8927e300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T589 : Nat := 346921
private noncomputable def S589 : Nat := 589
private noncomputable def exps589 : List (Nat × Nat) := [(19, 2), (31, 2)]
private noncomputable def certs589 : List (Nat × Gap) := [(1,⟨rootShift (F589*1) 0x87f0fa30c6a1b1372ce 2279 5, 389, 477, 473, 580⟩), (31,⟨rootShift (F589*31) 0xc3538533b21330dc34d 2282 5, 104, 133, 373, 477⟩), (19,⟨rootShift (F589*19) 0xf97f224ce72d38e3a05 2282 5, 362, 377, 531, 553⟩), (589,⟨rootShift (F589*589) 0xb33e6092e3b0aeb0f28 2284 5, 6, 7, 505, 589⟩)]
private theorem check589 : (certs589.all fun (r,w) => w.check (F589*r) S589) = true := by decide +kernel
private theorem sBound589 : T589 < (S589+1)^2 := by decide +kernel
private theorem matches589 : (certs589.map Prod.fst) = cores (exps589.map Prod.fst) := by decide +kernel
private theorem T_eq_589 : divProd 589 = T589 := by decide +kernel
private theorem fact_589_checked : F589*T589 = factorial 589 := by
  change F589*T589 = factFrom 1 0 (500+89)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_589 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 589) : factorial 589/Q+1 ≠ y^2 := by
  rw [T_eq_589] at hd
  exact exclude exps589 certs589 fact_589_checked (by decide +kernel) (by decide +kernel)
    sBound589 matches589 check589 hQ hd
private noncomputable def F590 : Nat := 0x188953e184d2674c4d04f102b70777735839a33a6864c3620e813a6251b2ed5d2191dfc07706e5cf06b16d7c191fd7ab882368913cf4230da2eeb618f89c16e5ded0e5810e9cb2207c2fae2533e7defc1d95088fa38d241420779f376a8743bb4b11658306ab6f00aea86536216f3b4a1a2198eed94f9c9ee77f8dd6848a1dac912f19b882a18a988f362e840b007aa24dc100770779c8be3630c197931410d801a4204d0046ccbfd5937d1c0532c389c57e32b0f9f0efc60e456bc6324b40aa18eadf86c8c6bd1aa406a12b98d95ab5a00e1e8f13feb7b9cc6a5a64bbbb314d0cdf29243dbd9f824774bcf139ed7b69e54dd8d4187b9129ae19bdadf955b3c382879a98b21b68be404e2e24c210b0e2ccb2cace0d72174b651984b4145f051d4b2b4a12f4e436baca34b8a2ac0bf8144a3ef919d191f248a712fdbc01c1f80d0c9d35614e19df9ed1dc95e909a39bfd0741a20af765514dc41d438e0e71afd62d9f5f6a9bbd246edaa44c9ffd05a11a9bd2013e4e3a4a94c88d0ae5c073cbdb67da85210eb2ba4aaac4942ceda15addc6d0f1cf34d23fd76ca2ae9b38b8aa6c079653d225a59a8f7b943df19f65cabcb4307d2478c58dc68b3c124538241810c58f904ddc69e17d75a3c79f63be555d75717b850865f0152bf19a3cb7c303a2121ce96672ac6e2b4f02c3c0b02321efa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T590 : Nat := 121173610000
private noncomputable def S590 : Nat := 348100
private noncomputable def exps590 : List (Nat × Nat) := [(2, 4), (5, 4), (59, 4)]
private noncomputable def certs590 : List (Nat × Gap) := [(1,⟨rootShift (F590*1) 0xceb9bf7bd1f5a3833f6 2275 5, 38623, 234466, 23120, 140353⟩), (59,⟨rootShift (F590*59) 0xd74e990fc68e1c556bc 2278 5, 42331, 70676, 183510, 306389⟩), (5,⟨rootShift (F590*5) 0xb8e6a6800bc16271a6c 2276 5, 8951, 96447, 26813, 288910⟩), (295,⟨rootShift (F590*295) 0xc093929bbc54e6c2391 2279 5, 2959, 300408, 2810, 285281⟩), (2,⟨rootShift (F590*2) 0x922d53add2ebe3e8437 2275 5, 223369, 285519, 238180, 304451⟩), (118,⟨rootShift (F590*118) 0x983ebbfdddba8971611 2278 5, 150118, 155771, 210213, 218129⟩), (10,⟨rootShift (F590*10) 0x82bea6fb9cc798db6bb 2276 5, 264191, 315317, 177228, 211525⟩), (590,⟨rootShift (F590*590) 0x882c0fe9941dd675db4 2279 5, 164326, 337415, 108163, 222094⟩)]
private theorem check590 : (certs590.all fun (r,w) => w.check (F590*r) S590) = true := by decide +kernel
private theorem sBound590 : T590 < (S590+1)^2 := by decide +kernel
private theorem matches590 : (certs590.map Prod.fst) = cores (exps590.map Prod.fst) := by decide +kernel
private theorem T_eq_590 : divProd 590 = T590 := by decide +kernel
private theorem fact_590_checked : F590*T590 = factorial 590 := by
  change F590*T590 = factFrom 1 0 (500+90)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_590 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 590) : factorial 590/Q+1 ≠ y^2 := by
  rw [T_eq_590] at hd
  exact exclude exps590 certs590 fact_590_checked (by decide +kernel) (by decide +kernel)
    sBound590 matches590 check590 hQ hd
private noncomputable def F591 : Nat := 0x12bdb081b07a6893467f390bc3985ea099fedeb4f515e196937bb646fb7bec1712553f0bcf820d2cf3614ca782438a20dc91fe8ad814fde1abce7a3fe0fa56de48a31ec51f074e7afbe60bbf68af314ff5adad31bbe911a11995592b1d8aafb3ddb200f8f7d390d9db9c7f2e0b91f4ed8bfbe1cd604a9f08aa98257b6cb003bdc9617699f9b900981838002eb80ea7350fcf602c58e5d582ec9201160f11bb236d8d5eba339363b61eeee701b5ce9158a5ee373c803e082f0ff3c6fbd0c64213e159cd259fc303580cffdcc5bb2042d6e74b5ef4759e926c00f21a4a45d91dc9dc91ddb9485d1db0d24182cbec2667f19501de6ff26582e3f13e736b3f53ac8fcef6ac42277b2ea691fdadd5a71731652ecf812fc0db23577844fecb27f108427687f56b9022e9eec2989c2352e500c39f1cb955ab843663cf0b88be3454d23824b7495adc527cd5b121045f052d2fe83fffa85a6fe308f62ad0b6bfbd0c023256f856b9a4e369b7750507f0c2fa642c010ebcf67c45deaba70c050646a08e96ff034c661d88e29c66d21fb66d82d68625696d19d8005493977678db4e82da8ce3ecc26f82589a45892f0dc2c19976297fe3f924d5e0492ef352be86c4f31f0b6513787cb104cba56c82dd49962399f0b92cbb36cb8907a054f4387640e8b8d51b99b0d1f8dcb2f04ff115654cee11bb3aa6e2600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T591 : Nat := 349281
private noncomputable def S591 : Nat := 591
private noncomputable def exps591 : List (Nat × Nat) := [(3, 2), (197, 2)]
private noncomputable def certs591 : List (Nat × Gap) := [(1,⟨rootShift (F591*1) 0xec8a23b425eb697f26c 2289 5, 37, 91, 209, 514⟩), (197,⟨rootShift (F591*197) 0x86d26e2f8b85416c3aa 2292 5, 515, 519, 129, 130⟩), (3,⟨rootShift (F591*3) 0x8890f2df749c5ddb563 2289 5, 226, 589, 33, 86⟩), (591,⟨rootShift (F591*591) 0x9badd4d54d2503865d8 2293 5, 308, 477, 113, 175⟩)]
private theorem check591 : (certs591.all fun (r,w) => w.check (F591*r) S591) = true := by decide +kernel
private theorem sBound591 : T591 < (S591+1)^2 := by decide +kernel
private theorem matches591 : (certs591.map Prod.fst) = cores (exps591.map Prod.fst) := by decide +kernel
private theorem T_eq_591 : divProd 591 = T591 := by decide +kernel
private theorem fact_591_checked : F591*T591 = factorial 591 := by
  change F591*T591 = factFrom 1 0 (500+91)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_591 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 591) : factorial 591/Q+1 ≠ y^2 := by
  rw [T_eq_591] at hd
  exact exclude exps591 certs591 fact_591_checked (by decide +kernel) (by decide +kernel)
    sBound591 matches591 check591 hQ hd
private noncomputable def F592 : Nat := 0x37e2108e01b98d0fa5bc3a104cad27706e67fc304667b0fa13ab168f63e4ffd6a34fd48a6bd53df7e82897ddeeac8c2fcdb42117cc378bf93eb4baf168f73da33a60d184aeaa32610a4d7e80b9b0a5b97a4ebb171230f804ba18c163ad144a4232d67cb7a45c5a3cc4aa834c7a36581fda38b2442d2d239eee33b4b4bdaea3b1ba3191617d1de34a604ded506b5868f43181f587d115d6ca4c8d41374817395393cf3dc72996c8b54697baa4a2d8edb46957f1ea855fc289ea8192829caab9ff19d4050ea1e39159a07a16facd425c1fca610448d74f571608856b6a12aca96126030f6fb40b3413ef206eb988a708b367781b11fe6d7e7cb23d81798dc1d7aa4f52c6e8bba772d1d4a27bf4b4d264e9c48b7462662f4d0a55e957637a8b52d2c87022b820e34bf9ea202fb0dbbf725e854a7c99ba597a44118ad746c25596d4f9009b633169f9e57bc222850d80c3d73347e3290ace67857a533e8ac337f53deeefa3c9660949501bd4142bdbc6934b78682a665977df23c03c57b9bc79303ad725b94d6586fe0dea6808dd05ef7791cc9a539c1d440fa2b34c5a2c55b6c96e1a29a6409be164c72e56774a6cd5bf5108eac27814e2cf376fa8be0c12f1402feb521eae13c1a84f3b6a0183e526d65f184575b5f1910ae36fd9c23cb27999ff5ef7c88c2e521b0aa18932331b382314468ac60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T592 : Nat := 72712409055232
private noncomputable def S592 : Nat := 8527157
private noncomputable def exps592 : List (Nat × Nat) := [(2, 20), (37, 5)]
private noncomputable def certs592 : List (Nat × Gap) := [(1,⟨rootShift (F592*1) 0x88fb18ca8b58c9c3761 2279 5, 7142044, 8352499, 309919, 362445⟩), (37,⟨rootShift (F592*37) 0xb427f62fc8ff2c94943 2282 5, 3106123, 8525816, 1665284, 4570941⟩), (2,⟨rootShift (F592*2) 0xc1b85d2b7fe2c29d97f 2280 5, 248709, 7992821, 81521, 2619860⟩), (74,⟨rootShift (F592*74) 0xfec779ac48b0ab5371e 2283 5, 5505904, 6672583, 6087831, 7377818⟩)]
private theorem check592 : (certs592.all fun (r,w) => w.check (F592*r) S592) = true := by decide +kernel
private theorem sBound592 : T592 < (S592+1)^2 := by decide +kernel
private theorem matches592 : (certs592.map Prod.fst) = cores (exps592.map Prod.fst) := by decide +kernel
private theorem T_eq_592 : divProd 592 = T592 := by decide +kernel
private theorem fact_592_checked : F592*T592 = factorial 592 := by
  change F592*T592 = factFrom 1 0 (500+92)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_592 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 592) : factorial 592/Q+1 ≠ y^2 := by
  rw [T_eq_592] at hd
  exact exclude exps592 certs592 fact_592_checked (by decide +kernel) (by decide +kernel)
    sBound592 matches592 check592 hQ hd
private noncomputable def F593 : Nat := 0xe6fa23dfa9532d4260e8c1fadedaf660bb8582aba4b3da85c4ef24fa3f2ddcb4939a1861138d697b45349bec674b00795da11b3695f11b0a83edac210fdd522e9020df4e2fa886d1c65a0e4152c003595a331ff7db306c1f77f124982e555df7029cad8415b12a1126093b954617a367ce6cfb1109f3dd6301391e4457a1661371c0a3c8e8f2577c55acb8d14c42320c6cbb4d1f5f317edf0ca1df909ed04c428e0e0a58ce821868052710819c080bea3d77445ff94f6eb06a0a10c67ba42a6139681cec64c01c83844271e46ee3c640f445f4f231cc5f1ceae998904c52bb165be456bbc346872afe9ee8dc01ba919f4e14272a0bda548f4b8a0ba4aeeda5f00b90dc75eaacbbab2c9fb2b51b4a7cdf6bfccdb08423bc37e534ae572644036775b12ba5cb81ea71af31bc2a8bd1aef28aa0056af56ea0702e243864d17355beb534ff6d3b9487a6f7b2d459ea0a3caf68bc5bc780d546c9e33c83b517ee8ba66cd12f0a5d6d4fd43f24f60ec3877cc515d684fdf76da6cf26c3a7a0bac78772e844b6a912a19b24a18d573ae85a2c6af2e0e474165f25e1a08a219ae9c5045a92e765168e1d1915f295c757a49b5af02d438bf75a5164ccdd81d87899a3038949cf27eddedb31b2aca20f7673b285901854a6b9afc459b8bd6a8cecc2612f4a378d2a01df88aaa2ff2d41cd76734a5310c88f1592be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T593 : Nat := 593
private noncomputable def S593 : Nat := 24
private noncomputable def exps593 : List (Nat × Nat) := [(593, 1)]
private noncomputable def certs593 : List (Nat × Gap) := [(1,⟨rootShift (F593*1) 0x86c153ba46aec9450fb 2302 5, 4, 5, 17, 21⟩), (593,⟨rootShift (F593*593) 0x16228aae52af2ac7057c 2307 5, 1, 3, 8, 23⟩)]
private theorem check593 : (certs593.all fun (r,w) => w.check (F593*r) S593) = true := by decide +kernel
private theorem sBound593 : T593 < (S593+1)^2 := by decide +kernel
private theorem matches593 : (certs593.map Prod.fst) = cores (exps593.map Prod.fst) := by decide +kernel
private theorem T_eq_593 : divProd 593 = T593 := by decide +kernel
private theorem fact_593_checked : F593*T593 = factorial 593 := by
  change F593*T593 = factFrom 1 0 (500+93)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_593 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 593) : factorial 593/Q+1 ≠ y^2 := by
  rw [T_eq_593] at hd
  exact exclude exps593 certs593 fact_593_checked (by decide +kernel) (by decide +kernel)
    sBound593 matches593 check593 hQ hd
private noncomputable def F594 : Nat := 0x17a4450094a5c2694da402aae44564e15e64bc2b4ab73e4fab7f99c36f252fdbf3c206c27d29e17380ce54c94ff0eb06517abbbb2f612ed56da1ae8cb79cfc7d2af4155b013112c053bb95039854a19738c8d9924bb8bb21b0ff39d4e5fab09bc3edb854563f73ae1336e8a55bf9d8c2787b3c613ee25ecb060766bb933afb4b0888e61b653d713b89ca2ec37e3ba6f00ae6756409452f229cefbb56d6cc6f90c59f0390d768b6596bdf32a5cb2459134c8405356b6ff3b4979072c91517b9e7cc3c94faf39d482deb7a8fed6c19541c5d70730682088b88b7bf8311814f751d66e60d9949e2d04b454d9a588784510671214166202b76cbdd5d6b10f04325f9a21b497b9127047ac4cd0078ea93711749c0290fba9ed7ef56a9cd6684fd89569a4a54b1de21ae463ba7a3a1c73a7d5efa388eacb74d46adf9fa51465b76c69f1679487cb8f0449842ca54ad69b575e20dc827d857a470b3f1afe26bf03019f2e83775cd9373a19d62e82197959b74d35106a94eebd08813f0c6d684974571e0e74b6a2343bae312d88dbe83e0907923d795c1d9278e2383650b0e4578a0b48eff49d5ba4ddc353666b90e164e6abe586aa563ae91df4a0531e38fb3ce7c45c1983335def2fee752a2dbe0953758051b9ae6b8c07546c4a2a80014e41a37408bd973c61e6fc30cc6694e386fee4ffb29c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T594 : Nat := 15498567526762454466816
private noncomputable def S594 : Nat := 124493242896
private noncomputable def exps594 : List (Nat × Nat) := [(2, 8), (3, 24), (11, 8)]
private noncomputable def certs594 : List (Nat × Gap) := [(1,⟨rootShift (F594*1) 0xd299e73388b047fee00 2275 5, 275509619, 6725329218, 4879615250, 119113877521⟩), (11,⟨rootShift (F594*11) 0xfdfe9d1b3b20b452d91 2277 5, 45284839459, 56089820572, 92785770547, 114924493137⟩), (3,⟨rootShift (F594*3) 0xf32e69b86e68d6f1f0a 2276 5, 31642003377, 60906873544, 51170558764, 98496884495⟩), (33,⟨rootShift (F594*33) 0x92a4d2d249b249ca8cf 2277 5, 8382849478, 38104057907, 26847009073, 122032489195⟩), (2,⟨rootShift (F594*2) 0x94eae2f1e52065b481b 2275 5, 24299733065, 91997231642, 9131952478, 34572986675⟩), (22,⟨rootShift (F594*22) 0xb399ee5af5fe7ee4b70 2277 5, 9853019767, 92017648257, 6929967194, 64719172271⟩), (6,⟨rootShift (F594*6) 0xabf4847f7ae660b7d96 2276 5, 4408177269, 26758705601, 16287206135, 98867293086⟩), (66,⟨rootShift (F594*66) 0xcf62bde466f30cbfac0 2278 5, 2421079019, 3103843542, 96511102703, 123728040475⟩)]
private theorem check594 : (certs594.all fun (r,w) => w.check (F594*r) S594) = true := by decide +kernel
private theorem sBound594 : T594 < (S594+1)^2 := by decide +kernel
private theorem matches594 : (certs594.map Prod.fst) = cores (exps594.map Prod.fst) := by decide +kernel
private theorem T_eq_594 : divProd 594 = T594 := by decide +kernel
private theorem fact_594_checked : F594*T594 = factorial 594 := by
  change F594*T594 = factFrom 1 0 (500+94)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_594 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 594) : factorial 594/Q+1 ≠ y^2 := by
  rw [T_eq_594] at hd
  exact exclude exps594 certs594 fact_594_checked (by decide +kernel) (by decide +kernel)
    sBound594 matches594 check594 hQ hd
private noncomputable def F595 : Nat := 0x62e0bcca1e4a1dd7be3e438f2eb038ffb4de40c294128c6b4ea30a84820f6411bf13503bff0f8063ca033e4828f512191599bf1fcee1c57c82d2e3adf53d45b66114778e93053e19a42e5e3b1708f07ef8842a5c787b4c0628bf10978304b2edb0f7090d322ee3ed90e58d4bf2c57d35084b85d3a7fd029ff47ad6d75762827e34ea40d78628b7a649a266860b015726f991fc92c7841a41aa3f0aa837c274e41564322add6eb8092643c261097f11226dea295d61d3c3fdddb171cba4ebfd5de0cfbfafb6e6adcea167cadc28246d04572c3af7712ece7514aaf618504f37d4536d564a049c8b80f6960e9d85b00049bb70fe7a3f7739ec950d4e1c6eec3eded0356def3ccc96ad3efe82c767cc96cbc59c09624bdd50d6832877ffd4f8a13cf54348ac6fb982bb9e9685a6529b3c2db35b951f06446fc72b7591996daf50ac65160bf45ec749d5686be5b91a7880688af2a707e07dfea14db2e585ce7ff1e608f0238fb584c93683dd9f6717ca693b489bd314fbaa3c315ee33097c62a409443da60dd6294d04e2ac382ca0d1b8c659c415dd030a57442c9883caa59fe0595f49dfabb922a21b44b36e31d7214a3404348829c65a8c775ea0d496e73bce65164ef91676f6cc0cf6dde36f182b9d5a0e7191495b58530a0a4a610b5194a88f4fc457c9a0f2b7bd10a4785233ea8e80990f5aae054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T595 : Nat := 125333700625
private noncomputable def S595 : Nat := 354025
private noncomputable def exps595 : List (Nat × Nat) := [(5, 4), (7, 4), (17, 4)]
private noncomputable def certs595 : List (Nat × Gap) := [(1,⟨rootShift (F595*1) 0xcdf574b0366d279bdeb 2298 5, 185391, 243071, 245717, 322166⟩), (17,⟨rootShift (F595*17) 0xc7cf349d40d18a99b8a 2300 5, 43798, 292915, 19485, 130313⟩), (7,⟨rootShift (F595*7) 0x9bb0b2bff72d2dee0ad 2299 5, 15193, 29054, 170830, 326683⟩), (119,⟨rootShift (F595*119) 0x970aad47fcfe5ba3caa 2301 5, 105220, 256467, 94503, 230345⟩), (5,⟨rootShift (F595*5) 0xb83714d28c7bf5269e0 2299 5, 263097, 338872, 58390, 75207⟩), (85,⟨rootShift (F595*85) 0xb2b707715ced0a634ac 2301 5, 21550, 60171, 120731, 337100⟩), (35,⟨rootShift (F595*35) 0x8b40ea268e61f4a2198 2300 5, 135141, 351160, 2224, 5779⟩), (595,⟨rootShift (F595*595) 0x871886f5b710024fb87 2302 5, 33152, 36679, 316791, 350494⟩)]
private theorem check595 : (certs595.all fun (r,w) => w.check (F595*r) S595) = true := by decide +kernel
private theorem sBound595 : T595 < (S595+1)^2 := by decide +kernel
private theorem matches595 : (certs595.map Prod.fst) = cores (exps595.map Prod.fst) := by decide +kernel
private theorem T_eq_595 : divProd 595 = T595 := by decide +kernel
private theorem fact_595_checked : F595*T595 = factorial 595 := by
  change F595*T595 = factFrom 1 0 (500+95)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_595 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 595) : factorial 595/Q+1 ≠ y^2 := by
  rw [T_eq_595] at hd
  exact exclude exps595 certs595 fact_595_checked (by decide +kernel) (by decide +kernel)
    sBound595 matches595 check595 hQ hd
private noncomputable def F596 : Nat := 0x21458c101c636143eefb8f1f7344b6dadce294b210864afc939fbb39f5156fb67d9b2b31e9d9a67c8deb7bc4b1b246750f2ddf3ef5bb18b8e19640e30284afd94e60daf30fe99ea34c79c436a6ab75b6123af9ad89d1565ca6dab6b9de8ca8e49c32e623595ed79acfe8deaf50a165c75057ff930e63fce99665f585fd65fc1415fa5f7c2768e8f6f46c8f79c5e533fe9c602e6eea835ab5add8a7baec028fbc0c9bd8fca475081fd7379cfcf1e0b074bcf0c36a90bb7a3e8e363fd13535be5fd2c17249c36790b9752153893a78deff18ac137d778ae58d35ab3505ab6638104a3fc5661cd5ce5cb8c5984946b28bfd28558339885d808f030e767479104b01437ad7b262586065e10dd574806a88a22ea69e6d93acfdc073d6a6420d8f9a6f049afe6b06d2bc5611aae6bccb2ad7d6b4a35fde4832476044fa44e1bae843406720853836a9f363fb727db3b2809c32c19ff996ea142a30b8164a7a0a3d35e155169b2060363dcb1412ac1bef184d6eff5665a12e14a0ad98748fa4b99d21d02b044877d1bda592fdcdad77d0b1dccd917138570c0db8e3de1c753153a2f0dd33d16f7d2e545a6f5f449cb924aab2f9e2413f106753ca1c327dde3f0edeb9d974215e649e2ffdeeb99fa61afc9c105a3776a9d31f0d18aa67a39b7a08f95fe14a3b025f8f9dc23ad64ff34084eea3c547508d30b037883400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T596 : Nat := 211708736
private noncomputable def S596 : Nat := 14550
private noncomputable def exps596 : List (Nat × Nat) := [(2, 6), (149, 3)]
private noncomputable def certs596 : List (Nat × Gap) := [(1,⟨rootShift (F596*1) 0x1630d75550f44d5fd2e1 2307 5, 241, 656, 5284, 14383⟩), (149,⟨rootShift (F596*149) 0x1d164841132039669e97 2311 5, 2973, 10298, 3374, 11687⟩), (2,⟨rootShift (F596*2) 0x1f61ec2f1ab751c080fb 2308 5, 577, 2626, 2709, 12329⟩), (298,⟨rootShift (F596*298) 0x1491511131f4303a8b8d 2311 5, 325, 10823, 262, 8725⟩)]
private theorem check596 : (certs596.all fun (r,w) => w.check (F596*r) S596) = true := by decide +kernel
private theorem sBound596 : T596 < (S596+1)^2 := by decide +kernel
private theorem matches596 : (certs596.map Prod.fst) = cores (exps596.map Prod.fst) := by decide +kernel
private theorem T_eq_596 : divProd 596 = T596 := by decide +kernel
private theorem fact_596_checked : F596*T596 = factorial 596 := by
  change F596*T596 = factFrom 1 0 (500+96)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_596 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 596) : factorial 596/Q+1 ≠ y^2 := by
  rw [T_eq_596] at hd
  exact exclude exps596 certs596 fact_596_checked (by decide +kernel) (by decide +kernel)
    sBound596 matches596 check596 hQ hd
private noncomputable def F597 : Nat := 0xb409304745020da85d0d3954b35deb44a06f6d5dae90dc9288c10db225dd0199c2404901fa821505ccad10f18fbadda815775fed32d6de5cf605448f9ce487d99b1a3649f709e134c751f66d583fbfe6656ebc6fc6e4a8596125807ab9cfa31cce1248e7f3f4c7878e4c3a4dbb82523c521a0780c0eefee63d170671edcd0b5cbeb2e78334bee5de53caaafbf1b2d6889420d378065fa7adae8dca86f235e6197554c021929496505b3d936c7a1e90d5e77950d170fef5ace9b60d794a146d3dc296da7ed958af731087d97e5d0cc7479ef1efb49e0fc9a461268b5967dbe1f5132453f9ebc7eaae59e60eaaeb4a063f282f33ad4b36820639aa74cc6888ea505833387999395c1b5d26a07b5352500002ced15aa93bf0806fad279d9ca21cb35261e1f8e8994cc867c2c395510b02900a39ad40f59e48bd20c137b8936e3a75d1a5be7dabbd9eeb4b200273f74f0011f11b0999b2c46407732a9c86dcc24a989b53ab8410d3445831237c142d33434a93ade883181781b15b7567dca4873730d8a3d512123d80fa86b257f28f0bb591fca71bac71712dafb55621798d27157538603eadd5ddad9d698fcdc9639184cc3f6a754a7534171e873c926078b9bdd6694fb9a7cc57d17b925b967a2408537db2a359445aaef42f6ea4bdf367635723913e8e01e91676fc21f2b8741571ea428e7242dc2d7545cba50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T597 : Nat := 356409
private noncomputable def S597 : Nat := 597
private noncomputable def exps597 : List (Nat × Nat) := [(3, 2), (199, 2)]
private noncomputable def certs597 : List (Nat × Gap) := [(1,⟨rootShift (F597*1) 0x131447305d0585aab0aa 2316 5, 162, 289, 199, 355⟩), (199,⟨rootShift (F597*199) 0x15a3cbf3f8b8964f9b95 2320 5, 32, 361, 25, 282⟩), (3,⟨rootShift (F597*3) 0x1607e0e760d4eeb35218 2317 5, 117, 316, 127, 343⟩), (597,⟨rootShift (F597*597) 0x18fcce649301e92654b2 2321 5, 68, 537, 29, 229⟩)]
private theorem check597 : (certs597.all fun (r,w) => w.check (F597*r) S597) = true := by decide +kernel
private theorem sBound597 : T597 < (S597+1)^2 := by decide +kernel
private theorem matches597 : (certs597.map Prod.fst) = cores (exps597.map Prod.fst) := by decide +kernel
private theorem T_eq_597 : divProd 597 = T597 := by decide +kernel
private theorem fact_597_checked : F597*T597 = factorial 597 := by
  change F597*T597 = factFrom 1 0 (500+97)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_597 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 597) : factorial 597/Q+1 ≠ y^2 := by
  rw [T_eq_597] at hd
  exact exclude exps597 certs597 fact_597_checked (by decide +kernel) (by decide +kernel)
    sBound597 matches597 check597 hQ hd
private noncomputable def F598 : Nat := 0x4cd08e40dd86c1ee8976beffd5252aabb295cb4fcf8fd7cd58c5165245f027650c94886c4d515f219d148012d60e9512691ccb77c2f2c629dc21993313abaf7e062cf36392d588a2a212d21c3288ff3ba453219080035be1f74a5bebf3c3804b7667f314815cd16b73877d380b22406893b587ade7fec5fc3e7497c81b5fb2c6b2cf0916044873ae38be889bd9b5094df1c63ef25a8280c2aa07f29f3f1ef33afd4a898234f036bd7c8ed9c4447761af56da93f0658446c75c19fd3ef008c8584df6c833d17522fba615d2bfe0b19a4c30a4f1d9cef477d951159af5ce94eaa83f1cc9db5e4507f439dbd9a91043236f1d72180f5ef95ff4b890f71bae3de9bc296a303e6865c2f31ce83bcbe042f77372b259bfc86268dab34be08914f3722d27c653ea963109818c717ef3b115414b53594d8849a32fa72545e5d7bbd5e487b93e8041df90a6278d03817f1838697098227f82f9714e8d0c86009e5e31d50df3b705f5abcdfde1ae5e1fd30ab527438eb8810773f9977ce5dfbdb2cf6a4e25aac5eb7961e395f22d04c5c8a42088fa137a09c27bbfeec0540dee8debb3de93f6287176388acca2d7321b4aad59abec88499a7c970cf79b402a3b2e783dcb1118dec8ed7ce7888f3c37ae952cd5c2e6084d83d20d6e661d568ce6c7b1c74c7f3ec9b52e8124e77d08d20062fa1550f0979420cc5896806de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T598 : Nat := 127880620816
private noncomputable def S598 : Nat := 357604
private noncomputable def exps598 : List (Nat × Nat) := [(2, 4), (13, 4), (23, 4)]
private noncomputable def certs598 : List (Nat × Gap) := [(1,⟨rootShift (F598*1) 0x1d3586453d067ff6dd98 2312 5, 60948, 337627, 57475, 318388⟩), (23,⟨rootShift (F598*23) 0x185cafc1fe3d8f23bb24 2314 5, 55594, 200063, 90543, 325832⟩), (13,⟨rootShift (F598*13) 0x1033c8c827403313fdc6 2313 5, 25129, 106209, 81496, 344447⟩), (299,⟨rootShift (F598*299) 0x1b06fb85cdbd07f9d4fe 2316 5, 137488, 188807, 125767, 172711⟩), (2,⟨rootShift (F598*2) 0x14a76884c9da74c7a8f3 2312 5, 39367, 105834, 114465, 307727⟩), (46,⟨rootShift (F598*46) 0x113a00dbd4dcf8097c7d 2314 5, 27179, 316451, 4563, 53128⟩), (26,⟨rootShift (F598*26) 0x16e9da523130df9e2f1d 2314 5, 95795, 240756, 81371, 204505⟩), (598,⟨rootShift (F598*598) 0x131c759ea61340da252b 2316 5, 78162, 129961, 159781, 265670⟩)]
private theorem check598 : (certs598.all fun (r,w) => w.check (F598*r) S598) = true := by decide +kernel
private theorem sBound598 : T598 < (S598+1)^2 := by decide +kernel
private theorem matches598 : (certs598.map Prod.fst) = cores (exps598.map Prod.fst) := by decide +kernel
private theorem T_eq_598 : divProd 598 = T598 := by decide +kernel
private theorem fact_598_checked : F598*T598 = factorial 598 := by
  change F598*T598 = factFrom 1 0 (500+98)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_598 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 598) : factorial 598/Q+1 ≠ y^2 := by
  rw [T_eq_598] at hd
  exact exclude exps598 certs598 fact_598_checked (by decide +kernel) (by decide +kernel)
    sBound598 matches598 check598 hQ hd
theorem band_589_599 {n Q y : Nat} (lo : 589 ≤ n) (hi : n < 599) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn589 : n=589
  · subst n; exact exclude_589 hQ hd
  by_cases hn590 : n=590
  · subst n; exact exclude_590 hQ hd
  by_cases hn591 : n=591
  · subst n; exact exclude_591 hQ hd
  by_cases hn592 : n=592
  · subst n; exact exclude_592 hQ hd
  by_cases hn593 : n=593
  · subst n; exact exclude_593 hQ hd
  by_cases hn594 : n=594
  · subst n; exact exclude_594 hQ hd
  by_cases hn595 : n=595
  · subst n; exact exclude_595 hQ hd
  by_cases hn596 : n=596
  · subst n; exact exclude_596 hQ hd
  by_cases hn597 : n=597
  · subst n; exact exclude_597 hQ hd
  by_cases hn598 : n=598
  · subst n; exact exclude_598 hQ hd
  omega

private noncomputable def F599 : Nat := 0x8ef1ed956b015a30905686d0136458fd6b7ded935664e54ced31fe62eabc362e5410e858d3a5bf30a04fbeca1b93f6912f6e27c01bf570f4eedac463805f60c09d4e6b17352e92feb780bd2d3cd6bce0af34b8dcb96b10121abf8b2ee2330b6a14f20555dc75a273d27d604c72fd720517ddf79428594fd3311257f449a3cfc453a8ff918be5d1977cfaba0c3461f21f88746ad0c20b3dacfbc5f33218e65b8b9a84e5554d366b0b08ef7522f71dc0868b8db4b893fab3477e3521529b99331a75e089a4359bed2d633aa2eefcf9288228207f391f690353a9ece132997f07a8f831f9fda4ebdbe13660751eb79c9b7fa2e85cb3ed92803c1f6bc95e6ceccb3d2d0cf55e77261d8146eef35078c16f983eb8ba3c2a2fb55e832e6cfd897645d4428b0f0ee1b3ff410a072db11f71cbd2cc31788b7ca39d8588638469e6cc6f3717ae241e78c1540ab13eb67f03cb78204a765f8a6d98a6d9a3ee60ca21f0e08743443f8efdb47c9388d1af59c8184b9edb1c197afb9808c7a39b1f6ea4a54310f8c41be7facf29c073c6c2cfa703d6c6f7887fb325f19b68e72b76b99b49dee2ef747287f9931b83ca07c61965b7bd3c260cfd5c29a05b39ce0c58745a343444bb3f3ce8f3a9b021c0f27f27de9b71b260ed284187617b6a9cc9ec533e5ba01a42821e98a144c58536759a4415093687b3de7f0fd9134fb516acf137e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T599 : Nat := 599
private noncomputable def S599 : Nat := 24
private noncomputable def exps599 : List (Nat × Nat) := [(599, 1)]
private noncomputable def certs599 : List (Nat × Gap) := [(1,⟨rootShift (F599*1) 0x15697302a9c2e602add8 2330 5, 2, 9, 5, 22⟩), (599,⟨rootShift (F599*599) 0x1bfee9059ce77838bde6 2335 5, 5, 21, 1, 4⟩)]
private theorem check599 : (certs599.all fun (r,w) => w.check (F599*r) S599) = true := by decide +kernel
private theorem sBound599 : T599 < (S599+1)^2 := by decide +kernel
private theorem matches599 : (certs599.map Prod.fst) = cores (exps599.map Prod.fst) := by decide +kernel
private theorem T_eq_599 : divProd 599 = T599 := by decide +kernel
private theorem fact_599_checked : F599*T599 = factorial 599 := by
  change F599*T599 = factFrom 1 0 (500+99)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_599 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 599) : factorial 599/Q+1 ≠ y^2 := by
  rw [T_eq_599] at hd
  exact exclude exps599 certs599 fact_599_checked (by decide +kernel) (by decide +kernel)
    sBound599 matches599 check599 hQ hd
private noncomputable def F600 : Nat := 0x74ddf0dba4c528c5a318377103c9efb402a0e7098d9a4bf5fa204124c6a8779109910d6ddbd7f458e25dbdbf91c5126d8afd945f1eeb721ac2568f0aab9223641936e2a99868b8e8bdc1ed3c4052783165f8815769f4327833dabdd22951a3bdc5821508240feedfa25e73656e435712fe0d7fe7ab7759500e53fc3a89f3ffca67c01005ac832389f98de9ed09e969b48ca21536c2d099c804bfb7d27638abf8088ded813131b6f74778c82eea8e068c4a992c8f90512a6e91040ffd4ae1f9081ad16428c3c6779eddc0b4e932331ca6eb0ef258e4cfac28d77d47597141960c432ea8d022d22cbf507072e3f63c8a28f8e16436f3bd1a76fbd1b1fdb7aa7731af7f1ca97bc78360b92986f63dcd771c06dc52858951c57c1d62651316ab2e3945a91f73a6a07093ff7174d2c99f72f4f7b2990bdb81a79bec04e82c7f3114b785063b3382c9bc713aeec626db5c0a01471148df479b21ad210dcd23b2f56dcc5e99e79cc01937301df235b387d066058857d4175b4e933a58dfe9a4b7b80032948203339a83b4272d263bfd269d7535f4c40d19284420e721b64df035082a38bd2dfb5394250704eba0d1a85e92240631c2999bbdade39e3653a6fe6c70a3877a40e0f05b272bcc32bbcd9bf033abb70cdc14e2d5ccad17b045548e9c35c7abc47b68f105325d8824153d3844e531d7b5d5ce539300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T600 : Nat := 2176782336000000000000000000000000
private noncomputable def S600 : Nat := 46656000000000000
private noncomputable def exps600 : List (Nat × Nat) := [(2, 36), (3, 12), (5, 24)]
private noncomputable def certs600 : List (Nat × Gap) := [(1,⟨rootShift (F600*1) 0xbd720654d7a7af5a3b7 2284 5, 24073089958915618, 46525699767337209, 128306448879175, 247975948619543⟩), (5,⟨rootShift (F600*5) 0xa971f3b83fcc067a61a 2285 5, 5873167662199685, 40371253190388899, 3710523691095149, 25505570420925870⟩), (3,⟨rootShift (F600*3) 0xdac0b1fd1d6bc5b4673 2285 5, 12177503017111194, 15954696674072297, 28097740037851037, 36813041138313402⟩), (15,⟨rootShift (F600*15) 0xc3a88b687b84fb1aaaa 2286 5, 28308982289124818, 36884131447693279, 9640742020513631, 12561044841040736⟩), (2,⟨rootShift (F600*2) 0x85f5483bc86f34a12a2 2284 5, 4231545295420, 4893331938193, 40344475516210597, 46654093668049491⟩), (10,⟨rootShift (F600*10) 0xefa1b0254ad576df5b9 2286 5, 7712661452634204, 25429109741201407, 11140413098320219, 36730613547512383⟩), (6,⟨rootShift (F600*6) 0x9aae78ac109bd6efb56 2285 5, 22561071639791699, 24035919837085012, 23068286421573342, 24576291944834797⟩), (30,⟨rootShift (F600*30) 0x8a59f313c2d7cf421f6 2286 5, 20281527070113188, 41089800962475671, 5659108755424079, 11465194488635766⟩)]
private theorem check600 : (certs600.all fun (r,w) => w.check (F600*r) S600) = true := by decide +kernel
private theorem sBound600 : T600 < (S600+1)^2 := by decide +kernel
private theorem matches600 : (certs600.map Prod.fst) = cores (exps600.map Prod.fst) := by decide +kernel
private theorem T_eq_600 : divProd 600 = T600 := by decide +kernel
private theorem fact_600_checked : F600*T600 = factorial 600 := by
  change F600*T600 = factFrom 1 0 (600+0)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_600 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 600) : factorial 600/Q+1 ≠ y^2 := by
  rw [T_eq_600] at hd
  exact exclude exps600 certs600 fact_600_checked (by decide +kernel) (by decide +kernel)
    sBound600 matches600 check600 hQ hd
private noncomputable def F601 : Nat := 0x30fe96c5130d96281e30d034086d886a581c48f25c801401c65a7f276a61a378100b4d8b1606d2d04c2a652e28c4ce6652283afaddf53787cb701688f4ab70daf4cab53f93d7e71cf2e84d9725d6bffbe8bd4b8e93435ca19c8fffd60142abdd0b8ed5e9265087bebfb8be0623f7b35913e6b1d015766096ac55400a784f7801d406b01ca459b4bef2b3b5cd97e2442b63d69aee6e4a37532ec9a0737f3dd08790e5a5d4a537735f67bf86ff8c8000117d8c015db5a450fbb49778dc5ed9d9de8540065d3ae9e2226aff448176cfec2ce07de76b15ae8fc66881734dc65164a19f95ad25ba4b613ca891be9497c1dae216d7b16a21a11318db6b03246fc8874707556d87b1499de3e3ce7d80686b98de481b73c1081b9b23956965164461fc3e1910c698c34720308c4e66deb1fd9272cfc1c2c79b27da491937d00e063db8ec7b8b4d5c3bb68f6cac31352ff7ce78bbdd55a38e23c16ecc1faa7fc7b7f31e0d0c83bfe2e4202124d74892a07f4fa7c7422c9911c184e39e6128f69d7dc9aec52cabc36a9a5c8a58f90eb39c89481658f12e9678e8b4d81acc1fcb30ece429377b3fc31370003651c33a7b1b8b77a289c230bac4db3a78d4878a063f5d3cdd9c40c7d441fe27fca109b07daa2bd1fa4fba2db928b9c55efb921e4b92a6230a979024b639a36260cd4122fdf06ecfc8e3321bf63ff01098f55af625ab7d34300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T601 : Nat := 601
private noncomputable def S601 : Nat := 24
private noncomputable def exps601 : List (Nat × Nat) := [(601, 1)]
private noncomputable def certs601 : List (Nat × Gap) := [(1,⟨rootShift (F601*1) 0x2492cff5138ccc326e80 2339 5, 2, 3, 15, 22⟩), (601,⟨rootShift (F601*601) 0x2fbd58ba9a4069f3f42b 2344 5, 2, 11, 3, 16⟩)]
private theorem check601 : (certs601.all fun (r,w) => w.check (F601*r) S601) = true := by decide +kernel
private theorem sBound601 : T601 < (S601+1)^2 := by decide +kernel
private theorem matches601 : (certs601.map Prod.fst) = cores (exps601.map Prod.fst) := by decide +kernel
private theorem T_eq_601 : divProd 601 = T601 := by decide +kernel
private theorem fact_601_checked : F601*T601 = factorial 601 := by
  change F601*T601 = factFrom 1 0 (600+1)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_601 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 601) : factorial 601/Q+1 ≠ y^2 := by
  rw [T_eq_601] at hd
  exact exclude exps601 certs601 fact_601_checked (by decide +kernel) (by decide +kernel)
    sBound601 matches601 check601 hQ hd
private noncomputable def F602 : Nat := 0x8d865072ae2c146af243f877791877d924a732f9d476ffca22fb4c5e88d131487691bd40dc1f7d38215b57a8a42a1cf69a8b8df382effc7dbea99a21a523555bd890ec2b2a8493a4c3a462588469e655334d13779fe00a4295d6ab7db593f9214581073976ec6b99147ac824d802be2e5c4ec4805fcc24de025fb5aa03c3109f5b0b370c7ddd3a04553fca30f92b467cf4b83addb852e066be14fbb071294d857c009b9e88c238a845a76e8245f28a6f3ff97a6eb385408113bd25cc77850a7476c4746d97998ae34fe4b5c7cf0fdc3dfbb3e72540c0d9898f003fb185c998831e238bacc60662a464cf7d903f0fdc023709f46a8dd86de10cbde5ba1b31ff8f33bcec1379f90f07ef92fe9fa12acc011e465340ca56b54e0f4e607e4c43dab7ffe1a779097ec646642bb3b425ecc4aa1d20f4314453ab8590fc74a40b5ac1b4cd3c4c27092dfeebe9c6139039c9a133375c0f7dd3e272682f5f8fa66e98c83721a7528ddb60daa868820d0c0eafd81136b67897c21d853c2b77ca077ab356dd872b776ff65e738746c2a11c35978128e93e4ffe9511d9cc70a21bd96c65d9236fd5c2fe0dd787b7d5106bcffd19da684c06335b4ac48fd7f3574f84b327df03eaa13da51ec461ab8755f21e635e44659b91fa15aab137e8079db80a7e95f09ff6a03c2ee8a4c67f3f5bbff5e916205919c5897b1b2ff4a5340fb647e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T602 : Nat := 131336659216
private noncomputable def S602 : Nat := 362404
private noncomputable def exps602 : List (Nat × Nat) := [(2, 4), (7, 4), (43, 4)]
private noncomputable def certs602 : List (Nat × Gap) := [(1,⟨rootShift (F602*1) 0x1584e3115bc5e84ad07d 2330 5, 5637, 200504, 6698, 238243⟩), (43,⟨rootShift (F602*43) 0x1a40c773f334d1837eed 2333 5, 189635, 300758, 163537, 259367⟩), (7,⟨rootShift (F602*7) 0x104453bedfd9017336da 2331 5, 82775, 308023, 79762, 296811⟩), (301,⟨rootShift (F602*301) 0x13d86e74e780d5d29c19 2334 5, 21383, 189282, 31936, 282697⟩), (2,⟨rootShift (F602*2) 0x1e6ebe20a8580ae4fd1d 2331 5, 5682, 14135, 140873, 350447⟩), (86,⟨rootShift (F602*86) 0x12904ef8ea9ec16573c9 2333 5, 101523, 346522, 22423, 76535⟩), (14,⟨rootShift (F602*14) 0x17013f76d876c408e225 2332 5, 26736, 151055, 45215, 255459⟩), (602,⟨rootShift (F602*602) 0x1c10d0a9b3aede49eb0b 2335 5, 90207, 244412, 66923, 181325⟩)]
private theorem check602 : (certs602.all fun (r,w) => w.check (F602*r) S602) = true := by decide +kernel
private theorem sBound602 : T602 < (S602+1)^2 := by decide +kernel
private theorem matches602 : (certs602.map Prod.fst) = cores (exps602.map Prod.fst) := by decide +kernel
private theorem T_eq_602 : divProd 602 = T602 := by decide +kernel
private theorem fact_602_checked : F602*T602 = factorial 602 := by
  change F602*T602 = factFrom 1 0 (600+2)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_602 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 602) : factorial 602/Q+1 ≠ y^2 := by
  rw [T_eq_602] at hd
  exact exclude exps602 certs602 fact_602_checked (by decide +kernel) (by decide +kernel)
    sBound602 matches602 check602 hQ hd
private noncomputable def F603 : Nat := 0x30c041ca5c43ae8c1b513ebf336557dd8a48ed270173c543c926ec6e887fada174d8974046354b8b6d185aba5169f650ba9685eba825b65070b4e040a0bc6a5bf9f3b08be2eef7b3774b59193046ef9bb1a1c638f257756d10c1d893ce801a33dafb3d68cf0abdfac73dceeb6d550451d971d841c193e23da3ef1e771d258c5039ad19065d0feabb6b05bea21558c3c062ec8705bedbf9362be41561ca9530ac75e7336fbb0cc322d010e8da9b1b9e110e42003123428f34ced0d49a34ef50a4438ce035731e1864642b1939cd004ee2e47317902e9a6c3b2458e4960509e259538f5d3a0763c1f2ed575fd99657e73b1823499d1cf779513983fb622faa1b7df17014f6af6a4af6575e24e5e53c763c91e202929222991a8165d8e17b94aab56bab575608d9975c99d3fa8c677a9adcb369ac0debda49ffca870525fef89464711949fff311613cd732f0df14632f85768c291052e32fdc7e94c5bdef3c8e42358348651250c03533a2c445f3e14b2249b8e84a012dcb543e561631e9300adc7e8a45712bb6a97086e69fa111aa15487832da3304fbcd137c264776cb3e961e75aca5b41d0f676553a5861a8047383d705ea74fc094667148dcf7a0b6a3688ecf849ae7139274a6191c57efc72818953fc793140b07422017fd50e9da28211b6c25ce1c26e2056ff473326c5728da42bdaa585895f2187fa11a4db035f8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T603 : Nat := 219256227
private noncomputable def S603 : Nat := 14807
private noncomputable def exps603 : List (Nat × Nat) := [(3, 6), (67, 3)]
private noncomputable def certs603 : List (Nat × Gap) := [(1,⟨rootShift (F603*1) 0x24aa2a0b540594006045 2339 5, 12513, 14272, 2440, 2783⟩), (67,⟨rootShift (F603*67) 0x23d59ea83573a31d7b14 2342 5, 569, 575, 14320, 14471⟩), (3,⟨rootShift (F603*3) 0x2a56357a334dd82ac1ac 2340 5, 6228, 7133, 7625, 8733⟩), (201,⟨rootShift (F603*201) 0x2960c89e8863418660b4 2343 5, 1513, 7572, 2810, 14063⟩)]
private theorem check603 : (certs603.all fun (r,w) => w.check (F603*r) S603) = true := by decide +kernel
private theorem sBound603 : T603 < (S603+1)^2 := by decide +kernel
private theorem matches603 : (certs603.map Prod.fst) = cores (exps603.map Prod.fst) := by decide +kernel
private theorem T_eq_603 : divProd 603 = T603 := by decide +kernel
private theorem fact_603_checked : F603*T603 = factorial 603 := by
  change F603*T603 = factFrom 1 0 (600+3)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_603 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 603) : factorial 603/Q+1 ≠ y^2 := by
  rw [T_eq_603] at hd
  exact exclude exps603 certs603 fact_603_checked (by decide +kernel) (by decide +kernel)
    sBound603 matches603 check603 hQ hd
private noncomputable def F604 : Nat := 0x727398684043873557b8896f8e6e1d725b8dded433a2407109c26b69440f111198602cde666eccf5eb95c958120dbb36c976c90012f43b45f87d84a59c2ae903f8cf6e18f1b69c9af31b7e2a69037e95d7304dd753cb55a9ba39349a3a4c149941db6140b160905448f136b1f3d34bdf3157b14d276f45707210853a08f8ca26a8e9b2b95abaedd841a5ebb36bafd3fe062a433cbb70834aaf86127363689df5eb714d2f78860f6d564b6ba4033982b6927f153582cd65c77a7b998074e89664d409c59d0e698549cbef9560d65f2b358ca83cde3ff302136526cdec6ab28f3f1a68658c61e4cd482cd5b9c342747f5d5f11368f2557846f99f8a6ff6f3613141317b80853cc395bb6e017fda22d37048bd78e6290d77895fecbe8c8fcdc4abbb556b5a1752c25c68e40ecf6948ee224cc449d4c42958262d6e1ea90efcfca76a413ef2f2b5325689bb2027dcffc63dc82cf87923a4e0f2e488e5d11ec1caf1579150acc62b5fa90f0021a3daac026a5f4fd37514845d256409acefa9a09fdcbbe3ce04f6f9d9949c6974bb674321cf5b8d9046d8a21c0fbe887de84172fa7800ba8566b24e4416e483263d4ca66aa0ccc448af620512f273bc82368a7cf309ef7f6ff432f2fd39b9dca706ee2e0145d01cf739eb10b21567a7db20d170e26fa60616f2ee028360bc681c5b1208226cee62765a5d222a5dfc9bbc0fd5e07d6ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T604 : Nat := 220348864
private noncomputable def S604 : Nat := 14844
private noncomputable def exps604 : List (Nat × Nat) := [(2, 6), (151, 3)]
private noncomputable def certs604 : List (Nat × Gap) := [(1,⟨rootShift (F604*1) 0x2fdbc704076c29cda711 2344 5, 8641, 13310, 1934, 2979⟩), (151,⟨rootShift (F604*151) 0x3e50916de1624a5bfc25 2348 5, 6005, 10863, 3047, 5512⟩), (2,⟨rootShift (F604*2) 0x21d7509c4ab7680c4d12 2344 5, 139, 889, 2315, 14806⟩), (302,⟨rootShift (F604*302) 0x2c102b4816fcc9ba1385 2348 5, 161, 661, 3561, 14620⟩)]
private theorem check604 : (certs604.all fun (r,w) => w.check (F604*r) S604) = true := by decide +kernel
private theorem sBound604 : T604 < (S604+1)^2 := by decide +kernel
private theorem matches604 : (certs604.map Prod.fst) = cores (exps604.map Prod.fst) := by decide +kernel
private theorem T_eq_604 : divProd 604 = T604 := by decide +kernel
private theorem fact_604_checked : F604*T604 = factorial 604 := by
  change F604*T604 = factFrom 1 0 (600+4)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_604 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 604) : factorial 604/Q+1 ≠ y^2 := by
  rw [T_eq_604] at hd
  exact exclude exps604 certs604 fact_604_checked (by decide +kernel) (by decide +kernel)
    sBound604 matches604 check604 hQ hd
private noncomputable def F605 : Nat := 0x10d24659a3247fdefe6abbd4ec5c9d615a48b5f3d44f848c889e5b65bf6a9e84926822f9b1ebbe38aadcd77100cdfba7e485e1fe5da98ef15927b114fed22ca68b9f9c76608a124de166996b8089a5aa03c0d1ebf18a07a430be25ab30e1622c94d6d17399cae133a053351aef7ed7b28576812fe68ed275542c36b4cb2d5aae5635be634b139a692b1f043621d4b9a9f24d0bdfad6b553a9a094bc2458e074822ff5e240ea1b3a292664b9ab4672cb9a73604a2de5e41b0402ef175dc07cc2e3795ce34cf7636ceb26c0f59dbdbaa830d35f8c3152cca33f4bd00b984ae846fb08cec27ab719d4dad202c43860ce6bd8d06fb5bd5a77e088fa1f55d6fcbe58b868af6bc073d2f748342e9e75480adce8bc51acf2a62768ce56d586f55c36ecd0c6b8f991ee580c5f0d4fc35dd4676de3144ad12dcd72580af46891a251fdddffd3bc2336ba8ec05e29a2518e21706a483816ee7c0175c85d23fc5481993e7b30c587cf82e959386656c5433aa32796b88871935177b976b52bdd0460fa083bf3be4392e1fe598f68b1a22ae1096315ed52a5f52d508bf617e400f2fefc0250b0e8c53c782cd060f90274c7fbd1a6b8bc519b98e1b8aea9a555ebd9924e7a4300265eea96846498041b4580669de7341f4e4d3d9723301a73dcd2bb804ca8756e9d6aa2bea2bd9ad30720c4962fe06d9d92455bbcd2fd5400054aa3e50c8fda15800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T605 : Nat := 221445125
private noncomputable def S605 : Nat := 14881
private noncomputable def exps605 : List (Nat × Nat) := [(5, 3), (11, 6)]
private noncomputable def certs605 : List (Nat × Gap) := [(1,⟨rootShift (F605*1) 0x3e6afac857293c12638e 2349 5, 9438, 11201, 5075, 6023⟩), (11,⟨rootShift (F605*11) 0x25a3aff046e04a699ed8 2350 5, 2272, 4327, 5591, 10648⟩), (5,⟨rootShift (F605*5) 0x37d408aacaa3286d94ee 2350 5, 1627, 9566, 2482, 14593⟩), (55,⟨rootShift (F605*55) 0x21aa6bb24cc622a3d464 2351 5, 170, 1719, 1369, 13843⟩)]
private theorem check605 : (certs605.all fun (r,w) => w.check (F605*r) S605) = true := by decide +kernel
private theorem sBound605 : T605 < (S605+1)^2 := by decide +kernel
private theorem matches605 : (certs605.map Prod.fst) = cores (exps605.map Prod.fst) := by decide +kernel
private theorem T_eq_605 : divProd 605 = T605 := by decide +kernel
private theorem fact_605_checked : F605*T605 = factorial 605 := by
  change F605*T605 = factFrom 1 0 (600+5)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_605 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 605) : factorial 605/Q+1 ≠ y^2 := by
  rw [T_eq_605] at hd
  exact exclude exps605 certs605 fact_605_checked (by decide +kernel) (by decide +kernel)
    sBound605 matches605 check605 hQ hd
private noncomputable def F606 : Nat := 0x10bcfde4cab3207180f1774ea67e58a71d632fb267035b6f6fb5e127e3ec79f7924486f6b607f88b8acd1417d3b12f1882486f81efdc2e97c685d99d0d4b9d235bf412e2768d7bd90872b16e8a132ecb9e85e21169828260e0ae78f87b9c6a96d6b3fbc14fcb5e0bcdc0b6b0aec73f82a236e7c89a8f33bba395071b736ba9080ba787bc4d772297524d5a4545b4dbca90a1336dd89a5b7673c5ced80bd9785c802ac1c022f2cdab3c9ca61ac8914c890477b1f2613ef1c222f7e096c8ae8594b129c66d34b39555727fb957a2093eb21ca5765e535e271863587ab0abe55a7780222fbc9867941a9fcbde4dd9b8b1045555fbbe586f7871c60f0e8498844af482969a19cbedbf38f795c470d68412eec7c5d51ff7bb68b23dbe71bb9a6eefec1564196ebc2cb3089ab57d3d2baccb795d57250346369f6c518e1b375693aacdfad6a58b28a23e2c3c48dcaeb1e827c88a74513ecfcd944eae1dc64a208c1204751730b0b4ebcbc73835b96fb7e6c50e481eef51af625bf742f55eaad87dff9bbeda86dde493555d57252f55a572bf6502575e75e309c7021dc36d0fe1f8faba220c5b80dd6bfc4bd2c70ec22b470a43c0f25480b7d237efff05763c69d9823b6ae45fd02f825583185f71ec88857c2b8b81706cfffe9d2b09772351ea5ac7f8564186f49fb485ead4d32152e2a3d0a02474024a8163bf86d27ec92eadee0a6f3900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T606 : Nat := 134862279696
private noncomputable def S606 : Nat := 367236
private noncomputable def exps606 : List (Nat × Nat) := [(2, 4), (3, 4), (101, 4)]
private noncomputable def certs606 : List (Nat × Gap) := [(1,⟨rootShift (F606*1) 0x3e929d009c7142ee4995 2349 5, 33265, 239323, 38012, 273475⟩), (101,⟨rootShift (F606*101) 0x31cf4af2d4220da2df3b 2352 5, 12948, 46099, 92899, 330750⟩), (3,⟨rootShift (F606*3) 0x242059c72bc4af2f9caf 2349 5, 155506, 261983, 142521, 240107⟩), (303,⟨rootShift (F606*303) 0x3983ecb4282d0d97d87c 2353 5, 246319, 327078, 30409, 40379⟩), (2,⟨rootShift (F606*2) 0x2c3edebdc1ee58219057 2349 5, 153920, 231099, 180979, 271726⟩), (202,⟨rootShift (F606*202) 0x2338868cbcd5b720dc96 2352 5, 95427, 124810, 239800, 313637⟩), (6,⟨rootShift (F606*6) 0x3317249a87f713716b55 2350 5, 156704, 280901, 137677, 246794⟩), (606,⟨rootShift (F606*606) 0x28ab630efa52ed8f1b36 2353 5, 1879, 30050, 21340, 341281⟩)]
private theorem check606 : (certs606.all fun (r,w) => w.check (F606*r) S606) = true := by decide +kernel
private theorem sBound606 : T606 < (S606+1)^2 := by decide +kernel
private theorem matches606 : (certs606.map Prod.fst) = cores (exps606.map Prod.fst) := by decide +kernel
private theorem T_eq_606 : divProd 606 = T606 := by decide +kernel
private theorem fact_606_checked : F606*T606 = factorial 606 := by
  change F606*T606 = factFrom 1 0 (600+6)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_606 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 606) : factorial 606/Q+1 ≠ y^2 := by
  rw [T_eq_606] at hd
  exact exclude exps606 certs606 fact_606_checked (by decide +kernel) (by decide +kernel)
    sBound606 matches606 check606 hQ hd
private noncomputable def F607 : Nat := 0x20d950c2ba2bac3ad0fc9722749ec444a79642cce13f16286d876d840cb1471b70d5cbf313f7010e64a60982c3925e5d14cadad2639c7bed52e256daa01769559a3f98d5b4bc0cb2db97c693e6991bf040355cf409226608f177bcad23567de4c987d622564229b37cd4eb48bd5ee5a19ba4beb6df34f14cd0aa480f3c05e320de43a4051f5123ab8dd8e2292f583dd78934978211fffe8170a6238b3a8e0fb7b69e6d1211e715fe7aeef185669787729029a98315b0f0ee3a0e9da36cd276846b523afe12a8098d9a6b1332123c56e8c7d5f111cdea1dc4aa76dfb8b9c38a7d99a8af2a03af59f387a87465c36c300201598d03ad2559129e4aaf4b7ec48ccf86e9708f44f46c400ec64586f3755ab78f816f801c1c6b5fb610ded98b92a915740ff57ceb1ea61ae3eff00c9db055939ef2a6a71eb4bfc2852d86e151b83baf0c89a2dff01595fd020544b02d8cf1dfc8db034f1e38fb5b4784d10f29043c770767c8ceacbc0180d15d3a7b5ffc1fe0c4f44e1b3bc8ff880b61247a635a7e7f56072509675da579f381d996a4ba2b2bad4db14eceac200bd94911d84678f1226a80272857f14e931763ce3cc7f98ba80e7c85dd9db3eb39ecc1754a1ac57c90aa8d90de7457c652513e399065f49e1fd1a80a8b740430510e060e337adcff21eb665670ab96071036542d3dd3194d1df620b4947a733fb1823c55caccf4706a00be42a679000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T607 : Nat := 607
private noncomputable def S607 : Nat := 24
private noncomputable def exps607 : List (Nat × Nat) := [(607, 1)]
private noncomputable def certs607 : List (Nat × Gap) := [(1,⟨rootShift (F607*1) 0x2caa9041b5004e78cdaa 2367 5, 8, 19, 3, 7⟩), (607,⟨rootShift (F607*607) 0x740755dcc2a6fdaa452f 2372 5, 1, 5, 5, 24⟩)]
private theorem check607 : (certs607.all fun (r,w) => w.check (F607*r) S607) = true := by decide +kernel
private theorem sBound607 : T607 < (S607+1)^2 := by decide +kernel
private theorem matches607 : (certs607.map Prod.fst) = cores (exps607.map Prod.fst) := by decide +kernel
private theorem T_eq_607 : divProd 607 = T607 := by decide +kernel
private theorem fact_607_checked : F607*T607 = factorial 607 := by
  change F607*T607 = factFrom 1 0 (600+7)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_607 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 607) : factorial 607/Q+1 ≠ y^2 := by
  rw [T_eq_607] at hd
  exact exclude exps607 certs607 fact_607_checked (by decide +kernel) (by decide +kernel)
    sBound607 matches607 check607 hQ hd
private noncomputable def F608 : Nat := 0x107deeb72a99a0d74ea8e9ad6e34ee157ddd1f9c07e8abca0e2e238e03e14a22259f38da7ea9fbe97396a9ecc870033176b2053edfa839bef52e3ecb1479b18045e93d2b44a87226d30978258f411b3504f39c77153aeaa4447b7b9f8512051732dd3acfa4196293cb5c561fcb6dd6a89c53bf68dc41495f26626f3fadc2bb3ee68dc8509d75253d567cd56bd089e7e302cf9cd6d91221fb9083ef0d60b8635bc291805715b99d286afe1b3b52d51cad982b64afd50dc0ad23c8a6df9c5da6f36e5f8c480a0847b411eb34d199b3b38563616f3a0f9c0652491a9edaf4c9c4fb20bdaccf879ca17680d3bc776c9dd2b8d9c26d2e3e7f869f7807861e4737c93f7e4ae7b076993bcc73a8b9f4f7b7161fbd1567ecd57fa94c9abf165132670fa005c9b822425ac92f85830dc45c060e0526000c78a9af1e309e957100c78a8bd3e68555085373b5685b9489d23475e2632ad37c54fecf5b40c19b1f2de819880da311560fd9a1c7dd98c8c5ca71175e5235290840fd97abbc85f80c9978124440fe6188a7cc3fe4366ec3718df1825c43146002b45bc4a1a6eb89e8d9d8d21d31f34c57131f6537581a7542ca0467805f000d0cb36300e5de4ba3e31f28b9c3b626d0cfcf7051e86729c4d3e3675ec1ca2fab54702d157ba7f882c646e5e710334cc0b10d344f39192fc61ebcf2ae9853cf7a85efe42e329c0d8a4b62cf37472b7d81246800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T608 : Nat := 50515130076626944
private noncomputable def S608 : Nat := 224755712
private noncomputable def exps608 : List (Nat × Nat) := [(2, 30), (19, 6)]
private noncomputable def certs608 : List (Nat × Gap) := [(1,⟨rootShift (F608*1) 0x3f09cc40f1f32b99696f 2349 5, 48299891, 85043873, 117875667, 207549190⟩), (19,⟨rootShift (F608*19) 0x39d90f1820d4f61a26f8 2351 5, 96149327, 143215719, 146582996, 218337349⟩), (2,⟨rootShift (F608*2) 0x2c93257435715724e24c 2349 5, 170699006, 220752325, 45202209, 58456654⟩), (38,⟨rootShift (F608*38) 0x28e79605139f5eed46e3 2351 5, 32931799, 208588423, 12443765, 78818206⟩)]
private theorem check608 : (certs608.all fun (r,w) => w.check (F608*r) S608) = true := by decide +kernel
private theorem sBound608 : T608 < (S608+1)^2 := by decide +kernel
private theorem matches608 : (certs608.map Prod.fst) = cores (exps608.map Prod.fst) := by decide +kernel
private theorem T_eq_608 : divProd 608 = T608 := by decide +kernel
private theorem fact_608_checked : F608*T608 = factorial 608 := by
  change F608*T608 = factFrom 1 0 (600+8)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_608 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 608) : factorial 608/Q+1 ≠ y^2 := by
  rw [T_eq_608] at hd
  exact exclude exps608 certs608 fact_608_checked (by decide +kernel) (by decide +kernel)
    sBound608 matches608 check608 hQ hd
theorem band_599_609 {n Q y : Nat} (lo : 599 ≤ n) (hi : n < 609) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn599 : n=599
  · subst n; exact exclude_599 hQ hd
  by_cases hn600 : n=600
  · subst n; exact exclude_600 hQ hd
  by_cases hn601 : n=601
  · subst n; exact exclude_601 hQ hd
  by_cases hn602 : n=602
  · subst n; exact exclude_602 hQ hd
  by_cases hn603 : n=603
  · subst n; exact exclude_603 hQ hd
  by_cases hn604 : n=604
  · subst n; exact exclude_604 hQ hd
  by_cases hn605 : n=605
  · subst n; exact exclude_605 hQ hd
  by_cases hn606 : n=606
  · subst n; exact exclude_606 hQ hd
  by_cases hn607 : n=607
  · subst n; exact exclude_607 hQ hd
  by_cases hn608 : n=608
  · subst n; exact exclude_608 hQ hd
  omega

theorem band_489_609 {n Q y : Nat} (lo : 489 ≤ n) (hi : n < 609) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop499 : n<499
  · exact band_489_499 (by omega) stop499 hQ hd
  by_cases stop509 : n<509
  · exact band_499_509 (by omega) stop509 hQ hd
  by_cases stop519 : n<519
  · exact band_509_519 (by omega) stop519 hQ hd
  by_cases stop529 : n<529
  · exact band_519_529 (by omega) stop529 hQ hd
  by_cases stop539 : n<539
  · exact band_529_539 (by omega) stop539 hQ hd
  by_cases stop549 : n<549
  · exact band_539_549 (by omega) stop549 hQ hd
  by_cases stop559 : n<559
  · exact band_549_559 (by omega) stop559 hQ hd
  by_cases stop569 : n<569
  · exact band_559_569 (by omega) stop569 hQ hd
  by_cases stop579 : n<579
  · exact band_569_579 (by omega) stop579 hQ hd
  by_cases stop589 : n<589
  · exact band_579_589 (by omega) stop589 hQ hd
  by_cases stop599 : n<599
  · exact band_589_599 (by omega) stop599 hQ hd
  exact band_599_609 (by omega) hi hQ hd
end KihelFarey
