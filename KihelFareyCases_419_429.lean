module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F419 : Nat := 0x4f4d97ff5703f63a001ac714cdf41e7d4dd9e1772071f7d8a48c7ae38f7b9fceb1b5f1c382ed9b816ad1596567ea69ef4cc230230547a18c79d9b41a8f1545462ed78c7ccde6bbbf4e47fa5d656f288bf87e84ccc8ff7548addefe61933cba0cc0a06e8a2f2e1e32b9cf67a09c5f694c384955f9f77c02014569607ec84dcb2a334f9d421a9847c773ac2a70a4142718bc13c12184069a090990e4316493bbf778ab1e8cb6887190fb91bb5029c46b9d3d9cad0e4046b0ec65c145ca093a5094b39647bc422d64ed460708140c7d58964d119b6709ae450db53f7cd986ad25074a174fab5298db3a6cb87f4f3f43f9330993eefc88c6f9898077f018938fc902f6103bf3e96f89ab6715099fc862e790127b941a465296e8559c8ec532af6f845647042cc5be894e6b27974eccfe49edf4d7f51db86fcc6161935826c9a0fb092a0e7c1428c4a987040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T419 : Nat := 419
private def S419 : Nat := 20
private def exps419 : List (Nat × Nat) := [(419, 1)]
private def certs419 : List (Nat × Gap) := [(1,⟨rootFrom (F419*1) (2390479163 <<< 1490) 16, 0, 1, 1, 20⟩), (419,⟨rootFrom (F419*419) (3058243006 <<< 1494) 16, 1, 9, 2, 17⟩)]
private theorem check419 : (certs419.all fun (r,w) => w.check (F419*r) S419) = true := by decide +kernel
private theorem sBound419 : T419 < (S419+1)^2 := by decide +kernel
private theorem matches419 : (certs419.map Prod.fst) = cores (exps419.map Prod.fst) := by decide +kernel
private theorem T_eq_419 : divProd 419 = T419 := by decide +kernel
private theorem fact_419_checked : F419*T419 = factorial 419 := by
  change F419*T419 = factFrom 1 0 (400+19)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_419 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 419) : factorial 419/Q+1 ≠ y^2 := by
  rw [T_eq_419] at hd
  exact exclude exps419 certs419 fact_419_checked (by decide +kernel) (by decide +kernel)
    sBound419 matches419 check419 hQ hd
#print axioms exclude_419
private def F420 : Nat := 0x8f59ee560f60717711675b64a4b4b18bd91eeb6f72763de7501157e66caf90440c778a13e018b884bd86f5a7c6cb8d6600d4e7d147cedda48f742d4b7e76861e8bf70e6271e881ab3cd1b679141e4d4210f065c41ea50b188f0f79254bbd8c6d429d1b7afa312d744de40b35fa5de13a7bd8b4b52b415c10b80195e80b5b15b96281a9f20a88f9740bbb95fed8cd5e6b3601e5c5013d24aaca7516f50d96fc88b43c7b8d73a0a168e9a60debf78ee7b12647833e29443ab04e3ea0b784bbf2d91923d34b71680efe1bd361bf6779085ab23724092e7c1f4ac7eb5af9b679c5c5bd56bd4e2c96b39adb899971710fd4e012df3534d69508327f4cd5f0faaa268e4332026c99d3756ca335fc0535d3da49fd63a62660970679c9528906d0ed2720e162e2db455540b8b16c325720c2603ae0c7c1ff5cc4a54abcc8bbb0d56bb81fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T420 : Nat := 30129469486639681536000000000000
private def S420 : Nat := 5489031744000000
private def exps420 : List (Nat × Nat) := [(2, 24), (3, 12), (5, 12), (7, 12)]
private def certs420 : List (Nat × Gap) := [(1,⟨rootFrom (F420*1) (3213961617 <<< 1446) 16, 1911325390474097, 4412431432212774, 531794196339708, 1227684955734103⟩), (7,⟨rootFrom (F420*7) (4251671581 <<< 1447) 16, 1517412019032043, 2812096912844696, 2824619570038429, 5234638893879781⟩), (5,⟨rootFrom (F420*5) (3593318327 <<< 1447) 16, 4910830651197109, 4926835760026949, 3027662816912350, 3037530408838561⟩), (35,⟨rootFrom (F420*35) (2376756669 <<< 1449) 16, 703388925318844, 1157517430840787, 2633072621950211, 4333061478321474⟩), (3,⟨rootFrom (F420*3) (2783372407 <<< 1447) 16, 3269648184233537, 5307165025275565, 343597255560985, 557713623834852⟩), (21,⟨rootFrom (F420*21) (3682055598 <<< 1448) 16, 289155286972037, 2020990918816778, 566356790936715, 3958433350049737⟩), (15,⟨rootFrom (F420*15) (3111904955 <<< 1448) 16, 4438199783008391, 4586296652282495, 1545279666867575, 1596843609908664⟩), (105,⟨rootFrom (F420*105) (4116663307 <<< 1449) 16, 3900082003027225, 5175525457961158, 722590445627297, 958899131895373⟩), (2,⟨rootFrom (F420*2) (2272614054 <<< 1447) 16, 1552273669575663, 3087501982697537, 1408409717029013, 2801353832772460⟩), (14,⟨rootFrom (F420*14) (3006385807 <<< 1448) 16, 1050647571749713, 2392334447193039, 2199161154642143, 5007510726377552⟩), (10,⟨rootFrom (F420*10) (2540859756 <<< 1448) 16, 1862545319551287, 4346273115519179, 1173266459766992, 2737832157906441⟩), (70,⟨rootFrom (F420*70) (3361241515 <<< 1449) 16, 1394148908686583, 5069786643466499, 1282853313815008, 4665063075674777⟩), (6,⟨rootFrom (F420*6) (3936283007 <<< 1447) 16, 2562535772486687, 4949293968044928, 2483813182055501, 4797248776655521⟩), (42,⟨rootFrom (F420*42) (2603606482 <<< 1449) 16, 235418697177171, 1609095912069911, 648326279611256, 4431335228335165⟩), (30,⟨rootFrom (F420*30) (2200449096 <<< 1449) 16, 1917524051802799, 2191282403960867, 4554682147025633, 5204938543028190⟩), (210,⟨rootFrom (F420*210) (2910920540 <<< 1450) 16, 269077703995332, 504785887286965, 2697336420472381, 5060164176007752⟩)]
private theorem check420 : (certs420.all fun (r,w) => w.check (F420*r) S420) = true := by decide +kernel
private theorem sBound420 : T420 < (S420+1)^2 := by decide +kernel
private theorem matches420 : (certs420.map Prod.fst) = cores (exps420.map Prod.fst) := by decide +kernel
private theorem T_eq_420 : divProd 420 = T420 := by decide +kernel
private theorem fact_420_checked : F420*T420 = factorial 420 := by
  change F420*T420 = factFrom 1 0 (400+20)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_420 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 420) : factorial 420/Q+1 ≠ y^2 := by
  rw [T_eq_420] at hd
  exact exclude exps420 certs420 fact_420_checked (by decide +kernel) (by decide +kernel)
    sBound420 matches420 check420 hQ hd
#print axioms exclude_420
private def F421 : Nat := 0xd4f2afa25a3c577186bfe78cd17900cf20c88bf9ce538832f0fa690c860d4a031a1a3c8daad6e08de840df38d8a5e92ddff1811a49f174c02242a22b412e71e0915034f231350f2d97c82f3e429c18b4bae85bc195ca57838542c6bb2b4a14e6b64fcc5376e8aa7ede09fa97bb6603d3f7348caa149a31b241cf1268f1054507f5804c9abd41e0de878fd2862fd74d6bdf285b9e6b716a273c7bdd80d1bee3c0693a1f2c81352a53fc46372725e7bba85ead72824080d29d08cc97d29fff62d90cac0de87903bcff530669a535f9a59cb83ac3771272c0d4eb2dd6d46c2f776a2ee7d0a25eef0cce4668fb7b60361a6d183c08c08597ab9945c40feb3e5d1d17bf955fbcda58cd810df0f1b3da29f52552616e94fdcd4dd127c3412f6e362e472f5cfa29e98dbedb5ea473c04d5ce3acc472d5e62a7dd4a38def93b9477411977fba9d1671e8f5e8d8b1b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T421 : Nat := 421
private def S421 : Nat := 20
private def exps421 : List (Nat × Nat) := [(421, 1)]
private def certs421 : List (Nat × Gap) := [(1,⟨rootFrom (F421*1) (3917208189 <<< 1498) 16, 4, 11, 7, 19⟩), (421,⟨rootFrom (F421*421) (2511699756 <<< 1503) 16, 13, 14, 14, 15⟩)]
private theorem check421 : (certs421.all fun (r,w) => w.check (F421*r) S421) = true := by decide +kernel
private theorem sBound421 : T421 < (S421+1)^2 := by decide +kernel
private theorem matches421 : (certs421.map Prod.fst) = cores (exps421.map Prod.fst) := by decide +kernel
private theorem T_eq_421 : divProd 421 = T421 := by decide +kernel
private theorem fact_421_checked : F421*T421 = factorial 421 := by
  change F421*T421 = factFrom 1 0 (400+21)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_421 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 421) : factorial 421/Q+1 ≠ y^2 := by
  rw [T_eq_421] at hd
  exact exclude exps421 certs421 fact_421_checked (by decide +kernel) (by decide +kernel)
    sBound421 matches421 check421 hQ hd
#print axioms exclude_421
private def F422 : Nat := 0xd471811d1d5bbe5d3d07085dc60e8e2734b98326b62db90380c94941456e51b915cb4fd27cefd8be1a0dc2c9b285f9017b516312571d2b122e4fd250c3741909e4af422aa459f034286877ed6e212fb316ac5b89ec2f2ba0ef1b2fd0907eaeefdf218139c9bc6fdac675efafa34bb01a708d99ad51378dc97e5101fcb6366504e82e19773011cc51434c25226178c38820c0871456901594566d033242152fa5deaa3626f085b8c9793ffb926e0144eb4eae3fe30142a40293b2a12b4d1db8262f3862cdd6264ebfa11590383b4e974462dd33d608177c6e7fda9f1dedbfbbae7b3afb3601497a938c9ce7794378b472e70a25d98b579d3d4eb337eb4af48d40562e7fa99986b253404244d86e45c36d6c454bbde3b8cc6b5a04ea4830ae2a8751d4439494ad8fb1994300375a8686ed4496f62687d008e9895a623c7ad91a0b01da52b4b939174c63b4e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T422 : Nat := 178084
private def S422 : Nat := 422
private def exps422 : List (Nat × Nat) := [(2, 2), (211, 2)]
private def certs422 : List (Nat × Gap) := [(1,⟨rootFrom (F422*1) (3912564194 <<< 1498) 16, 74, 81, 349, 382⟩), (211,⟨rootFrom (F422*211) (3552079859 <<< 1502) 16, 1, 215, 1, 214⟩), (2,⟨rootFrom (F422*2) (2766600674 <<< 1499) 16, 19, 173, 29, 264⟩), (422,⟨rootFrom (F422*422) (2511699756 <<< 1503) 16, 384, 413, 53, 57⟩)]
private theorem check422 : (certs422.all fun (r,w) => w.check (F422*r) S422) = true := by decide +kernel
private theorem sBound422 : T422 < (S422+1)^2 := by decide +kernel
private theorem matches422 : (certs422.map Prod.fst) = cores (exps422.map Prod.fst) := by decide +kernel
private theorem T_eq_422 : divProd 422 = T422 := by decide +kernel
private theorem fact_422_checked : F422*T422 = factorial 422 := by
  change F422*T422 = factFrom 1 0 (400+22)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_422 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 422) : factorial 422/Q+1 ≠ y^2 := by
  rw [T_eq_422] at hd
  exact exclude exps422 certs422 fact_422_checked (by decide +kernel) (by decide +kernel)
    sBound422 matches422 check422 hQ hd
#print axioms exclude_422
private def F423 : Nat := 0xd370aa9b8f5ef51101fafbf19b9f80668e903654b5c82519b687044c5139673e37713ad0082308d60d927025b2c135e5279d376ac2a83fe64068cc15f4e29be19d4335c7b618957cf991712dcbe92524993e6aca49660ee29a5f9963ec7f36665a40872b10edfbb9cf3a666e606ee02a628338fd8d81b32230593e735de0d59daf52d49bc73a275ec98bc5b06baae3832be0f4bbe9acfa83ecbb953e58b8f7db81e044313910489ecd4b3a5e883cc247e9dda2a16a520567c8f523a6f72ab111378bc01bf7e69ffd1823947c10399c86ada241e6c716905d155e5f6d6c6b6030ea18d367fcc5720d78832769c5c9fb9fc8c640c71a1f0108dfefeb01f81162f1551621f054101966d16b1171ca6a89e275aca3643560f276267c40a117bfb15b323e1fe57606b8d5e56833dd5fa8c4ce9991ae25e7afed3d6404d8673537616df8de1dd0e3c045fc1f46a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T423 : Nat := 75686967
private def S423 : Nat := 8699
private def exps423 : List (Nat × Nat) := [(3, 6), (47, 3)]
private def certs423 : List (Nat × Gap) := [(1,⟨rootFrom (F423*1) (3903314634 <<< 1498) 16, 1386, 2075, 5717, 8559⟩), (47,⟨rootFrom (F423*47) (3344972116 <<< 1501) 16, 609, 3488, 1229, 7039⟩), (3,⟨rootFrom (F423*3) (3380369632 <<< 1499) 16, 1525, 7221, 1106, 5237⟩), (141,⟨rootFrom (F423*141) (2896830827 <<< 1502) 16, 3779, 4538, 5905, 7091⟩)]
private theorem check423 : (certs423.all fun (r,w) => w.check (F423*r) S423) = true := by decide +kernel
private theorem sBound423 : T423 < (S423+1)^2 := by decide +kernel
private theorem matches423 : (certs423.map Prod.fst) = cores (exps423.map Prod.fst) := by decide +kernel
private theorem T_eq_423 : divProd 423 = T423 := by decide +kernel
private theorem fact_423_checked : F423*T423 = factorial 423 := by
  change F423*T423 = factFrom 1 0 (400+23)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_423 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 423) : factorial 423/Q+1 ≠ y^2 := by
  rw [T_eq_423] at hd
  exact exclude exps423 certs423 fact_423_checked (by decide +kernel) (by decide +kernel)
    sBound423 matches423 check423 hQ hd
#print axioms exclude_423
private def F424 : Nat := 0xd1f2954921407294f43ebc0c9ed3d7027136b81d2c279594169750e34e5a260a8a1d15fe8322ae2c28fe771797e5c4cf066e677c1f01abd05a3ec01de13dbbbac46dbdf2dc41460dcb65b72483fb293ef2209aa7a97af9e5a61925e82b76aca2cef22f03371d63ca05c4293d71f8eb3d1d3a334b3789e932979b406948c8dcfd8ff01af440a5a329e1e0bdc45e360d853b34ad2803cb948d124ccd915d8044b132e4d7034b5dcdb926720f1be640bfa26759a969da3031d3cdcde769c8440aa7613de959b2dc9d440292d20fce75117fb1b4edd7a6e7b60fbefc7d10b0c184b4e2c05bfa104e8d2a20ae5cd0d1914d0545c0c5096b34cf3fbbca05dd3fd6ac21f4664344919157dc0ab8467f858625449f1a4f008212e750fa2f2f35d9777aa5b3d58b2a0a57c12f77dbdc76aab21f061913e120aaa674a944872fe4bd1950de24cbc968e09f81f881b92af000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T424 : Nat := 32319410176
private def S424 : Nat := 179776
private def exps424 : List (Nat × Nat) := [(2, 12), (53, 4)]
private def certs424 : List (Nat × Gap) := [(1,⟨rootFrom (F424*1) (3889513883 <<< 1498) 16, 42305, 120218, 54042, 153571⟩), (53,⟨rootFrom (F424*53) (3539511060 <<< 1501) 16, 108399, 147589, 65446, 89107⟩), (2,⟨rootFrom (F424*2) (2750301642 <<< 1499) 16, 12947, 16584, 137387, 175981⟩), (106,⟨rootFrom (F424*106) (2502812273 <<< 1502) 16, 3850, 132901, 2001, 69074⟩)]
private theorem check424 : (certs424.all fun (r,w) => w.check (F424*r) S424) = true := by decide +kernel
private theorem sBound424 : T424 < (S424+1)^2 := by decide +kernel
private theorem matches424 : (certs424.map Prod.fst) = cores (exps424.map Prod.fst) := by decide +kernel
private theorem T_eq_424 : divProd 424 = T424 := by decide +kernel
private theorem fact_424_checked : F424*T424 = factorial 424 := by
  change F424*T424 = factFrom 1 0 (400+24)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_424 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 424) : factorial 424/Q+1 ≠ y^2 := by
  rw [T_eq_424] at hd
  exact exclude exps424 certs424 fact_424_checked (by decide +kernel) (by decide +kernel)
    sBound424 matches424 check424 hQ hd
#print axioms exclude_424
private def F425 : Nat := 0x23d36b2538b9ac550b1caa2deb786b9f8e47673f314ce967a16ab3c75262859ba93bda07ad1d1c5992d9d508ea56ca27eb81785633309f43a019a011c19ddc855bd4391124300e72452ee7f073ef877166d9b562aa4a5ef060f7a60f236d0d590eb296b0ed71f82fc0e8455e39e46ce486f2fefb10ed5469befcfb33002f4773cb0fc40e939e2751010f2a2c9623bd106047fcfda71b373732752f3d003281d9aac858526c9ce887154cad02e19c03637a8c7bf3515c7ce3e70ef489dfc36deebcdae6d3bf1d445e1062fb0f40de61d3a2ea7f026059a0148d9e695345d1ce5d41b41464a1e8eecee4be5e326e9ea7d9d5ef4acbe02240058df59546247bbb7ff5ac5c06adce8bca2ed76a9411cd4f9747ab2055211289c0b6e3924edff4c87824952695ab32987414171100557197ba6a96bbafef75854dc634f1ffad414f98304eec027278bd376c525160f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T425 : Nat := 76765625
private def S425 : Nat := 8761
private def exps425 : List (Nat × Nat) := [(5, 6), (17, 3)]
private def certs425 : List (Nat × Gap) := [(1,⟨rootFrom (F425*1) (3213424852 <<< 1507) 16, 7006, 8691, 79, 98⟩), (17,⟨rootFrom (F425*17) (3312322521 <<< 1509) 16, 5287, 8680, 522, 857⟩), (5,⟨rootFrom (F425*5) (3592718205 <<< 1508) 16, 4408, 7241, 1321, 2170⟩), (85,⟨rootFrom (F425*85) (3703289160 <<< 1510) 16, 539, 1114, 3788, 7829⟩)]
private theorem check425 : (certs425.all fun (r,w) => w.check (F425*r) S425) = true := by decide +kernel
private theorem sBound425 : T425 < (S425+1)^2 := by decide +kernel
private theorem matches425 : (certs425.map Prod.fst) = cores (exps425.map Prod.fst) := by decide +kernel
private theorem T_eq_425 : divProd 425 = T425 := by decide +kernel
private theorem fact_425_checked : F425*T425 = factorial 425 := by
  change F425*T425 = factFrom 1 0 (400+25)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_425 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 425) : factorial 425/Q+1 ≠ y^2 := by
  rw [T_eq_425] at hd
  exact exclude exps425 certs425 fact_425_checked (by decide +kernel) (by decide +kernel)
    sBound425 matches425 check425 hQ hd
#print axioms exclude_425
private def F426 : Nat := 0x2392fb8a3021afd70f525caa5551ef9ab172551f76a88e8b4b71a92992f85f8edbbd27e3f8fe34bd4a590400fce5d4d28f3ded54fdbb423f1880def334c712f58962f98fa26452f6d9f2598b6350be9bd880d8340c04f8a5e167a3faaa40ac3c56151296fc0ef5e9f1c6e797b6d45d8da9a11e259216b85b66c499f6ff31ccfac5c38c8641aa00206d9769508e95e78b6dd87c109123fd2880d1187eef622fbf4be3c91c35fcca89c3f28b0d9b6ff7636ffe593a13214f4e89b31a391ceaaabd6f75cebde30ffc3842650853dd67bc9e3119fce6ca822abfcd3842e0a355be835287498b20f9ea772feb21b20e3b53e2740667ba44b4fb21defcbcf6b63cd1297ac264ea4260c18601a81e14c0b44394e6f575ead4c02703ab8557ed5127671c8ce643bafbc0c855e90e911f00fc986fcba6941e6403acfd0b6cd4ef172210b2d17b474990e03cec9a2f5375a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T426 : Nat := 32933538576
private def S426 : Nat := 181476
private def exps426 : List (Nat × Nat) := [(2, 4), (3, 4), (71, 4)]
private def certs426 : List (Nat × Gap) := [(1,⟨rootFrom (F426*1) (3202116619 <<< 1507) 16, 55957, 152696, 17213, 46971⟩), (71,⟨rootFrom (F426*71) (3372689277 <<< 1510) 16, 13457, 43415, 50729, 163662⟩), (3,⟨rootFrom (F426*3) (2773114338 <<< 1508) 16, 20257, 88843, 25550, 112057⟩), (213,⟨rootFrom (F426*213) (2920834593 <<< 1511) 16, 60768, 149899, 44035, 108623⟩), (2,⟨rootFrom (F426*2) (2264238375 <<< 1508) 16, 115325, 163524, 14849, 21055⟩), (142,⟨rootFrom (F426*142) (2384851459 <<< 1511) 16, 60055, 167681, 9751, 27226⟩), (6,⟨rootFrom (F426*6) (3921775906 <<< 1508) 16, 136244, 176487, 8799, 11398⟩), (426,⟨rootFrom (F426*426) (4130683895 <<< 1511) 16, 9952, 61141, 19709, 121084⟩)]
private theorem check426 : (certs426.all fun (r,w) => w.check (F426*r) S426) = true := by decide +kernel
private theorem sBound426 : T426 < (S426+1)^2 := by decide +kernel
private theorem matches426 : (certs426.map Prod.fst) = cores (exps426.map Prod.fst) := by decide +kernel
private theorem T_eq_426 : divProd 426 = T426 := by decide +kernel
private theorem fact_426_checked : F426*T426 = factorial 426 := by
  change F426*T426 = factFrom 1 0 (400+26)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_426 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 426) : factorial 426/Q+1 ≠ y^2 := by
  rw [T_eq_426] at hd
  exact exclude exps426 certs426 fact_426_checked (by decide +kernel) (by decide +kernel)
    sBound426 matches426 check426 hQ hd
#print axioms exclude_426
private def F427 : Nat := 0xa38a5a5fd190143db7bfb783a65697da2eb60428f3e19aa49f07755d713b12c9bdc36f189382271d3d4266f6573214a5621ad68022fa77e9b1dc992e3bb0e6a2d34d48803da2f83ad37b3deb88d959a3bda6eae7a3b79e302ec5c6b7b1cbffef99ca7a5be10eb40a7b6d67c43ddc091b4d7650d7f9b595c80ec04d8bb996068799f3812cc85638be8a50a4837c6cb571e09263b95bd291b87ca8f7b47be51ac57ab1129ec28b3a6761801585753ab3f9741fa29c546bf6f5d9889142f0027c7564a23c9785b658358a7b1c42785426b8930e35e56aa8b69d4d3068a298b6d55321e457b7a630205286d48654651f5cc2bae4f230b10772ab9743d852709161a12c255cd15ff0b5481913e8f854d996a8c59284dfa89666735521bc74cf2b7c6ab0fa66fd1add558cf537f78f45be4c991df974c23683ff7b771bde4e371138d9724e8f154c4097c1ea16d5dfc2e4952000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T427 : Nat := 182329
private def S427 : Nat := 427
private def exps427 : List (Nat × Nat) := [(7, 2), (61, 2)]
private def certs427 : List (Nat × Gap) := [(1,⟨rootFrom (F427*1) (3432831302 <<< 1520) 16, 199, 389, 22, 43⟩), (61,⟨rootFrom (F427*61) (3351408695 <<< 1523) 16, 70, 201, 101, 290⟩), (7,⟨rootFrom (F427*7) (2270604479 <<< 1522) 16, 242, 419, 67, 116⟩), (427,⟨rootFrom (F427*427) (2216748487 <<< 1525) 16, 264, 365, 149, 206⟩)]
private theorem check427 : (certs427.all fun (r,w) => w.check (F427*r) S427) = true := by decide +kernel
private theorem sBound427 : T427 < (S427+1)^2 := by decide +kernel
private theorem matches427 : (certs427.map Prod.fst) = cores (exps427.map Prod.fst) := by decide +kernel
private theorem T_eq_427 : divProd 427 = T427 := by decide +kernel
private theorem fact_427_checked : F427*T427 = factorial 427 := by
  change F427*T427 = factFrom 1 0 (400+27)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_427 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 427) : factorial 427/Q+1 ≠ y^2 := by
  rw [T_eq_427] at hd
  exact exclude exps427 certs427 fact_427_checked (by decide +kernel) (by decide +kernel)
    sBound427 matches427 check427 hQ hd
#print axioms exclude_427
private def F428 : Nat := 0xa2c6f1c4c9c096c065e34a32f0b4fb47b5f111018676ea51729f923267f76ac7dd02ae0181ed4a938ae1feef687068abbfef5bfc8fd7b7a6f9d653a2c8697769feae45659a9cd3c47ab90b4d84fea092cfc9c992db3b5f0aa892aca737428d5b9bf1eaa1680cb3b092e6fc12a85e2df3de1c0fe620a24abb2834d0a92d27177a96e2288e5262d80c8c5f48a6a76aa7276b54c67353b41903c082d5051ec07138657fb773787894ce2bc288c1006d9b6132116dbd802ee49df426a495a35c2ed9a37bc38028a68210f798831f4b7f3cd102b1db7c74fab1bf9d272dbe0b78ae0e9bf25c30237454eb37e06035e3f960ebda3926760d2d03513da8e28d6e9785ca338853b46b668cbf17bdfa74f56f5a2aafd2626737b835ff00015a8bf5c927967031ab979484d7b7f14bbc77cb8b0797ae6a7815574fe52671e7feec8950e3844794d4940e83912b20ee7ea9f724905200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T428 : Nat := 78402752
private def S428 : Nat := 8854
private def exps428 : List (Nat × Nat) := [(2, 6), (107, 3)]
private def certs428 : List (Nat × Gap) := [(1,⟨rootFrom (F428*1) (3424810668 <<< 1520) 16, 3669, 4978, 5020, 6811⟩), (107,⟨rootFrom (F428*107) (2214157314 <<< 1524) 16, 6077, 7795, 902, 1157⟩), (2,⟨rootFrom (F428*2) (2421706848 <<< 1521) 16, 4806, 6871, 1429, 2043⟩), (214,⟨rootFrom (F428*214) (3131291302 <<< 1524) 16, 1073, 1883, 4190, 7353⟩)]
private theorem check428 : (certs428.all fun (r,w) => w.check (F428*r) S428) = true := by decide +kernel
private theorem sBound428 : T428 < (S428+1)^2 := by decide +kernel
private theorem matches428 : (certs428.map Prod.fst) = cores (exps428.map Prod.fst) := by decide +kernel
private theorem T_eq_428 : divProd 428 = T428 := by decide +kernel
private theorem fact_428_checked : F428*T428 = factorial 428 := by
  change F428*T428 = factFrom 1 0 (400+28)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_428 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 428) : factorial 428/Q+1 ≠ y^2 := by
  rw [T_eq_428] at hd
  exact exclude exps428 certs428 fact_428_checked (by decide +kernel) (by decide +kernel)
    sBound428 matches428 check428 hQ hd
#print axioms exclude_428
theorem band_419_429 {n Q y : Nat} (lo : 419 ≤ n) (hi : n < 429) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn419 : n=419
  · subst n; exact exclude_419 hQ hd
  by_cases hn420 : n=420
  · subst n; exact exclude_420 hQ hd
  by_cases hn421 : n=421
  · subst n; exact exclude_421 hQ hd
  by_cases hn422 : n=422
  · subst n; exact exclude_422 hQ hd
  by_cases hn423 : n=423
  · subst n; exact exclude_423 hQ hd
  by_cases hn424 : n=424
  · subst n; exact exclude_424 hQ hd
  by_cases hn425 : n=425
  · subst n; exact exclude_425 hQ hd
  by_cases hn426 : n=426
  · subst n; exact exclude_426 hQ hd
  by_cases hn427 : n=427
  · subst n; exact exclude_427 hQ hd
  by_cases hn428 : n=428
  · subst n; exact exclude_428 hQ hd
  omega
end KihelFarey
