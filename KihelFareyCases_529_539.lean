module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F529 : Nat := 0x81f128a3fde95771c2b3b305e505c0bf6612e97b26b3c19cf881e975ee67e15a30507f139a2e2652ffc6213b9a74d02a83ceb4478da4cd4a516ee9b5464693188b56b171ae066f180f801d41bad0ca99ebc7ef5ebcfcf230f2e01ee1166777c239512be74020e8f3656eeada32893d45bba898ecbabb389c883e0751933a37e912db02f8294e4f648ab5af48064c396579315cf5c0777489a28fdcf192f74fc41d95ec2d69c9aadda4e217cf3a36c504816a5a3e12e2c4685dd84ad858bb1d45315eedd6e594192017a05a192c9d5164716a3803931d77e339afe81e4505a7939bb8f942d0b0a3de306ce9d9448eb7155344688bfacfc83077e1034d1d67754e42879159f1ba9c5343f43bbe249beb050f9a1d42a8790bf5ca39a5c33cfe0b48a9949dbd95dd0eee1746e710822c07483e42ee7a5eaa1366e9b85300c085b1effc5a6abdb1c10db2a7eef919e378dbedc9e0d5b752c59f71b3061b1e9c66b220dc275ba235fe9873e7e6e7c6d13030e213bd8fb2abc9ac796e381310600720a84f34cfa854ede21fd6cdc995c7b475f075f2354c757fe5197c1c635e0fc3695fa820221acad34744a8adb713f38553d159d00adbc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T529 : Nat := 12167
private def S529 : Nat := 110
private def exps529 : List (Nat × Nat) := [(23, 3)]
private def certs529 : List (Nat × Gap) := [(1,⟨rootFrom (F529*1) (3059952579 <<< 1976) 16, 64, 67, 43, 45⟩), (23,⟨rootFrom (F529*23) (3668754260 <<< 1978) 16, 59, 97, 14, 23⟩)]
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
#print axioms exclude_529
private def F530 : Nat := 0x2b7f63f1070fbfe95e7dd0bd90b0d90d82a68bcbfd9f6009cc7488825bc56fc685fd49cb711b03a2645fb475b146e554a8ff78b9bb9a9d944bcaf73a41bdb993345892f37dec1852dbf3ecfaf5ed8dd591e7f453f24fbc287aa3861e1409e73f3fa1b158231197af799d0465c69be74ad461d30fa5dd579506909ca04a1cd170c910886ef700c96106b53aaa8f3645c61e8ce8e21d00643f7b22efc22dd88169a00a73f34807a933b714afaf119cb99c75c7319a5ea383b03f87de46fe8d9096fa9e64cb8ea6d8f1bc688c9c90a6262909e9b2b0a6ae55e86073055ba2da50fa04792b4b56350269171201c2e8bf8b6f5f3ddc5c91f3f1f3e0055f6e48171780ce0b5fb7b4a002b09ceab6a032893b502f15b91103a0549e489e1bdbaa7d0e5debf43c87b5a3275e4134b9585e8e12fcedd12f609adf99fcb14c437d5c8aafa5a89062241c92e939462e456a5b8bc7c78af3a705bbdce9aafe22488551195dcdf085c8229e6c12cc364c429abfb9235960f5ee08f2994e6795367c6535934c19d4e9a0e931e38312e51a1684ec1990c4b794419b6fa3fdaddcbe9615d8fac17a9bd7553e2516e8279a612120e86058d7d0e51880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T530 : Nat := 78904810000
private def S530 : Nat := 280900
private def exps530 : List (Nat × Nat) := [(2, 4), (5, 4), (53, 4)]
private def certs530 : List (Nat × Gap) := [(1,⟨rootFrom (F530*1) (3540809938 <<< 1969) 16, 103025, 145694, 117529, 166205⟩), (53,⟨rootFrom (F530*53) (3222185680 <<< 1972) 16, 78683, 219784, 65728, 183597⟩), (5,⟨rootFrom (F530*5) (3958745858 <<< 1970) 16, 138267, 275074, 24907, 49551⟩), (265,⟨rootFrom (F530*265) (3602513109 <<< 1973) 16, 90477, 196589, 123242, 267781⟩), (2,⟨rootFrom (F530*2) (2503730718 <<< 1970) 16, 33754, 226897, 9589, 64458⟩), (106,⟨rootFrom (F530*106) (2278429345 <<< 1973) 16, 24174, 64979, 90719, 243850⟩), (10,⟨rootFrom (F530*10) (2799256041 <<< 1971) 16, 57177, 70147, 216748, 265915⟩), (530,⟨rootFrom (F530*530) (2547361449 <<< 1974) 16, 34812, 151237, 41473, 180175⟩)]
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
#print axioms exclude_530
private def F531 : Nat := 0xb9bcd7cae5508bfe5aac26f47425236467f5f4b36fb9d9e69e2257a4317cc5799b52e792fcde6ba78af57a052227b9e27f35e149dd0ac770190481c0b617e3303d611e1f90d77ca89e3bc9006754413b18e2e8f7735bd9cf3b4247b29a290a0f2dcd03644db2400d112b90fc817700a568edb74793a648fbb5ddd50e2b23bb1bf4fa4a871064aa57d8cf7737af0596acd482fb097d2bd82258dbac2d06dfee9d840265239e16f826406335e62d49c5c9b28c58476c5323d417cb4abc28c83da1ca21805ce52a3b9c3fb9c0f99ea656325898568df0c764ee253bb03babaa457a86db47174d0c8501958117c5d7bc32aeb7dc75c3f3648bab431265675d95c8d2f022e7f84d3ba62934507c1c68f0fc52867f374812430b10a9dc175b0df6a79fc4de91a966a1cdefb49cf8bcd043e31eb2d681a15345023c82f0ac02395b833b190447dd2d9620f7bf80d9d771ee675d44a54ba1b6800f348906e5df8f79f4d35c4b7fc157a7ce4ef6856c49e55137b988ec705c1d4625ca55120a4da8fef27002fb817aeb7664e3f3e242da58f63b57aea6b9f97597d291938823e426312bb1a5374159aa7cbd5665b1d20a66ffefab5eba79814800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T531 : Nat := 149721291
private def S531 : Nat := 12236
private def exps531 : List (Nat × Nat) := [(3, 6), (59, 3)]
private def certs531 : List (Nat × Gap) := [(1,⟨rootFrom (F531*1) (3658388916 <<< 1978) 16, 2275, 2799, 9799, 12056⟩), (59,⟨rootFrom (F531*59) (3512577309 <<< 1981) 16, 496, 1351, 4359, 11873⟩), (3,⟨rootFrom (F531*3) (3168257738 <<< 1979) 16, 10685, 12207, 7238, 8269⟩), (177,⟨rootFrom (F531*177) (3041981182 <<< 1982) 16, 4306, 5611, 6035, 7864⟩)]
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
#print axioms exclude_531
private def F532 : Nat := 0x2ac443bddb6c1db58f73d36cac0b6811f6f47ffb336d546ac4b26effbcbb570ff8c42801e463ef8694dd7c5d6329aa69e1188ba748a0ad5d6de4d4a6b52fb6555e09c16eb905b10eefa1779b33c5046495e4d95e965894bca1a2448fdace7ec40444fecdab6a80f6f7eed8a48f79d3a9fcdd5c4015bd7baab71ad6ec59a7a2f58b36f91d976b128f32a1ad7ce91069a133259dd06f1967a0c4024d0563984c8a1c101e5aeeb1613b6b74b937b9513d0ddd63e5b432fb67a6dd6f8bd29580bd93612b4ecb3bd6146241994cc568f188cf5a80699aea1488625e99452a072e755d044a64cc1545874ad03df919140111871d6dc0b8bf8361ee0a6840b7a0ceb615dd82035661594cd12ab640d2d680e7efaeab6c00406250c3deb2210c56d3a54dff148bd9e765885f22cc0804c9ddbad6c0661411a65f921f0a07923284e2b18bf4c1c8ad5fa50e68e08d7e894ef5ded329e7d7eb3cc86971617638e8d3a8a892824abb475f5e18b2ffbd01fcc37c3c364ed4dbd127629f9649e91ffed89bda5fdfcaac16a58237c97038a7febc70b3c0b78a7eef98021c64fd83a81d316fd5b2c8cd38eb8b29babe933644fae455fe518727aaae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T532 : Nat := 22670953897037824
private def S532 : Nat := 150568768
private def exps532 : List (Nat × Nat) := [(2, 12), (7, 6), (19, 6)]
private def certs532 : List (Nat × Gap) := [(1,⟨rootFrom (F532*1) (3510932941 <<< 1969) 16, 39832187, 54636530, 85935686, 117875217⟩), (19,⟨rootFrom (F532*19) (3825950472 <<< 1971) 16, 61368046, 147325879, 48383311, 116153508⟩), (7,⟨rootFrom (F532*7) (2322263858 <<< 1971) 16, 65718873, 126738200, 20030936, 38629463⟩), (133,⟨rootFrom (F532*133) (2530628369 <<< 1973) 16, 15102745, 147777031, 13462566, 131728241⟩), (2,⟨rootFrom (F532*2) (2482604491 <<< 1970) 16, 66284875, 148547498, 2896937, 6492171⟩), (38,⟨rootFrom (F532*38) (2705355523 <<< 1972) 16, 57882274, 127536749, 13146909, 28967660⟩), (14,⟨rootFrom (F532*14) (3284177043 <<< 1971) 16, 140095540, 150016207, 559243, 598845⟩), (266,⟨rootFrom (F532*266) (3578848961 <<< 1973) 16, 6090242, 6642519, 134736033, 146954203⟩)]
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
#print axioms exclude_532
private def F533 : Nat := 0x6766dc50f0c8d553d6f533c7d24b559c23f28fc777a2866bfd310adb9b5d89b38e15442c7f8c0154575502d61c3c1ff0d7d80b47e0e39c203b9d12986fba42aa70d1d9bac92b3b4daf539a0718ede16e858f82872b1d8a2a77cd32f89b648acdf3c6beaca15296feb2204d325998960afee6324b3fdf11354530d83888ab4e33ad14827b258e0893e61d9a21af14024664f0292b09dfecce6bb9fefeb3622f6d8583ddf04a58db454035811f38def907f86070493894090b8044d28f10cb2e333c4e14c9adf286e6dae95fa249ac12b4b08e86ac85b8a8990e98248a18078ed3d167856d5762128c7b9dad1b0c481fa78c2759c6cc80377b8e0fb4d30cb937e2bce6829ac85f9900f62f9bc958f554e43229d56604b15454f710c8544720b6767ed2e1f3ca1d040ad0b425e66f61085b81f6948e8f3d5c5b6db9796faa7ed1d01e7f3a377cbac0dc3be72c1a393b239a58609aeb1fd48bfbda12a7e0f1ede165f054c37509db7d8cdbe40767ab02a3a52a22f58217bc0dc6164c9a4c15b208e105b07374cb96a309d5fb12076692564379a0506948bda79599f90d2a4be5ac3ada1786d778cb0e55263640a417c61356b35f17c419171526000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T533 : Nat := 284089
private def S533 : Nat := 533
private def exps533 : List (Nat × Nat) := [(13, 2), (41, 2)]
private def certs533 : List (Nat × Gap) := [(1,⟨rootFrom (F533*1) (2729630905 <<< 1992) 16, 1, 24, 22, 527⟩), (41,⟨rootFrom (F533*41) (2184770726 <<< 1995) 16, 3, 329, 2, 219⟩), (13,⟨rootFrom (F533*13) (2460456048 <<< 1994) 16, 366, 529, 247, 357⟩), (533,⟨rootFrom (F533*533) (3938651438 <<< 1996) 16, 37, 219, 86, 509⟩)]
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
#print axioms exclude_533
private def F534 : Nat := 0x3162aa8fa0ff843c0fc29cf0111be61cbc4682ae42e4b526aacb7a45f3c1a3851f3296643292a5866e1ec12ac1b6cf9603fe6f91ef2e8b7202ad66b82827c9d62527dd412ae5425bc793deae586357ef67376ff57b208bab0bf683724d61bf815f8b1839498b53db068ff5202b489b29690b02756d261ac017f98c81ba95beaf980431e35cd82db4916ce257ad42fc1bbf40a1a43df30bba41aefd8febd78535d93e2fc36d1671667c8dac3612abf8bfa55aef0aad89229b1c055ba361e74fed749c7efec3c68546eb17fb120192eb701ea6bc778a10504bae1f2ebdb86d7d230453f4179c3cdc0d1c1372360498f3ed42fc444417fe5067ae4f0c7e0a53976260d6384df358629e1794442ace9c5399495260b7a74bd88a11954243fa6d61e38ed970d4683837762fa7f3ed27dbd8dd5b56b0f7532f56c014f31ff99c8b762c9d76d65134ecf707a1cabc8b32022be17817079b0e57e20c5a9d6a1508b5392da1c28969852e86feede644477230ef827b16beca25fc36a6d2833b78b211b109a4ac71baa64537457b036ba49f39180a190c34ce564637b303f350743bf39c3c9d96e16c67de318088f8a640988dd53a10f3f034dff236400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T534 : Nat := 81313944336
private def S534 : Nat := 285156
private def exps534 : List (Nat × Nat) := [(2, 4), (3, 4), (89, 4)]
private def certs534 : List (Nat × Gap) := [(1,⟨rootFrom (F534*1) (3772847302 <<< 1987) 16, 13324, 27537, 127185, 262856⟩), (89,⟨rootFrom (F534*89) (2224560641 <<< 1991) 16, 157741, 285084, 192, 347⟩), (3,⟨rootFrom (F534*3) (3267381608 <<< 1988) 16, 48, 203963, 35, 148723⟩), (267,⟨rootFrom (F534*267) (3853052055 <<< 1991) 16, 159748, 251725, 38561, 60763⟩), (2,⟨rootFrom (F534*2) (2667805912 <<< 1988) 16, 113151, 267574, 17527, 41447⟩), (178,⟨rootFrom (F534*178) (3146003829 <<< 1991) 16, 84160, 166179, 142219, 280820⟩), (6,⟨rootFrom (F534*6) (2310387692 <<< 1989) 16, 95693, 106202, 183555, 203713⟩), (534,⟨rootFrom (F534*534) (2724519236 <<< 1992) 16, 46755, 239534, 32174, 164833⟩)]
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
#print axioms exclude_534
private def F535 : Nat := 0x1bf64d69ef3f7c05c3cfed246840c36660cf7cebe0dce3ea8d4cae8af8df71cab0372177babd9102e85e1c3a1bf59cca7e11efb7e4b9fb9d0abdef5c8fd8ca3edc18dbc963b591f753acceaa6e84b7c245fc7c517197fe946e18d143c2bbed5afb2d724f58bc5a8b51e00665f02d6cf4081130525a4c849d5561be7a3ffae87fada73355be73e9d7c9bab8e0fa534f767e3ef954b2a9bdc5306e59556df399aae6e8b64d2080090d126f1886b0a32f6243d617a0fed94294a4c7dea0ef643cae0e8923816f228b4498a9633982187c741121898bcb75e64aff5117c21b90900d3756eb54e1c4db2b5538fc002738425131382e550d2044557fc94bde0e7a786a0d28e9e3768a4389f7c2ffa2ec4203ff1ff25aabd25a0769d321ab48e0bfd92411596577fa9e41e6d2541f55b1d41a3aeb12a2ee010fbf493f8af507ee47e1809f34beb2f56e689048475a82413354e05c4f88307d4773f0f259aab884712a1c7bb3d4bb473f67b8bb31b0be71437a3287e8a81d012ceaac57005f1030657a56c335e9c2fa99749e53d8b63a330f78c4f0500070e38e3268688ff174fc717288736deed3f152a710e352ce12218b74cb767c111a43852d611617c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T535 : Nat := 286225
private def S535 : Nat := 535
private def exps535 : List (Nat × Nat) := [(5, 2), (107, 2)]
private def certs535 : List (Nat × Gap) := [(1,⟨rootFrom (F535*1) (2838931490 <<< 2001) 16, 183, 535, 13, 38⟩), (107,⟨rootFrom (F535*107) (3670766959 <<< 2004) 16, 111, 374, 65, 219⟩), (5,⟨rootFrom (F535*5) (3174021898 <<< 2002) 16, 487, 492, 195, 197⟩), (535,⟨rootFrom (F535*535) (4104042225 <<< 2005) 16, 5, 142, 18, 511⟩)]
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
#print axioms exclude_535
private def F536 : Nat := 0xd4e25424af3c70f76bd971f4fb7198dc6dee3a696882ec696e2237b9df0881884ce335af4c141556de1bc8b3c976c0b6f4253ccd37a9cb831a12cf0c31959c28c7c61c3e81550780e54af55440b2d987d7414120e057d1c5af27d74922718a88c62e2912b38a486dd1e5ca91c99fdf7df0071538327a941045edc91e5d2bb2561224b30372997be49913962a1149742650709b488f09c9ae92a374dac0b19376ec40c03182dad57c7c2e708e46e4a09e1219d197fe50f9f6236b532df69b17ad286122f0c0ac119ff1a8a289905f877ef9249025e810f04cf90c98802c9874b3569334cd1074fe31eb04d284641a54ad048509c31b02a89f00db9279432d5cf14f4d88ea7008a99482b58c568a6b2e034f8e6d6824b5cd426b75deec4206750b324f795d13dcbbadbee04461b6799c5c6031376b97dfaf8d3425b73d620c00f61f68c5fbb4e10ba0cf715b9a464018616f6a46bfdfd94858b38340be56df3b66daedf6078a4e02c62a7523259874ee5b3e2b46a89adf9965f4de23a375e29db696b12589a086cb5a9da6d31388c04219545c5c37419e41ea3ab57f96504f2663ed353ec78156d6752a7d41833edf22d3e50b08112d68dd6ee93a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T536 : Nat := 82538991616
private def S536 : Nat := 287296
private def exps536 : List (Nat × Nat) := [(2, 12), (67, 4)]
private def certs536 : List (Nat × Gap) := [(1,⟨rootFrom (F536*1) (3916620457 <<< 1996) 16, 18834, 100399, 36643, 195334⟩), (67,⟨rootFrom (F536*67) (4007365014 <<< 1999) 16, 41442, 141727, 45193, 154555⟩), (2,⟨rootFrom (F536*2) (2769468884 <<< 1997) 16, 57545, 250611, 12421, 54094⟩), (134,⟨rootFrom (F536*134) (2833634976 <<< 2000) 16, 149533, 181330, 163439, 198193⟩)]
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
#print axioms exclude_536
private def F537 : Nat := 0x79e5496b4738639d5f52e30b208f47b95117f4b2b2fd6995e776d9eac95e7915a268a92d3e2fb8a3e352b8a3e8df269225fa34f14473fc4e0d2e82e64861c63da07410cff3a2fc140fdd1fd470d627b24c62fed6b2faff665324761a1988bf71b3d31e19a1bf2be8c2b0f193b8759e91df9da2f123df993b52b9664912923f16c0da520520c38ed0e9e22431f540b15d6f5fbb3e9221183a53af4bd4b62f139bb90618f42e03cc4e3ac53dc6812fcb089d8b863037ee8c3833e14d007f59a20e59ad5f82bc3402466bd8e228b8ce2907e96dfe37e9a6c2dadfe8389a71223bbcf5f29754ca97a41d160ca1ac4e4eed586ec3328f60e1710041ae7f7c8daab027473f22947aaadacd9e28495bd777db8486393de1bd1afcb7eae4d3a63f0929a4ce4cc34973d0a96e4d1ddb5d6f45ce445aadbfe6d7a680436f8482cbd706a37d195fa2e5d73cbf4f70d8aaa4e484bbf4017f31a7ac1b17d415d387a11507f22a32e4dfe42200a981fbb661a9bae1aaca942baf874fa83cbb37dbea0ba5fcb8a434203b7fd2f43c44a8bb1a4c18de5d650c83b8cdd8a183068024b23118bdc42926e953ddcce85b72e6c88e275477cfc9dd702eee5851861a04c9836a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T537 : Nat := 288369
private def S537 : Nat := 537
private def exps537 : List (Nat × Nat) := [(3, 2), (179, 2)]
private def certs537 : List (Nat × Gap) := [(1,⟨rootFrom (F537*1) (2963698260 <<< 2010) 16, 23, 228, 34, 337⟩), (179,⟨rootFrom (F537*179) (2478223769 <<< 2014) 16, 181, 523, 9, 26⟩), (3,⟨rootFrom (F537*3) (2566637982 <<< 2011) 16, 34, 247, 53, 385⟩), (537,⟨rootFrom (F537*537) (4292409480 <<< 2014) 16, 97, 334, 88, 303⟩)]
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
#print axioms exclude_537
private def F538 : Nat := 0xff384bb939ddf58cecd7dce4f429ac9827b9a76dec16a986a354aa542afd582a2958ff32488fde4eae4147348e1869b538e31bbe9aecaacc744f2d56eb121576c0b037c22e5a221d44d22198f60b4d9fc3e4f2015881e754213e5e7b353699e4b2071ebb04298487373c0e977e5a4bd66a9034f27804e901b275860f03c71d8626aed1e79e27c909025969a57479b879760fcfdd3315eb9f0b569652d453800322ffc1e115053e009aa928574210c494b4b37fe85bfa4135d0e45724b945b0b4a6e93bc6fd62e4dc3138e333d685677b3304ae054d44576537e390e0bb605cb956b1c3e722fb6fb76008b431201d5e9730299d4942564b704d17154d23bb24b5108459eabfcd63d5a3e18d0f63932c7662e9a55452fdb41807c7741263c13fdceaa7d3abe89a20844121f513697a5cd1b365f30a047b7ee2216fda4f23185254e4514bfef96a34f38fe63657d615442ebb2437ef112253291815e7b29e4427ce46a717b2158900e2c1e94d981a9a34bc278f7d4ddd4f0e752fbdd3fced8cc6464cf7ce7affa992fb866777149c898889d762ec7ca84d925df17ca77a19ee33a8ba339b0ffc471de16dd3455e1743388b3bff21c1b1ce4df3ee2cf22f390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T538 : Nat := 289444
private def S538 : Nat := 538
private def exps538 : List (Nat × Nat) := [(2, 2), (269, 2)]
private def certs538 : List (Nat × Gap) := [(1,⟨rootFrom (F538*1) (4288418396 <<< 2014) 16, 265, 333, 417, 524⟩), (269,⟨rootFrom (F538*269) (2197977853 <<< 2019) 16, 279, 511, 184, 337⟩), (2,⟨rootFrom (F538*2) (3032369729 <<< 2015) 16, 472, 517, 21, 23⟩), (538,⟨rootFrom (F538*538) (3108410089 <<< 2019) 16, 30, 169, 79, 445⟩)]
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
#print axioms exclude_538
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
end KihelFarey
