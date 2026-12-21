module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F349 : Nat := 0x31a9182c6f765ec7b9837b5885aa1181203f2ab23b7693b4dc3cde22a40c69d8acf67b1f3ac4061c7bea27522026019d9567b3621c613c847aca7314c7f903406b258be81c96a71c48b6d091ac579721475846065cecddb9970abffe28f9acda80379365320b96e3be3be7cea7494692e50a314a7b0c22cd2de5b04c74ea6f306df47f03544beb7099ed51241695e576074913ae2711423ef169a5525f774f2d2edbfa5ff0941d1fe990f5392847d887f6f4b4b6be3b920a3fc39e10efd9918cbdcd2c17bf19f50c854e31032e956daf8ffcb15657f724e08e34ad04aee092ca94320ed3bace670be575d21a0d4f510f9a402f29a8d0519d56d5fedd912269aa328370753873780000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T349 : Nat := 349
private def S349 : Nat := 18
private def exps349 : List (Nat × Nat) := [(349, 1)]
private def certs349 : List (Nat × Gap) := [(1,⟨rootFrom (F349*1) (3783341359 <<< 1189) 16, 3, 4, 13, 17⟩), (349,⟨rootFrom (F349*349) (2208707792 <<< 1194) 16, 3, 4, 13, 17⟩)]
private theorem check349 : (certs349.all fun (r,w) => w.check (F349*r) S349) = true := by decide +kernel
private theorem sBound349 : T349 < (S349+1)^2 := by decide +kernel
private theorem matches349 : (certs349.map Prod.fst) = cores (exps349.map Prod.fst) := by decide +kernel
private theorem T_eq_349 : divProd 349 = T349 := by decide +kernel
private theorem fact_349_checked : F349*T349 = factorial 349 := by
  change F349*T349 = factFrom 1 0 (300+49)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_349 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 349) : factorial 349/Q+1 ≠ y^2 := by
  rw [T_eq_349] at hd
  exact exclude exps349 certs349 fact_349_checked (by decide +kernel) (by decide +kernel)
    sBound349 matches349 check349 hQ hd
#print axioms exclude_349
private def F350 : Nat := 0xe2c3e2691131db695a9b0c1ba53b8ce5e11ce03ab8e178266db8ada39cfae44934d207cae33f5b56e9a316ae50584d95df9cdf69d29001794c5bfd4a38b28c8646b763a7e6e62af7a2197781e78c77a56e45e2b5b03678b73a75b7158f27d45b980382bfc3ae65e2dbdb1e63d32fd3a4857d0c5628025520fb4eee10dcba82d10a95c0c933cea059d9c82b130a1b55994e3c2af4bdc3f384eac5658f8c10bec558210eb4dc4a29a510b17a7edd20aa57261818c55d5d3eba17b2cf2c0828d3667ce4d22bfe1dead76a561fe35ca445bddeff07c0bec7f88fd0d1d23c16a11ea27de2bca8a2353ed82f8cb907bfde4a41dba0bfa38665dc64b66612664858f516e18174000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T350 : Nat := 1838265625000000
private def S350 : Nat := 42875000
private def exps350 : List (Nat × Nat) := [(2, 6), (5, 12), (7, 6)]
private def certs350 : List (Nat × Gap) := [(1,⟨rootFrom (F350*1) (4042295489 <<< 1172) 16, 203930, 23925807, 351993, 41297095⟩), (7,⟨rootFrom (F350*7) (2673727147 <<< 1174) 16, 15747643, 23654319, 19560591, 29381696⟩), (5,⟨rootFrom (F350*5) (2259711875 <<< 1174) 16, 6974742, 39725407, 6251881, 35608273⟩), (35,⟨rootFrom (F350*35) (2989317827 <<< 1175) 16, 17783907, 40531661, 18693938, 42605731⟩), (2,⟨rootFrom (F350*2) (2858334552 <<< 1173) 16, 1335587, 7236003, 6632734, 35935123⟩), (14,⟨rootFrom (F350*14) (3781221194 <<< 1174) 16, 684605, 25480139, 1055699, 39291792⟩), (10,⟨rootFrom (F350*10) (3195715180 <<< 1174) 16, 14790603, 21613936, 19556827, 28578957⟩), (70,⟨rootFrom (F350*70) (4227533814 <<< 1175) 16, 323755, 452292, 30575288, 42714269⟩)]
private theorem check350 : (certs350.all fun (r,w) => w.check (F350*r) S350) = true := by decide +kernel
private theorem sBound350 : T350 < (S350+1)^2 := by decide +kernel
private theorem matches350 : (certs350.map Prod.fst) = cores (exps350.map Prod.fst) := by decide +kernel
private theorem T_eq_350 : divProd 350 = T350 := by decide +kernel
private theorem fact_350_checked : F350*T350 = factorial 350 := by
  change F350*T350 = factFrom 1 0 (300+50)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_350 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 350) : factorial 350/Q+1 ≠ y^2 := by
  rw [T_eq_350] at hd
  exact exclude exps350 certs350 fact_350_checked (by decide +kernel) (by decide +kernel)
    sBound350 matches350 check350 hQ hd
#print axioms exclude_350
private def F351 : Nat := 0x23e9210e164b96feb384f03e541ba9e3d6379bcd97dbc5baa5caa18f36eed349e754ff53cedbfba898d18333956f96e1b760dc8898db0c60aca1a2749a1468f10aec5dd0cadae7b59b270d375c3c503bfea7cb3b9c9f92550bd999f2b98b989f503194873abae3ab52691c6a58a68803984e19a519382cbfde766caa6200549e9cefc9786fb3ea1a334dead01ce7f04e85ebb2dca24fbf8911fe052228a89bcb95b4f987c2225bf8a0d5407f48c5be242b09ae4a9f78acccdcdd58974bc413c3f3e2d96a646ba6d47474bb5f2a10d497e30a32d3bf7a1dfadf5e2b63fd3ff27dd39625322b60fa0114403e46784ba5a6553374cd0ca7b43bc92e799ea9431047d91278e20a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T351 : Nat := 15178486401
private def S351 : Nat := 123201
private def exps351 : List (Nat × Nat) := [(3, 12), (13, 4)]
private def certs351 : List (Nat × Gap) := [(1,⟨rootFrom (F351*1) (3217226014 <<< 1185) 16, 56471, 62594, 80939, 89715⟩), (13,⟨rootFrom (F351*13) (2899968339 <<< 1187) 16, 42963, 59476, 57382, 79437⟩), (3,⟨rootFrom (F351*3) (2786199458 <<< 1186) 16, 13898, 60831, 19827, 86782⟩), (39,⟨rootFrom (F351*39) (2511446252 <<< 1188) 16, 36780, 101077, 17173, 47194⟩)]
private theorem check351 : (certs351.all fun (r,w) => w.check (F351*r) S351) = true := by decide +kernel
private theorem sBound351 : T351 < (S351+1)^2 := by decide +kernel
private theorem matches351 : (certs351.map Prod.fst) = cores (exps351.map Prod.fst) := by decide +kernel
private theorem T_eq_351 : divProd 351 = T351 := by decide +kernel
private theorem fact_351_checked : F351*T351 = factorial 351 := by
  change F351*T351 = factFrom 1 0 (300+51)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_351 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 351) : factorial 351/Q+1 ≠ y^2 := by
  rw [T_eq_351] at hd
  exact exclude exps351 certs351 fact_351_checked (by decide +kernel) (by decide +kernel)
    sBound351 matches351 check351 hQ hd
#print axioms exclude_351
private def F352 : Nat := 0x19d2424b7a4497b0c330cfc0576411a5e37dd9355623558d2e56fa039848ec8915d347bb3ed966879a64c25bc8ef4df4ac619c502021b7cfe1f95bd9f22bfbe5a1aba02fa12eec85d04c06669941fc6ff369cb0c1848296baaa460f540b8f09c7a4fc10e447cc863bde793a52ca90be0bc879c3d3dbfb0c0d54e09f54d2e4c3737bf92445428388b66c0bbad3488d39abdfdff9f0f9a05fcd9abccc8bf7f3e38a9019fcedbfb9b63511ac99a070a7bd33d5ccf1bd8df69d5bafbbc13370596be175cdad81393df331dc81dc77e15ab08fd1c797a3ec76323f96cef79476099f95d49cab53277eb18665fd4131d14c1bffdfecd9275d918f341db0d5e28c7d573fcec2c88de358cc80000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T352 : Nat := 1902199139467264
private def S352 : Nat := 43614208
private def exps352 : List (Nat × Nat) := [(2, 30), (11, 6)]
private def certs352 : List (Nat × Gap) := [(1,⟨rootFrom (F352*1) (2728092732 <<< 1181) 16, 3564442, 32832297, 1582505, 14576552⟩), (11,⟨rootFrom (F352*11) (2262014996 <<< 1183) 16, 15316735, 30511591, 7540676, 15021349⟩), (2,⟨rootFrom (F352*2) (3858105741 <<< 1181) 16, 18215547, 31267652, 16299995, 27979537⟩), (22,⟨rootFrom (F352*22) (3198972286 <<< 1183) 16, 25129468, 26028767, 21778971, 22558367⟩)]
private theorem check352 : (certs352.all fun (r,w) => w.check (F352*r) S352) = true := by decide +kernel
private theorem sBound352 : T352 < (S352+1)^2 := by decide +kernel
private theorem matches352 : (certs352.map Prod.fst) = cores (exps352.map Prod.fst) := by decide +kernel
private theorem T_eq_352 : divProd 352 = T352 := by decide +kernel
private theorem fact_352_checked : F352*T352 = factorial 352 := by
  change F352*T352 = factFrom 1 0 (300+52)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_352 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 352) : factorial 352/Q+1 ≠ y^2 := by
  rw [T_eq_352] at hd
  exact exclude exps352 certs352 fact_352_checked (by decide +kernel) (by decide +kernel)
    sBound352 matches352 check352 hQ hd
#print axioms exclude_352
private def F353 : Nat := 0xae7fecad37c92e5799e3aca62005bf04c03cd1a4627d7b0e400ee087cdc1a761ddfaea74fdf86b14bc4ad7f90c0df86453f7893dfb5925847129eaf2c4072e88a47b89a109274e8141fd5a4c994b8ed0e66c6d241d53a0cd3fba6c4e4133a16914d2dc53e5a580310f554e47e12b6c0973cbfa43dcbd2163f531e9ab99a53627b3f295dd5bf42cba4ff7518000b4007630e094dc638d3c61745ab50591238d5323e1be4490a29ee822d105b575ffa0f4f9e264917a7338285667e98e2198b8a9e2fdee5ff77413031f0e4a81534b3a30d7968f4ff9646f74d3c2e6ee2af5ec2552a8a810dccfa8080d8db07f684a2f683463d4ab7b82528d22c7b35b989b927a1f18e569b620c7047302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T353 : Nat := 353
private def S353 : Nat := 18
private def exps353 : List (Nat × Nat) := [(353, 1)]
private def certs353 : List (Nat × Gap) := [(1,⟨rootFrom (F353*1) (3545987721 <<< 1206) 16, 4, 11, 3, 8⟩), (353,⟨rootFrom (F353*353) (4163941289 <<< 1210) 16, 1, 2, 9, 17⟩)]
private theorem check353 : (certs353.all fun (r,w) => w.check (F353*r) S353) = true := by decide +kernel
private theorem sBound353 : T353 < (S353+1)^2 := by decide +kernel
private theorem matches353 : (certs353.map Prod.fst) = cores (exps353.map Prod.fst) := by decide +kernel
private theorem T_eq_353 : divProd 353 = T353 := by decide +kernel
private theorem fact_353_checked : F353*T353 = factorial 353 := by
  change F353*T353 = factFrom 1 0 (300+53)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_353 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 353) : factorial 353/Q+1 ≠ y^2 := by
  rw [T_eq_353] at hd
  exact exclude exps353 certs353 fact_353_checked (by decide +kernel) (by decide +kernel)
    sBound353 matches353 check353 hQ hd
#print axioms exclude_353
private def F354 : Nat := 0x5affe6aa5cc721012c28419001d3399059407d6e7b1887f954e1604a536458127d8e280d71e3ab7bec6529dcadf89098b5fdd4a63686e54ed39c75af54689ede3e7c14e1070b15c2e3263be8264ff50fb644ea7e5ce9a67c37fe3ac647922d180000c2517d30a64fefd8eb2629a631b2a23a737aa633e31d540556fffa314373ac1b4bebe6e2221d7bfe7bca45a43799810a4b8183b4dc8c47a13046ed85b6b9f1f2744ca0a5d92c5f977c8481510112db3b4215ac584d93d89868782d6980571040d1eb6b4d8972327c52459359761c52203da3b4ef8b8abee9aae2fec406ad2b5c2046152394281e2748febc4752d336d884e215e5c66c94e1fde2e6995f3c109b6805473b0434400000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T354 : Nat := 15704099856
private def S354 : Nat := 125316
private def exps354 : List (Nat × Nat) := [(2, 4), (3, 4), (59, 4)]
private def certs354 : List (Nat × Gap) := [(1,⟨rootFrom (F354*1) (2560705607 <<< 1198) 16, 72921, 85286, 77633, 90797⟩), (59,⟨rootFrom (F354*59) (2458644123 <<< 1201) 16, 43295, 113719, 16634, 43691⟩), (3,⟨rootFrom (F354*3) (2217636107 <<< 1199) 16, 28126, 62585, 56101, 124834⟩), (177,⟨rootFrom (F354*177) (4258496538 <<< 1201) 16, 9259, 33641, 27747, 100814⟩), (2,⟨rootFrom (F354*2) (3621384598 <<< 1198) 16, 103478, 117333, 40129, 45502⟩), (118,⟨rootFrom (F354*118) (3477047863 <<< 1201) 16, 95293, 100632, 47941, 50627⟩), (6,⟨rootFrom (F354*6) (3136211059 <<< 1199) 16, 14429, 125270, 22, 191⟩), (354,⟨rootFrom (F354*354) (3011211780 <<< 1202) 16, 11775, 24592, 55903, 116753⟩)]
private theorem check354 : (certs354.all fun (r,w) => w.check (F354*r) S354) = true := by decide +kernel
private theorem sBound354 : T354 < (S354+1)^2 := by decide +kernel
private theorem matches354 : (certs354.map Prod.fst) = cores (exps354.map Prod.fst) := by decide +kernel
private theorem T_eq_354 : divProd 354 = T354 := by decide +kernel
private theorem fact_354_checked : F354*T354 = factorial 354 := by
  change F354*T354 = factFrom 1 0 (300+54)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_354 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 354) : factorial 354/Q+1 ≠ y^2 := by
  rw [T_eq_354] at hd
  exact exclude exps354 certs354 fact_354_checked (by decide +kernel) (by decide +kernel)
    sBound354 matches354 check354 hQ hd
#print axioms exclude_354
private def F355 : Nat := 0xeff0e11a6a418ed364f29e2dde2f05b0fbbbd4858dc22f0be77bf0203b51d54dbae0d7150640616f97ee760107f8f4b756d06b152fdb73a34ca96b0accbe2de7f43d8a490435779d14299f36175bdd9620716d370cc3a651352d4f7afe546e0142d033ecaad6e2aee804cbc190105aa790f102471a88e750c04f1d9c97342aac428f04f96a801f81dfadd7c40603c3fe192535ca8e176704e5dac382feda891a2518950acbf2724f0bae90b06fccc625c29dbeefe69309a110a2a8089f4fbf50503cb8b344d58c5f8803dec5e4908f71d173d7078f85d325dccc8d690d5bf0b8f9e38032d085883690e0ea8f01f6d14982503b9bdc191e0cfbb47f3946b9348ef6437d34a0f88d256fa5ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T355 : Nat := 126025
private def S355 : Nat := 355
private def exps355 : List (Nat × Nat) := [(5, 2), (71, 2)]
private def certs355 : List (Nat × Gap) := [(1,⟨rootFrom (F355*1) (4158072447 <<< 1210) 16, 164, 305, 57, 106⟩), (71,⟨rootFrom (F355*71) (2189783826 <<< 1214) 16, 37, 68, 191, 351⟩), (5,⟨rootFrom (F355*5) (2324433162 <<< 1212) 16, 5, 29, 59, 342⟩), (355,⟨rootFrom (F355*355) (2448252745 <<< 1215) 16, 120, 353, 17, 50⟩)]
private theorem check355 : (certs355.all fun (r,w) => w.check (F355*r) S355) = true := by decide +kernel
private theorem sBound355 : T355 < (S355+1)^2 := by decide +kernel
private theorem matches355 : (certs355.map Prod.fst) = cores (exps355.map Prod.fst) := by decide +kernel
private theorem T_eq_355 : divProd 355 = T355 := by decide +kernel
private theorem fact_355_checked : F355*T355 = factorial 355 := by
  change F355*T355 = factFrom 1 0 (300+55)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_355 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 355) : factorial 355/Q+1 ≠ y^2 := by
  rw [T_eq_355] at hd
  exact exclude exps355 certs355 fact_355_checked (by decide +kernel) (by decide +kernel)
    sBound355 matches355 check355 hQ hd
#print axioms exclude_355
private def F356 : Nat := 0xee9847c75aa6daa399a21d8181ceab67fa31332969fce51954242c41804fbb5e627b37388528f4a706eae420c65ed1222aeba32b78a802c0342d18ef4e68fa41cd8a1f6228bd7f5f2d4d031fa18898514b8c6c5463460cf4fa55a4a0321693f3dea7b4d85bb15f98fc7f042630f770f69a99025908a403ccc1d918419dd02adc99bad250ffddaac9a6b11d920e222b3dd169cf94c3c5b18c8308af1bb3acf6b0d56f70fe8bb42bbb9e644ac66d01def2a021f48718e057194365f4144a2544507db66afeb6d0bd17b0f5395d3a6060a653937678baed9bb9ca7d60d94c912e6eccd6fabc03dfdbbb346373b2ae7ca45d718dd6ec67438860315b52e321211e62b2e1dfcf50607c2dbc73d0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T356 : Nat := 45118016
private def S356 : Nat := 6716
private def exps356 : List (Nat × Nat) := [(2, 6), (89, 3)]
private def certs356 : List (Nat × Gap) := [(1,⟨rootFrom (F356*1) (4146392469 <<< 1210) 16, 311, 1981, 1052, 6701⟩), (89,⟨rootFrom (F356*89) (2444811770 <<< 1214) 16, 2616, 3917, 2429, 3637⟩), (2,⟨rootFrom (F356*2) (2931942232 <<< 1211) 16, 362, 3697, 315, 3217⟩), (178,⟨rootFrom (F356*178) (3457485962 <<< 1214) 16, 768, 3899, 755, 3833⟩)]
private theorem check356 : (certs356.all fun (r,w) => w.check (F356*r) S356) = true := by decide +kernel
private theorem sBound356 : T356 < (S356+1)^2 := by decide +kernel
private theorem matches356 : (certs356.map Prod.fst) = cores (exps356.map Prod.fst) := by decide +kernel
private theorem T_eq_356 : divProd 356 = T356 := by decide +kernel
private theorem fact_356_checked : F356*T356 = factorial 356 := by
  change F356*T356 = factFrom 1 0 (300+56)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_356 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 356) : factorial 356/Q+1 ≠ y^2 := by
  rw [T_eq_356] at hd
  exact exclude exps356 certs356 fact_356_checked (by decide +kernel) (by decide +kernel)
    sBound356 matches356 check356 hQ hd
#print axioms exclude_356
private def F357 : Nat := 0xec986fe8081c7a83c54472b8b3b82da2df83694f0633515e43ea06b4ef9f659ca78d86ad18535b38d5b1eae6d7e46fa61ef2b3e4e0b6f17f082bb0941b1a2bb113f62c793f76093f793ecfc1f07088b9c9b78f6bb8ebc01552e51d4560468fbf172aa1efea3120f50c452e8de15e31dac773f33f5fcb3c4ceea7f432b8f17942170829e69345b4c9e6d440e2ca9c989c6315d995e48f18e7f674f45ec5191c35b0f0b2973519fa96376476c2bf27bb9ebd6da9d92cafe909eb94816d77a004f93840d810c6ac8e53bab9607d37fe79d898df4427f51da2aa2aff3f492bd19d7430dea9e25e9376fea6e77d30455af63b1d49d996995481911d30fee8891d86f6461cc45726c16a040c1970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T357 : Nat := 16243247601
private def S357 : Nat := 127449
private def exps357 : List (Nat × Nat) := [(3, 4), (7, 4), (17, 4)]
private def certs357 : List (Nat × Gap) := [(1,⟨rootFrom (F357*1) (4128982857 <<< 1210) 16, 109099, 113847, 75850, 79151⟩), (17,⟨rootFrom (F357*17) (4256058112 <<< 1212) 16, 41357, 107854, 21529, 56145⟩), (7,⟨rootFrom (F357*7) (2731065452 <<< 1212) 16, 60027, 87236, 33101, 48105⟩), (119,⟨rootFrom (F357*119) (2815117832 <<< 1214) 16, 4335, 4768, 114442, 125873⟩), (3,⟨rootFrom (F357*3) (3575804046 <<< 1211) 16, 93783, 116395, 61669, 76538⟩), (51,⟨rootFrom (F357*51) (3685854445 <<< 1213) 16, 16398, 78707, 25079, 120374⟩), (21,⟨rootFrom (F357*21) (2365172061 <<< 1213) 16, 77382, 99431, 99071, 127300⟩), (357,⟨rootFrom (F357*357) (2437963558 <<< 1215) 16, 101523, 117860, 33812, 39253⟩)]
private theorem check357 : (certs357.all fun (r,w) => w.check (F357*r) S357) = true := by decide +kernel
private theorem sBound357 : T357 < (S357+1)^2 := by decide +kernel
private theorem matches357 : (certs357.map Prod.fst) = cores (exps357.map Prod.fst) := by decide +kernel
private theorem T_eq_357 : divProd 357 = T357 := by decide +kernel
private theorem fact_357_checked : F357*T357 = factorial 357 := by
  change F357*T357 = factFrom 1 0 (300+57)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_357 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 357) : factorial 357/Q+1 ≠ y^2 := by
  rw [T_eq_357] at hd
  exact exclude exps357 certs357 fact_357_checked (by decide +kernel) (by decide +kernel)
    sBound357 matches357 check357 hQ hd
#print axioms exclude_357
private def F358 : Nat := 0x27fd8e8e3f8d35fc0689feb2902798d1e54c69834c5e9ad84ee7de6c058f46ce4b825612000faa6019ccf0fe7ccde47bbdd4abce3e6d7f3f2d0ac761240a81a5c4a607753bcf2e52e7b158f85c98f8a59b558fe0e74e1370b68fd7e6835a21b7bb9d23c2d08a46277f1197611b59a98b1f2e5918d10e644972b0593d278b17e36234a3ea8d02ff8990d5f1ffb60d7080c213d6f89ca1846d55a8748c74e31fbffb2bf39aef357abf7c1eb5ca208618f18dc941ad8a8bd42385858d78dcbb28d35f66bb2a0e83e1438b54102b3fec4efc7ac09fd8f4a9afda09d6666b4c95ece804f5e2e745081abe247f5bbb22e9a178959eca638d5fa0c1e5665ff72ccb0fb4998d474b268d3729090463ce075e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T358 : Nat := 128164
private def S358 : Nat := 358
private def exps358 : List (Nat × Nat) := [(2, 2), (179, 2)]
private def certs358 : List (Nat × Gap) := [(1,⟨rootFrom (F358*1) (3395064700 <<< 1223) 16, 263, 349, 52, 69⟩), (179,⟨rootFrom (F358*179) (2838929371 <<< 1227) 16, 101, 147, 213, 310⟩), (2,⟨rootFrom (F358*2) (2400673272 <<< 1224) 16, 41, 240, 34, 199⟩), (358,⟨rootFrom (F358*358) (4014852418 <<< 1227) 16, 8, 11, 259, 356⟩)]
private theorem check358 : (certs358.all fun (r,w) => w.check (F358*r) S358) = true := by decide +kernel
private theorem sBound358 : T358 < (S358+1)^2 := by decide +kernel
private theorem matches358 : (certs358.map Prod.fst) = cores (exps358.map Prod.fst) := by decide +kernel
private theorem T_eq_358 : divProd 358 = T358 := by decide +kernel
private theorem fact_358_checked : F358*T358 = factorial 358 := by
  change F358*T358 = factFrom 1 0 (300+58)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_358 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 358) : factorial 358/Q+1 ≠ y^2 := by
  rw [T_eq_358] at hd
  exact exclude exps358 certs358 fact_358_checked (by decide +kernel) (by decide +kernel)
    sBound358 matches358 check358 hQ hd
#print axioms exclude_358
theorem band_349_359 {n Q y : Nat} (lo : 349 ≤ n) (hi : n < 359) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn349 : n=349
  · subst n; exact exclude_349 hQ hd
  by_cases hn350 : n=350
  · subst n; exact exclude_350 hQ hd
  by_cases hn351 : n=351
  · subst n; exact exclude_351 hQ hd
  by_cases hn352 : n=352
  · subst n; exact exclude_352 hQ hd
  by_cases hn353 : n=353
  · subst n; exact exclude_353 hQ hd
  by_cases hn354 : n=354
  · subst n; exact exclude_354 hQ hd
  by_cases hn355 : n=355
  · subst n; exact exclude_355 hQ hd
  by_cases hn356 : n=356
  · subst n; exact exclude_356 hQ hd
  by_cases hn357 : n=357
  · subst n; exact exclude_357 hQ hd
  by_cases hn358 : n=358
  · subst n; exact exclude_358 hQ hd
  omega
end KihelFarey
