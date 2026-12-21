module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F339 : Nat := 0x1fba9c2758358e2607025b0bd478102a133efcfd7cc59e5bd646ffb548fe0de2d589704e3e7038fe2c3454913131f4692fd9b8ef33923f4afb5a020fd177e4f376ddb6b4e6bca147dec3959c60a14ac7766d3ba5b49777f7418ad4ef7f65961091fd2ba1608f182ac9e5de3e8b1b828c4f3e1c4f43481b186a388f23ddf43bd912b69fc85adfc6869390a1400ed2627667171a200225cb899b3d91da9fadad5dc9254117815098f1adaa23e89daed4128d4d439684bd4cee9b2debb03a17f26ab84387677ba62657ac1bc0964a9c9dea453bacad7142d64991a6c2bf9f454aee23f1b8b5e6940c7a069e5f773e2cfceeacbfb7368571caae75b71814400000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T339 : Nat := 114921
private def S339 : Nat := 339
private def exps339 : List (Nat × Nat) := [(3, 2), (113, 2)]
private def certs339 : List (Nat × Gap) := [(1,⟨rootFrom (F339*1) (3024110748 <<< 1143) 16, 253, 328, 27, 35⟩), (113,⟨rootFrom (F339*113) (4018342276 <<< 1146) 16, 91, 251, 62, 171⟩), (3,⟨rootFrom (F339*3) (2618956732 <<< 1144) 16, 266, 337, 15, 19⟩), (339,⟨rootFrom (F339*339) (3479986492 <<< 1147) 16, 23, 246, 13, 139⟩)]
private theorem check339 : (certs339.all fun (r,w) => w.check (F339*r) S339) = true := by decide +kernel
private theorem sBound339 : T339 < (S339+1)^2 := by decide +kernel
private theorem matches339 : (certs339.map Prod.fst) = cores (exps339.map Prod.fst) := by decide +kernel
private theorem T_eq_339 : divProd 339 = T339 := by decide +kernel
private theorem fact_339_checked : F339*T339 = factorial 339 := by
  change F339*T339 = factFrom 1 0 (300+39)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_339 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 339) : factorial 339/Q+1 ≠ y^2 := by
  rw [T_eq_339] at hd
  exact exclude exps339 certs339 fact_339_checked (by decide +kernel) (by decide +kernel)
    sBound339 matches339 check339 hQ hd
#print axioms exclude_339
private def F340 : Nat := 0xd76d561523d432bbdf64d33eddcf816f308184309017e8405085ec60d109a2961a182ae5e0386c831b1ee47da1be51765ba4fcdac7455cd026399bf8c82256f19555f0422b1dca2394b251ac7774e8587c20ed78af0bfa52464b038d6c1be456dabfb0ed507b7b5d1501349655813374cf0cd375177bb04cad4088e21b450be010eeb56da36bb013045946603b72c7d10ff0d4b17c847ee586f31a581ee3649f4fcc2572cc6e96f4c9206320ffd720be032606005d7a166037e8716593eb9b8aa1875132032c1ff1e89368e4d26da75d80278f05bf547fd98a17d49578b7cc9b12afba6fe34e3576a3be5f5e30f4287012f14205c28e966e9e65000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T340 : Nat := 1544804416000000
private def S340 : Nat := 39304000
private def exps340 : List (Nat × Nat) := [(2, 12), (5, 6), (17, 6)]
private def certs340 : List (Nat × Gap) := [(1,⟨rootFrom (F340*1) (3939943926 <<< 1130) 16, 19221811, 37484879, 8805408, 17171621⟩), (17,⟨rootFrom (F340*17) (4061201242 <<< 1132) 16, 25387191, 36822589, 21840574, 31678435⟩), (5,⟨rootFrom (F340*5) (2202495612 <<< 1132) 16, 23217300, 35700859, 22733839, 34957449⟩), (85,⟨rootFrom (F340*85) (2270280512 <<< 1134) 16, 16393911, 21685031, 20309798, 26864767⟩), (2,⟨rootFrom (F340*2) (2785961068 <<< 1131) 16, 14001686, 23104615, 18568217, 30639989⟩), (34,⟨rootFrom (F340*34) (2871702938 <<< 1133) 16, 10440781, 17049430, 20145624, 32897099⟩), (10,⟨rootFrom (F340*10) (3114799165 <<< 1132) 16, 8447534, 9311569, 30795059, 33944855⟩), (170,⟨rootFrom (F340*170) (3210661490 <<< 1134) 16, 11304768, 11788481, 31923905, 33289878⟩)]
private theorem check340 : (certs340.all fun (r,w) => w.check (F340*r) S340) = true := by decide +kernel
private theorem sBound340 : T340 < (S340+1)^2 := by decide +kernel
private theorem matches340 : (certs340.map Prod.fst) = cores (exps340.map Prod.fst) := by decide +kernel
private theorem T_eq_340 : divProd 340 = T340 := by decide +kernel
private theorem fact_340_checked : F340*T340 = factorial 340 := by
  change F340*T340 = factFrom 1 0 (300+40)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_340 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 340) : factorial 340/Q+1 ≠ y^2 := by
  rw [T_eq_340] at hd
  exact exclude exps340 certs340 fact_340_checked (by decide +kernel) (by decide +kernel)
    sBound340 matches340 check340 hQ hd
#print axioms exclude_340
private def F341 : Nat := 0x3779ad1622bb83604404a121605cfe525c38d385ae9efc57f0b5e14e334d1ec7c37c98e7be464e3c5b1be4c8a1574ad00bf514804019ef7bd33dfbbdf6e638e0e061acc3877388b2d063dec6b14618fab357fddaef50697773b7cc560380ad83e2f418e190207959aecf76fb5477819f44d5a5aad21d10e3909cb37df280fbd9494aa0de6df16b20e3bf9f51ded8222991be851e53ae20067a78be6daa7e78d0a79ccec03f60e47d410d312f5cbdfd478e914c1b593419dc1f2ea950fd651282fff2471ab0e8f542513d89755f687b078f91f48b5335c93b40e1c4a229145d1003b501c5a309a30b1483a8f2976bd637dd9e98080f0030b7b1ef400a94b9000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T341 : Nat := 116281
private def S341 : Nat := 341
private def exps341 : List (Nat × Nat) := [(11, 2), (31, 2)]
private def certs341 : List (Nat × Gap) := [(1,⟨rootFrom (F341*1) (3998708019 <<< 1151) 16, 277, 336, 108, 131⟩), (31,⟨rootFrom (F341*31) (2782983001 <<< 1154) 16, 9, 146, 14, 227⟩), (11,⟨rootFrom (F341*11) (3315553537 <<< 1153) 16, 15, 149, 29, 288⟩), (341,⟨rootFrom (F341*341) (2307527603 <<< 1156) 16, 10, 71, 41, 291⟩)]
private theorem check341 : (certs341.all fun (r,w) => w.check (F341*r) S341) = true := by decide +kernel
private theorem sBound341 : T341 < (S341+1)^2 := by decide +kernel
private theorem matches341 : (certs341.map Prod.fst) = cores (exps341.map Prod.fst) := by decide +kernel
private theorem T_eq_341 : divProd 341 = T341 := by decide +kernel
private theorem fact_341_checked : F341*T341 = factorial 341 := by
  change F341*T341 = factFrom 1 0 (300+41)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_341 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 341) : factorial 341/Q+1 ≠ y^2 := by
  rw [T_eq_341] at hd
  exact exclude exps341 certs341 fact_341_checked (by decide +kernel) (by decide +kernel)
    sBound341 matches341 check341 hQ hd
#print axioms exclude_341
private def F342 : Nat := 0x172194ec15929a280d360dcfb4206409faec22c9137f7647e8f8c7133f030376deff2f68901bfaba408aff254b317b0628e897d28ca21a828a47dd10225cf3e8630e3177690dccd22ac4ed85cc9a2274a16f1c08371fcf80e2304e8da2685aa574a022eddd1c75b7d60a1fe92319650243edc86b78796100512cecfa0c5ffa48c66cc4a4801b0365af1353c7bd58a20a20fe425d74e8ff36dfb94c69b93901250c757f39e1f15f8da3ee496f3cfca4f37e08019118f558a5f4e0519b642d647eb9a15a739b91af89e8cbbf7f345e8ba09d17c1ef246a2b42565fb456bab19d05b7b88a3eb83617ac30919c84980fa4a7546f436d8dfc94feb4d3cc180000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T342 : Nat := 1600135042849344
private def S342 : Nat := 40001688
private def exps342 : List (Nat × Nat) := [(2, 6), (3, 12), (19, 6)]
private def certs342 : List (Nat × Gap) := [(1,⟨rootFrom (F342*1) (2582074421 <<< 1139) 16, 11548329, 26057108, 15375788, 34693207⟩), (19,⟨rootFrom (F342*19) (2813750367 <<< 1141) 16, 22069156, 29701291, 20486951, 27571915⟩), (3,⟨rootFrom (F342*3) (2236142043 <<< 1140) 16, 2557203, 11257885, 6933994, 30526363⟩), (57,⟨rootFrom (F342*57) (2436779298 <<< 1142) 16, 13632364, 30353703, 12567963, 27983717⟩), (2,⟨rootFrom (F342*2) (3651604666 <<< 1139) 16, 32881305, 35134556, 9304256, 9941847⟩), (38,⟨rootFrom (F342*38) (3979243930 <<< 1141) 16, 2933990, 24933049, 2041939, 17352399⟩), (6,⟨rootFrom (F342*6) (3162382405 <<< 1140) 16, 25490933, 25972387, 26757236, 27262607⟩), (114,⟨rootFrom (F342*114) (3446126331 <<< 1142) 16, 33273766, 34490793, 7381937, 7651940⟩)]
private theorem check342 : (certs342.all fun (r,w) => w.check (F342*r) S342) = true := by decide +kernel
private theorem sBound342 : T342 < (S342+1)^2 := by decide +kernel
private theorem matches342 : (certs342.map Prod.fst) = cores (exps342.map Prod.fst) := by decide +kernel
private theorem T_eq_342 : divProd 342 = T342 := by decide +kernel
private theorem fact_342_checked : F342*T342 = factorial 342 := by
  change F342*T342 = factFrom 1 0 (300+42)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_342 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 342) : factorial 342/Q+1 ≠ y^2 := by
  rw [T_eq_342] at hd
  exact exclude exps342 certs342 fact_342_checked (by decide +kernel) (by decide +kernel)
    sBound342 matches342 check342 hQ hd
#print axioms exclude_342
private def F343 : Nat := 0x6224ac46f934883613f2f2c6fd1fa1e034f90a2165c8d2cd1929ed3a586267d8b15b606f70413fdcd435009181c9e51bc91aae39313fd2d69ce371ec29ec6eb8228ff9c1197d10d81290fed417fe1b2aa8a2201f0842a495908579d0eabc3e8e04981b8d5be7b6239c80b63c0457325c9aefd0363f4314bc9f84446c6645746896556df44b46c6945367653c39faa8584013184ace5b8fd41dcd7776daa752e388c25062c7378659f54edf03c24aba5c15cf0abab223ba6e527941efbd671e44c5d3e77d539b5be2c57c48bb155c0036c23fa58736d6a8fa967760ae01a1b3148f00a58d2c9eb020f026caf8973b31667a4183d64f9466c6de2e6a481800407a000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T343 : Nat := 117649
private def S343 : Nat := 343
private def exps343 : List (Nat × Nat) := [(7, 6)]
private def certs343 : List (Nat × Gap) := [(1,⟨rootFrom (F343*1) (2659316968 <<< 1160) 16, 15, 52, 88, 305⟩), (7,⟨rootFrom (F343*7) (3517945678 <<< 1161) 16, 321, 328, 46, 47⟩)]
private theorem check343 : (certs343.all fun (r,w) => w.check (F343*r) S343) = true := by decide +kernel
private theorem sBound343 : T343 < (S343+1)^2 := by decide +kernel
private theorem matches343 : (certs343.map Prod.fst) = cores (exps343.map Prod.fst) := by decide +kernel
private theorem T_eq_343 : divProd 343 = T343 := by decide +kernel
private theorem fact_343_checked : F343*T343 = factorial 343 := by
  change F343*T343 = factFrom 1 0 (300+43)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_343 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 343) : factorial 343/Q+1 ≠ y^2 := by
  rw [T_eq_343] at hd
  exact exclude exps343 certs343 fact_343_checked (by decide +kernel) (by decide +kernel)
    sBound343 matches343 check343 hQ hd
#print axioms exclude_343
private def F344 : Nat := 0x489ce20f5de1a9373cae54ee24c5b89a4b0e2c91eefedd5226c9dc2ff0e9a1b376c3430fdc264b590370d6125160a392e21dc15e9e27ed23ded3b88abf015d42ca2428cdf723096a2c7c72d48985e30b9cfa2fefce71fe517917949e19dccef220754906af8dfea7750abcd365298bf66e57f4156bfecb612f9496473cadbcea5272a30bfdc1b2a826feb232a72ec42be34a1dd550acc234561467b23dcb839426601e793eb7e4659c86da493c70fa83b33457b2d4233be2f10653ab65cc7e473253e5dfb8f6b49c94863e9b8d77fbbf404580d527afa235f9483ffe74220ddbd1fffe6e87db2875690b1fd794ccc2749a903044554db410827ed8058595bb5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T344 : Nat := 14003408896
private def S344 : Nat := 118336
private def exps344 : List (Nat × Nat) := [(2, 12), (43, 4)]
private def certs344 : List (Nat × Gap) := [(1,⟨rootFrom (F344*1) (2287423316 <<< 1156) 16, 69377, 72888, 84849, 89143⟩), (43,⟨rootFrom (F344*43) (3749909443 <<< 1158) 16, 15911, 81572, 13931, 71421⟩), (2,⟨rootFrom (F344*2) (3234905076 <<< 1156) 16, 24475, 88799, 23999, 87072⟩), (86,⟨rootFrom (F344*86) (2651586396 <<< 1159) 16, 9885, 109784, 7859, 87283⟩)]
private theorem check344 : (certs344.all fun (r,w) => w.check (F344*r) S344) = true := by decide +kernel
private theorem sBound344 : T344 < (S344+1)^2 := by decide +kernel
private theorem matches344 : (certs344.map Prod.fst) = cores (exps344.map Prod.fst) := by decide +kernel
private theorem T_eq_344 : divProd 344 = T344 := by decide +kernel
private theorem fact_344_checked : F344*T344 = factorial 344 := by
  change F344*T344 = factFrom 1 0 (300+44)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_344 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 344) : factorial 344/Q+1 ≠ y^2 := by
  rw [T_eq_344] at hd
  exact exclude exps344 certs344 fact_344_checked (by decide +kernel) (by decide +kernel)
    sBound344 matches344 check344 hQ hd
#print axioms exclude_344
private def F345 : Nat := 0x60ba3bc799ba2b29b25e15dfaad0a6dc6f81656b7dfe4af1daf3cf391bc5fdce8d937c4792d34f7bd94d1fcfa723089b898793780da22442db6f6d8876d497e93107973e34f9b69e8fb262fc27f1613e359602937a760c568909413e7f18ee0bb6b0b3ce30e64858b1e36f066eb1edb5136e1a8c1373dcefec8f0b317785bf07c26f1a95e4bf87568b8b5231ea6b56f7fa0744dcd2c9ef2eb3027d7b62f723f03a858dca3bb1ff9cda41cc4e211442f065615e751d8320ae155d8cae9264afed5100e97c4b5449f7ea0e7752dd480537457268e3846e56e4b8c852c801ea0781671c20a1921d911f8895af02b1651e315d6051784a0ab0e24151cc7fe700fb70000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T345 : Nat := 14166950625
private def S345 : Nat := 119025
private def exps345 : List (Nat × Nat) := [(3, 4), (5, 4), (23, 4)]
private def certs345 : List (Nat × Gap) := [(1,⟨rootFrom (F345*1) (2640066117 <<< 1160) 16, 71819, 101043, 61431, 86428⟩), (23,⟨rootFrom (F345*23) (3165328077 <<< 1162) 16, 9013, 26599, 39268, 115887⟩), (5,⟨rootFrom (F345*5) (2951683652 <<< 1161) 16, 24299, 68461, 18531, 52210⟩), (115,⟨rootFrom (F345*115) (3538944376 <<< 1163) 16, 7982, 102291, 1315, 16852⟩), (3,⟨rootFrom (F345*3) (2286364325 <<< 1161) 16, 106441, 113074, 40808, 43351⟩), (69,⟨rootFrom (F345*69) (2741254526 <<< 1163) 16, 43003, 83412, 23524, 45629⟩), (15,⟨rootFrom (F345*15) (2556233026 <<< 1162) 16, 6162, 70999, 4327, 49856⟩), (345,⟨rootFrom (F345*345) (3064815732 <<< 1164) 16, 71300, 85477, 38313, 45931⟩)]
private theorem check345 : (certs345.all fun (r,w) => w.check (F345*r) S345) = true := by decide +kernel
private theorem sBound345 : T345 < (S345+1)^2 := by decide +kernel
private theorem matches345 : (certs345.map Prod.fst) = cores (exps345.map Prod.fst) := by decide +kernel
private theorem T_eq_345 : divProd 345 = T345 := by decide +kernel
private theorem fact_345_checked : F345*T345 = factorial 345 := by
  change F345*T345 = factFrom 1 0 (300+45)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_345 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 345) : factorial 345/Q+1 ≠ y^2 := by
  rw [T_eq_345] at hd
  exact exclude exps345 certs345 fact_345_checked (by decide +kernel) (by decide +kernel)
    sBound345 matches345 check345 hQ hd
#print axioms exclude_345
private def F346 : Nat := 0xec107329ba15b2f71d7ea2411d469bff348aa186ba8a8def2e495d25fa9e9e5eb91bfc79e66d876802cc348a4e63f80ed398068f3af8708de039be7b57ebc664b331c3ca79ff0ed4e51473d1883f2cb9be1e31f022be305c7913447f68729b14625e3ee975cae020c50edfcfebefefe4aa44bfb98f151735942e4ad311b64d35c037f746a83a3063a4f6621c1ca3e9dd4c932143513158432faf8c56d254dfd3e0d46f70fb82202c42698412ce6b1699a03e139b35853247c2dc092c731d7edebcc903993e498d82f1e7f67b4f4886144d8895791767d4a0e7980674c2c25a913549caf73182be13992fccfa607a16d5777ce7caf1e5cd9f942a3cbfda7b3ef414a898000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T346 : Nat := 119716
private def S346 : Nat := 346
private def exps346 : List (Nat × Nat) := [(2, 2), (173, 2)]
private def certs346 : List (Nat × Gap) := [(1,⟨rootFrom (F346*1) (4124345090 <<< 1172) 16, 97, 99, 243, 248⟩), (173,⟨rootFrom (F346*173) (3390455629 <<< 1176) 16, 68, 305, 33, 148⟩), (2,⟨rootFrom (F346*2) (2916352381 <<< 1173) 16, 1, 232, 1, 231⟩), (346,⟨rootFrom (F346*346) (2397414167 <<< 1177) 16, 56, 303, 39, 211⟩)]
private theorem check346 : (certs346.all fun (r,w) => w.check (F346*r) S346) = true := by decide +kernel
private theorem sBound346 : T346 < (S346+1)^2 := by decide +kernel
private theorem matches346 : (certs346.map Prod.fst) = cores (exps346.map Prod.fst) := by decide +kernel
private theorem T_eq_346 : divProd 346 = T346 := by decide +kernel
private theorem fact_346_checked : F346*T346 = factorial 346 := by
  change F346*T346 = factFrom 1 0 (300+46)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_346 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 346) : factorial 346/Q+1 ≠ y^2 := by
  rw [T_eq_346] at hd
  exact exclude exps346 certs346 fact_346_checked (by decide +kernel) (by decide +kernel)
    sBound346 matches346 check346 hQ hd
#print axioms exclude_346
private def F347 : Nat := 0x1af393c9ee530cb5f711ce71cba1e8fce7c568d78409a41ae3ea97bebf483e884405ca3801d716c2d7bbc4ea9f59a958df57de15b7c54fc7aeaecfb7908676df4cb66940bca426f73de4710616dc6870f7ccee0710d37340fac1bb64c4d27fa518880f1242f708cd35c785fcfac99d853d1187dca52e322d99ba36026f886e7a284153bf04e25eb8cc5c322d022415ca0847573ef1c3d079f1b07c978494f92aee6df8f627f2f800d59810786ea9996d4b9bbe588b210440d1e7039b1f6788d559913a256dacc1444872d1f3cd8a0170cee71d42ba7456765bd8eb12b22154fb8e93bc086f5ad387f8500558c0e6485de09b966dbb5492d51d583f7e0e676cacb960cc94960000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T347 : Nat := 347
private def S347 : Nat := 18
private def exps347 : List (Nat × Nat) := [(347, 1)]
private def certs347 : List (Nat × Gap) := [(1,⟨rootFrom (F347*1) (2787155080 <<< 1181) 16, 0, 1, 1, 18⟩), (347,⟨rootFrom (F347*347) (3244934155 <<< 1185) 16, 9, 13, 7, 10⟩)]
private theorem check347 : (certs347.all fun (r,w) => w.check (F347*r) S347) = true := by decide +kernel
private theorem sBound347 : T347 < (S347+1)^2 := by decide +kernel
private theorem matches347 : (certs347.map Prod.fst) = cores (exps347.map Prod.fst) := by decide +kernel
private theorem T_eq_347 : divProd 347 = T347 := by decide +kernel
private theorem fact_347_checked : F347*T347 = factorial 347 := by
  change F347*T347 = factFrom 1 0 (300+47)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_347 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 347) : factorial 347/Q+1 ≠ y^2 := by
  rw [T_eq_347] at hd
  exact exclude exps347 certs347 fact_347_checked (by decide +kernel) (by decide +kernel)
    sBound347 matches347 check347 hQ hd
#print axioms exclude_347
private def F348 : Nat := 0x7deb9648bc0daa955562abef8e20ebd8c0d20c68307f998265e7176b2322a77e6a94646863ec060aa9e89cd4962193af8212b2c14369b13e18ff1147f30a116412a306c808f2ba8a1e03f3008f167b23fb09a65e9ce9c563668abd5c844cd1cf8d9d932dcb749613dfabc482424cb351ab35446bd9b2b5f0b19da564ee15966231436e0203abe4762b57a8a16191b5c80cd396a050d97b92f856a9a368b62556207b2dfdb8e3ce26993c2232678059906149ec754756098df07659e3f8ab1fc3242e0177ffee99dedad1cd3b566cdd10aee588fab8f6a4fce97f2157e30b71a1ebf2f3ab87b3d59c37c564605628c6d0e0b0e9abb3b7d4c3c77031c9ab38b784a0f80000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T348 : Nat := 1776132919332864
private def S348 : Nat := 42144192
private def exps348 : List (Nat × Nat) := [(2, 12), (3, 6), (29, 6)]
private def certs348 : List (Nat × Gap) := [(1,⟨rootFrom (F348*1) (3012226936 <<< 1164) 16, 4983961, 9845783, 20317336, 40136767⟩), (29,⟨rootFrom (F348*29) (4055334622 <<< 1166) 16, 848957, 8009659, 4093747, 38623296⟩), (3,⟨rootFrom (F348*3) (2608665049 <<< 1165) 16, 9444021, 24005669, 12811691, 32565918⟩), (87,⟨rootFrom (F348*87) (3512022804 <<< 1167) 16, 28505183, 31086805, 34853064, 38009593⟩), (2,⟨rootFrom (F348*2) (4259932186 <<< 1164) 16, 7973783, 42051402, 4426614, 23344669⟩), (58,⟨rootFrom (F348*58) (2867554611 <<< 1167) 16, 16535543, 20877189, 24293832, 30672529⟩), (6,⟨rootFrom (F348*6) (3689209492 <<< 1165) 16, 5886101, 8253992, 25794676, 36171491⟩), (174,⟨rootFrom (F348*174) (2483375140 <<< 1168) 16, 22660998, 40064971, 1351321, 2389155⟩)]
private theorem check348 : (certs348.all fun (r,w) => w.check (F348*r) S348) = true := by decide +kernel
private theorem sBound348 : T348 < (S348+1)^2 := by decide +kernel
private theorem matches348 : (certs348.map Prod.fst) = cores (exps348.map Prod.fst) := by decide +kernel
private theorem T_eq_348 : divProd 348 = T348 := by decide +kernel
private theorem fact_348_checked : F348*T348 = factorial 348 := by
  change F348*T348 = factFrom 1 0 (300+48)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_348 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 348) : factorial 348/Q+1 ≠ y^2 := by
  rw [T_eq_348] at hd
  exact exclude exps348 certs348 fact_348_checked (by decide +kernel) (by decide +kernel)
    sBound348 matches348 check348 hQ hd
#print axioms exclude_348
theorem band_339_349 {n Q y : Nat} (lo : 339 ≤ n) (hi : n < 349) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn339 : n=339
  · subst n; exact exclude_339 hQ hd
  by_cases hn340 : n=340
  · subst n; exact exclude_340 hQ hd
  by_cases hn341 : n=341
  · subst n; exact exclude_341 hQ hd
  by_cases hn342 : n=342
  · subst n; exact exclude_342 hQ hd
  by_cases hn343 : n=343
  · subst n; exact exclude_343 hQ hd
  by_cases hn344 : n=344
  · subst n; exact exclude_344 hQ hd
  by_cases hn345 : n=345
  · subst n; exact exclude_345 hQ hd
  by_cases hn346 : n=346
  · subst n; exact exclude_346 hQ hd
  by_cases hn347 : n=347
  · subst n; exact exclude_347 hQ hd
  by_cases hn348 : n=348
  · subst n; exact exclude_348 hQ hd
  omega
end KihelFarey
