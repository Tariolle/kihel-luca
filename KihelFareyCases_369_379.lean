module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F369 : Nat := 0x4e5a81728eb0ce841f365847c61b81cbe72f095693920c3ba34ba42b326cd4d7f7260c43f26b66a3ade981de8bbe24df9d906d5c9b5a2ec98143b15bdb47eea9ca179ee689dc09702c1545812d3c57e0e02573fa00fa3d4b72f5a62db46d8520e25bcd25c10f5e3151f12fd2b6854d2a7225e4614891698849cc4b127c6270b3ccee028e32226d66b11c12a8bff7ffbe4a03d4bc0a1395e100aec54a5d61a739a5b6f2c782ea0b294225352750ecda141336b7dbbd6f806b52893e9659970db64745eb2673b237d257775b3a9b0d1c7795913c7a13dc35f9300c4b6d36dfa72ce8ca9b8398c9ca5b9117a2a2306e4b314e0a159bcafb888e561dd676516c26aacec557cce2ef0d53b8bba74b99c9032c198d452f6d60990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T369 : Nat := 50243409
private def S369 : Nat := 7088
private def exps369 : List (Nat × Nat) := [(3, 6), (41, 3)]
private def certs369 : List (Nat × Gap) := [(1,⟨rootFrom (F369*1) (2376124453 <<< 1266) 16, 3095, 3458, 3257, 3639⟩), (41,⟨rootFrom (F369*41) (3803655018 <<< 1268) 16, 4651, 6832, 1207, 1773⟩), (3,⟨rootFrom (F369*3) (4115568277 <<< 1266) 16, 1545, 6691, 901, 3902⟩), (123,⟨rootFrom (F369*123) (3294061873 <<< 1269) 16, 919, 6408, 147, 1025⟩)]
private theorem check369 : (certs369.all fun (r,w) => w.check (F369*r) S369) = true := by decide +kernel
private theorem sBound369 : T369 < (S369+1)^2 := by decide +kernel
private theorem matches369 : (certs369.map Prod.fst) = cores (exps369.map Prod.fst) := by decide +kernel
private theorem T_eq_369 : divProd 369 = T369 := by decide +kernel
private theorem fact_369_checked : F369*T369 = factorial 369 := by
  change F369*T369 = factFrom 1 0 (300+69)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_369 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 369) : factorial 369/Q+1 ≠ y^2 := by
  rw [T_eq_369] at hd
  exact exclude exps369 certs369 fact_369_checked (by decide +kernel) (by decide +kernel)
    sBound369 matches369 check369 hQ hd
#print axioms exclude_369
private def F370 : Nat := 0x4db84eebb54f14407db0d1c427f80beac4da555aba66c7c27aee758cfaefcae61f83111b8a3fd6594f81055c4fc8cf3ca17ea556fcf84adf5efabaa02ecd9dc16e1d5657243ab7742ef7535ec62ee84f692f26e13bdde3c79ea4583071a8aea8680ec13fc5bdd88ca147d7eebd8918671c6f9fa8a7b786e73b33195d66fd75c305fb85ac772aab533679dad45001957ec94ece2b95d2f9ac4cc891917e0d420ea357a091255302af18146a21af35825966e208a0a1272d83adc1de8b896f55281f9eb1a30926ba7cb09f9a77d4b6ce981beb1c86927c2cd4450ee8ccceedd76f0ee7564a13eed9a58faf215511eb62c2b4b95134148ef869d9521d3ff64b40476ab90be621f9f49132554d5e7ad300c67e4f18fd5463d02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T370 : Nat := 18741610000
private def S370 : Nat := 136900
private def exps370 : List (Nat × Nat) := [(2, 4), (5, 4), (37, 4)]
private def certs370 : List (Nat × Gap) := [(1,⟨rootFrom (F370*1) (2366498027 <<< 1266) 16, 25803, 26201, 109760, 111453⟩), (37,⟨rootFrom (F370*37) (3598711382 <<< 1268) 16, 74824, 117413, 78141, 122618⟩), (5,⟨rootFrom (F370*5) (2645825229 <<< 1267) 16, 11961, 59686, 20002, 99811⟩), (185,⟨rootFrom (F370*185) (4023481641 <<< 1269) 16, 24898, 77787, 38317, 119711⟩), (2,⟨rootFrom (F370*2) (3346733605 <<< 1266) 16, 35424, 105599, 23423, 69824⟩), (74,⟨rootFrom (F370*74) (2544673222 <<< 1269) 16, 2619, 17996, 18605, 127841⟩), (10,⟨rootFrom (F370*10) (3741761922 <<< 1267) 16, 2531, 129547, 277, 14178⟩), (370,⟨rootFrom (F370*370) (2845031152 <<< 1270) 16, 88136, 128585, 34497, 50329⟩)]
private theorem check370 : (certs370.all fun (r,w) => w.check (F370*r) S370) = true := by decide +kernel
private theorem sBound370 : T370 < (S370+1)^2 := by decide +kernel
private theorem matches370 : (certs370.map Prod.fst) = cores (exps370.map Prod.fst) := by decide +kernel
private theorem T_eq_370 : divProd 370 = T370 := by decide +kernel
private theorem fact_370_checked : F370*T370 = factorial 370 := by
  change F370*T370 = factFrom 1 0 (300+70)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_370 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 370) : factorial 370/Q+1 ≠ y^2 := by
  rw [T_eq_370] at hd
  exact exclude exps370 certs370 fact_370_checked (by decide +kernel) (by decide +kernel)
    sBound370 matches370 check370 hQ hd
#print axioms exclude_370
private def F371 : Nat := 0xea041b3afeef722d9a2f11d8bf9822d9289dacfb50ce0e8bb9b755adf925c6458a83edfeecfea25876ce0b977453ec0a869b41baa47d0d8c9afc7ed0033b19669a9d7a718ab3c6a17c0731142fb349ae592b7a6cb9b876f2e14c45892e8f34394d2626428535092225ddb866cb9749d623502febed50ee9b625a30c9c2438c7ed47673b6f65fdde457e18570696d61b04aaf60d329eee74edf1452e9366733b37110e9b7bd8eecc37291b9de5082acc1ceb754098e7419932582e401440e3fc7b53db6c4a95ab49748fed7d5c72bb4a4badca4c94102bef510f63969993d7c14bdfef74e8af7659d15ce91ae84ded6291351cabf4449c4027781555ef899c166326d1c9cedf3ba7e4a3dc3cbceadcfb3c45e0da59e8b1b522ab60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T371 : Nat := 137641
private def S371 : Nat := 371
private def exps371 : List (Nat × Nat) := [(7, 2), (53, 2)]
private def certs371 : List (Nat × Gap) := [(1,⟨rootFrom (F371*1) (4106413624 <<< 1278) 16, 73, 116, 163, 259⟩), (53,⟨rootFrom (F371*53) (3736892804 <<< 1281) 16, 68, 175, 143, 368⟩), (7,⟨rootFrom (F371*7) (2716137307 <<< 1280) 16, 156, 217, 133, 185⟩), (371,⟨rootFrom (F371*371) (2471722259 <<< 1283) 16, 73, 161, 112, 247⟩)]
private theorem check371 : (certs371.all fun (r,w) => w.check (F371*r) S371) = true := by decide +kernel
private theorem sBound371 : T371 < (S371+1)^2 := by decide +kernel
private theorem matches371 : (certs371.map Prod.fst) = cores (exps371.map Prod.fst) := by decide +kernel
private theorem T_eq_371 : divProd 371 = T371 := by decide +kernel
private theorem fact_371_checked : F371*T371 = factorial 371 := by
  change F371*T371 = factFrom 1 0 (300+71)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_371 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 371) : factorial 371/Q+1 ≠ y^2 := by
  rw [T_eq_371] at hd
  exact exclude exps371 certs371 fact_371_checked (by decide +kernel) (by decide +kernel)
    sBound371 matches371 check371 hQ hd
#print axioms exclude_371
private def F372 : Nat := 0x4bdb86754ded07b6b69c15f060f0399e5a861015e7f2281820ad4570c06972fd69ba36714b05217214388aec5f7486a03188ec426821407e20b2ec96a5f90344542a42b0866f99fae29b8441eb456182d642a832aa9648c344d0c56684cdd01828f67fd5cbce591bdc06638c8329df8ae7fe53bfe889f7a24aadcbafeac72c6a43564702fc4660295e1ed00ed278263dba14afcffe877208d3438ca23cce26141448a749a92de48aaaabbf2f54f9347d3b471aa8fa3fabff74626219b3aa758abe2e8c5aa5d94a0468a7061150f583521afba9c1c5cce2b333719d6d67b5fbd90d83e130a820438f7361ceefa003d2870d9f6ec4df0a2578d4e4c8db355f084e338727c8e5079e165c60c6812c9b8e8f8ac0805acf84537f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T372 : Nat := 2650071791407104
private def S372 : Nat := 51478848
private def exps372 : List (Nat × Nat) := [(2, 12), (3, 6), (31, 6)]
private def certs372 : List (Nat × Gap) := [(1,⟨rootFrom (F372*1) (2337971431 <<< 1266) 16, 2788863, 4944685, 27346489, 48485628⟩), (31,⟨rootFrom (F372*31) (3254318504 <<< 1268) 16, 2683827, 28272059, 4772483, 50274448⟩), (3,⟨rootFrom (F372*3) (4049485305 <<< 1266) 16, 29518245, 38218331, 12213311, 15813012⟩), (93,⟨rootFrom (F372*93) (2818322496 <<< 1269) 16, 25673613, 45486401, 7974026, 14127725⟩), (2,⟨rootFrom (F372*2) (3306390906 <<< 1266) 16, 19648472, 27214925, 28347677, 39264117⟩), (62,⟨rootFrom (F372*62) (2301150682 <<< 1269) 16, 24757455, 40206694, 17511889, 28439723⟩), (6,⟨rootFrom (F372*6) (2863418520 <<< 1267) 16, 39468555, 40220669, 27939344, 28471757⟩), (186,⟨rootFrom (F372*186) (3985709897 <<< 1269) 16, 2330754, 5867935, 19055887, 47975336⟩)]
private theorem check372 : (certs372.all fun (r,w) => w.check (F372*r) S372) = true := by decide +kernel
private theorem sBound372 : T372 < (S372+1)^2 := by decide +kernel
private theorem matches372 : (certs372.map Prod.fst) = cores (exps372.map Prod.fst) := by decide +kernel
private theorem T_eq_372 : divProd 372 = T372 := by decide +kernel
private theorem fact_372_checked : F372*T372 = factorial 372 := by
  change F372*T372 = factFrom 1 0 (300+72)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_372 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 372) : factorial 372/Q+1 ≠ y^2 := by
  rw [T_eq_372] at hd
  exact exclude exps372 certs372 fact_372_checked (by decide +kernel) (by decide +kernel)
    sBound372 matches372 check372 hQ hd
#print axioms exclude_372
private def F373 : Nat := 0x2ca31c9891f514cff1c64ee018da3137664fb292c312ff7d98bd50d092d3cddb1880930c5dc4dcae763879ecd7ac7c24af01e1f9de80a51171dc1ca7abc7c7a366ea3d6d75950a66e3a43aa7bbca73d7c8f59dd70be5f93db895c59236f5c78137ee58333e7793dff7189f5af5f080819ce7b807ac8faf936df4e076b93651d310b9147a0a7b47fb7528016355fd5c02aeb984194371ee109b1c836b4df682f9bd7ff9435f9d04fa869233dd57b7824da12c9492a1ae7577c532f159a8ccc9bfcb0bf69f6c467b5b7793cbf56115db8b6557ba7ac87fd43efaf06b12be0ce52ab354904068a53c9e33c113af462589bb73576c9079d16177f109b126ad9dcde95d1ca568eff3b24045e529cdd4fd805b42469dbfa88cc57ace286ec97380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T373 : Nat := 373
private def S373 : Nat := 19
private def exps373 : List (Nat × Nat) := [(373, 1)]
private def certs373 : List (Nat × Gap) := [(1,⟨rootFrom (F373*1) (3586890576 <<< 1291) 16, 15, 19, 4, 5⟩), (373,⟨rootFrom (F373*373) (2164823859 <<< 1296) 16, 9, 11, 14, 17⟩)]
private theorem check373 : (certs373.all fun (r,w) => w.check (F373*r) S373) = true := by decide +kernel
private theorem sBound373 : T373 < (S373+1)^2 := by decide +kernel
private theorem matches373 : (certs373.map Prod.fst) = cores (exps373.map Prod.fst) := by decide +kernel
private theorem T_eq_373 : divProd 373 = T373 := by decide +kernel
private theorem fact_373_checked : F373*T373 = factorial 373 := by
  change F373*T373 = factFrom 1 0 (300+73)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_373 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 373) : factorial 373/Q+1 ≠ y^2 := by
  rw [T_eq_373] at hd
  exact exclude exps373 certs373 fact_373_checked (by decide +kernel) (by decide +kernel)
    sBound373 matches373 check373 hQ hd
#print axioms exclude_373
private def F374 : Nat := 0x14db9ef6c3b04d151a9b1d2625ee676e754adcbb24a3b175f3472c7f2e80c6b3a8ebf9fd8bccbce7610b4207642cb525042f3dba9b56143e0ebf4d01315557722c9fb0a5c4d92a0f321046d77c672f85866b676a4117da3b9e2bbbd00671e62c8b44c53a87cfd4d142364968cb69f8764af67f2b655f317cc28520e7ca4f5f49c9a4dd5ab51bfe1d42faf89be8a732ee00b1aac9b7a0eb5db554a43ec267afa37cce91260fe009c959f3489200d9048f9c1c7326d8a9166bdcbe71d514beffeba61afb951dda9f1d450b307032ecc016427d50e1b4414338e6308276bfd043d7fbb541057cce99da1affc93525af58705d87c2e5e10ec32822b498bdbb923169a79a1008d8362d567c09391e38ac34eead7d45b0f6c201cd17454f10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T374 : Nat := 19565295376
private def S374 : Nat := 139876
private def exps374 : List (Nat × Nat) := [(2, 4), (11, 4), (17, 4)]
private def certs374 : List (Nat × Gap) := [(1,⟨rootFrom (F374*1) (2451913281 <<< 1283) 16, 91413, 92885, 55829, 56728⟩), (17,⟨rootFrom (F374*17) (2527374360 <<< 1285) 16, 34464, 81827, 51179, 121513⟩), (11,⟨rootFrom (F374*11) (4066038185 <<< 1284) 16, 44383, 100219, 46495, 104988⟩), (187,⟨rootFrom (F374*187) (4191176228 <<< 1286) 16, 99383, 133286, 14399, 19311⟩), (2,⟨rootFrom (F374*2) (3467529015 <<< 1283) 16, 41103, 131743, 5239, 16792⟩), (34,⟨rootFrom (F374*34) (3574247097 <<< 1285) 16, 29858, 70283, 46885, 110363⟩), (22,⟨rootFrom (F374*22) (2875123173 <<< 1285) 16, 22937, 92105, 23194, 93137⟩), (374,⟨rootFrom (F374*374) (2963609132 <<< 1287) 16, 3026, 13665, 27959, 126259⟩)]
private theorem check374 : (certs374.all fun (r,w) => w.check (F374*r) S374) = true := by decide +kernel
private theorem sBound374 : T374 < (S374+1)^2 := by decide +kernel
private theorem matches374 : (certs374.map Prod.fst) = cores (exps374.map Prod.fst) := by decide +kernel
private theorem T_eq_374 : divProd 374 = T374 := by decide +kernel
private theorem fact_374_checked : F374*T374 = factorial 374 := by
  change F374*T374 = factFrom 1 0 (300+74)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_374 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 374) : factorial 374/Q+1 ≠ y^2 := by
  rw [T_eq_374] at hd
  exact exclude exps374 certs374 fact_374_checked (by decide +kernel) (by decide +kernel)
    sBound374 matches374 check374 hQ hd
#print axioms exclude_374
private def F375 : Nat := 0x1e3a9ca7d8d63dd4e78c8e5f28954cdd159884128876f10c01022a3c83f3e69c889778a60f19dbb765937eb703309278fda27ecbe48dcca1189f99d2dff47b5fceed0097786fab1b39e2e9a2ee2d4d67fcfa3e937952eea97677c22548be6b1379670c0831133e4ee0069740bad655be8f068ac8c2787d8a85372cadaf7d4856f53a05d3f4dba39cf7d7894a3c06239dd7ac5bed039f23c8f8afed57cd42150210cfd109063509b5ce7e5deed896d58926ca58ec94ebbf5fb63f4fc6aaf0ed11a845482deaf4053089c733b85832b2e59ec703c7a119eff7a9f40941ee65cb8ad4ce7200f81ded27f1fbbba29a31b58c7355698174d2586cdd06ed6fa4139d112544074b540cd5aa4ecbba95642de346c6e82e6f623ceb5f577d55b700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T375 : Nat := 19775390625
private def S375 : Nat := 140625
private def exps375 : List (Nat × Nat) := [(3, 4), (5, 12)]
private def certs375 : List (Nat × Gap) := [(1,⟨rootFrom (F375*1) (2951762602 <<< 1287) 16, 1371, 11330, 16274, 134489⟩), (5,⟨rootFrom (F375*5) (3300170916 <<< 1288) 16, 22108, 128715, 2923, 17018⟩), (3,⟨rootFrom (F375*3) (2556301400 <<< 1288) 16, 27303, 40006, 73993, 108419⟩), (15,⟨rootFrom (F375*15) (2858031850 <<< 1289) 16, 1671, 7181, 31127, 133766⟩)]
private theorem check375 : (certs375.all fun (r,w) => w.check (F375*r) S375) = true := by decide +kernel
private theorem sBound375 : T375 < (S375+1)^2 := by decide +kernel
private theorem matches375 : (certs375.map Prod.fst) = cores (exps375.map Prod.fst) := by decide +kernel
private theorem T_eq_375 : divProd 375 = T375 := by decide +kernel
private theorem fact_375_checked : F375*T375 = factorial 375 := by
  change F375*T375 = factFrom 1 0 (300+75)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_375 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 375) : factorial 375/Q+1 ≠ y^2 := by
  rw [T_eq_375] at hd
  exact exclude exps375 certs375 fact_375_checked (by decide +kernel) (by decide +kernel)
    sBound375 matches375 check375 hQ hd
#print axioms exclude_375
private def F376 : Nat := 0x2beda6e8f104411552179c6f2cc8ed9bc3a542d3791e7fc244f600aab79f2104897572aa1f0877715d0c1328d4cf6fece5761f7d1ce0b77386222265364e8568c73b233868f040e705c0c7bf5416889a029b9d0bcaf776cd4fb574a3e3678126cfcf3a5e31166e717d017f6ea69da155fef73bbfd271ce64353e3bc762c0a4e86001a12cf7c81bec41a81e58ee921875dd2e177e0f761881ab0af41289fedf55dcaa4d528020aac56e3ba0b47f340173ffd508b6cb96248bd5ee3d996ec7656f1044ec1bfc1b47c55b940220d2076f718f0e6a279f229154421b41e24eee6f04b9719cc584151c8bb3bc25082645689b55adf844d2ee9e78281c6120256fa4f971537f0ac4f73a47d111a525e76fd38e6b7cf10828c7c171cbee60628dfc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T376 : Nat := 19987173376
private def S376 : Nat := 141376
private def exps376 : List (Nat × Nat) := [(2, 12), (47, 4)]
private def certs376 : List (Nat × Gap) := [(1,⟨rootFrom (F376*1) (3558297140 <<< 1291) 16, 107480, 115407, 31863, 34213⟩), (47,⟨rootFrom (F376*47) (3049307019 <<< 1294) 16, 42995, 56657, 75268, 99185⟩), (2,⟨rootFrom (F376*2) (2516096037 <<< 1292) 16, 33799, 43047, 79443, 101180⟩), (94,⟨rootFrom (F376*94) (2156185671 <<< 1295) 16, 22101, 120005, 9536, 51779⟩)]
private theorem check376 : (certs376.all fun (r,w) => w.check (F376*r) S376) = true := by decide +kernel
private theorem sBound376 : T376 < (S376+1)^2 := by decide +kernel
private theorem matches376 : (certs376.map Prod.fst) = cores (exps376.map Prod.fst) := by decide +kernel
private theorem T_eq_376 : divProd 376 = T376 := by decide +kernel
private theorem fact_376_checked : F376*T376 = factorial 376 := by
  change F376*T376 = factFrom 1 0 (300+76)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_376 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 376) : factorial 376/Q+1 ≠ y^2 := by
  rw [T_eq_376] at hd
  exact exclude exps376 certs376 fact_376_checked (by decide +kernel) (by decide +kernel)
    sBound376 matches376 check376 hQ hd
#print axioms exclude_376
private def F377 : Nat := 0x8ad0828b702652556eac8e5f1624f5ed1dfe7e8a9824914916c9da102e6605a2e4e09ff97fe85f57aee356dc032a67f2f8b510b3cca4d7450e89314cee5a9ec70f5a58c2ad1a4787e1de302683600178b15eb12208cc230893193f44a2fd8df15754aee04caec1048024b8cf94521f0cd0cc8ffae4a8bf495cae03faa568a61692230b1f5e1c94bf5d8566d813af8d00570f31bc23d41db1b1cb2947fe31b3769c0168d8810431b7107f9ae5a5bab7307b28f2b66447cdc2d83d539b73266edba34aa5c027442b31dce423707a3f87d6227a4bbd7fa6b6f0f4a58787ef6cdd243316e3a1ebb285c35000039132469b635dc9ce1203afa2ca4d5edd26d71c5123b8497dfa928e40e5fc83db748c36070e4134961f23a067eff5f115fca0e31e0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T377 : Nat := 142129
private def S377 : Nat := 377
private def exps377 : List (Nat × Nat) := [(13, 2), (29, 2)]
private def certs377 : List (Nat × Gap) := [(1,⟨rootFrom (F377*1) (3162694786 <<< 1304) 16, 56, 337, 57, 343⟩), (29,⟨rootFrom (F377*29) (4257908164 <<< 1306) 16, 22, 97, 71, 313⟩), (13,⟨rootFrom (F377*13) (2850814555 <<< 1306) 16, 244, 255, 355, 371⟩), (377,⟨rootFrom (F377*377) (3838026553 <<< 1308) 16, 84, 325, 61, 236⟩)]
private theorem check377 : (certs377.all fun (r,w) => w.check (F377*r) S377) = true := by decide +kernel
private theorem sBound377 : T377 < (S377+1)^2 := by decide +kernel
private theorem matches377 : (certs377.map Prod.fst) = cores (exps377.map Prod.fst) := by decide +kernel
private theorem T_eq_377 : divProd 377 = T377 := by decide +kernel
private theorem fact_377_checked : F377*T377 = factorial 377 := by
  change F377*T377 = factFrom 1 0 (300+77)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_377 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 377) : factorial 377/Q+1 ≠ y^2 := by
  rw [T_eq_377] at hd
  exact exclude exps377 certs377 fact_377_checked (by decide +kernel) (by decide +kernel)
    sBound377 matches377 check377 hQ hd
#print axioms exclude_377
private def F378 : Nat := 0x13ac5607dafbb85b47a14c1f890c9139100ae09bc2b9f6b17cc4d314768cb6316736498a15fac35756ef364e20cd1554d8f42d1dc0240c5e94700df59432b15a4ec9ea039c77795c508a8014dcecfa72e13e148e23ff7479bc590ec87e8a8cfc6ccf7fc74b3602a6c20d992e2b072a1ab42ccef29e5e3faf585b01e2c3add87855a00f4edcc617c27fc7b09fcdc47b66fa0a32fdbb6ebbb95343edd1820bcd0e58bf096ccda225cf1be56d921d4ad1f13be7baa0a0252f8f923f42ffd99e8b3159b22b98ed7b0c7b7700fc241f325a8e7b954f7719961faf9d2f7aea8c040e202431a94ebacf3bcb4520cccb687bcf331ce72d5a1a6c2e5d93005a3c54b4380da8f167cf556676967dd902701de142d7ccc22fb845e818364fb40cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T378 : Nat := 416806419029812551936
private def S378 : Nat := 20415837456
private def exps378 : List (Nat × Nat) := [(2, 8), (3, 24), (7, 8)]
private def certs378 : List (Nat × Gap) := [(1,⟨rootFrom (F378*1) (2381262333 <<< 1283) 16, 8059717706, 20219112991, 531555643, 1333493802⟩), (7,⟨rootFrom (F378*7) (3150113970 <<< 1284) 16, 493760269, 5326350408, 1618470004, 17458955099⟩), (3,⟨rootFrom (F378*3) (4124467347 <<< 1283) 16, 9343804917, 17974126579, 9452683792, 18183570451⟩), (21,⟨rootFrom (F378*21) (2728078723 <<< 1285) 16, 3857267102, 13398377313, 2406326627, 8358475375⟩), (2,⟨rootFrom (F378*2) (3367613487 <<< 1283) 16, 4147678553, 18813678042, 907866570, 4118040763⟩), (14,⟨rootFrom (F378*14) (2227466950 <<< 1285) 16, 3099235559, 11404984184, 4785036549, 17608621585⟩), (6,⟨rootFrom (F378*6) (2916438830 <<< 1284) 16, 7537988390, 19783773957, 845252633, 2218401802⟩), (42,⟨rootFrom (F378*42) (3858085929 <<< 1285) 16, 7570909715, 13325562373, 10839757107, 19079062474⟩)]
private theorem check378 : (certs378.all fun (r,w) => w.check (F378*r) S378) = true := by decide +kernel
private theorem sBound378 : T378 < (S378+1)^2 := by decide +kernel
private theorem matches378 : (certs378.map Prod.fst) = cores (exps378.map Prod.fst) := by decide +kernel
private theorem T_eq_378 : divProd 378 = T378 := by decide +kernel
private theorem fact_378_checked : F378*T378 = factorial 378 := by
  change F378*T378 = factFrom 1 0 (300+78)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_378 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 378) : factorial 378/Q+1 ≠ y^2 := by
  rw [T_eq_378] at hd
  exact exclude exps378 certs378 fact_378_checked (by decide +kernel) (by decide +kernel)
    sBound378 matches378 check378 hQ hd
#print axioms exclude_378
theorem band_369_379 {n Q y : Nat} (lo : 369 ≤ n) (hi : n < 379) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn369 : n=369
  · subst n; exact exclude_369 hQ hd
  by_cases hn370 : n=370
  · subst n; exact exclude_370 hQ hd
  by_cases hn371 : n=371
  · subst n; exact exclude_371 hQ hd
  by_cases hn372 : n=372
  · subst n; exact exclude_372 hQ hd
  by_cases hn373 : n=373
  · subst n; exact exclude_373 hQ hd
  by_cases hn374 : n=374
  · subst n; exact exclude_374 hQ hd
  by_cases hn375 : n=375
  · subst n; exact exclude_375 hQ hd
  by_cases hn376 : n=376
  · subst n; exact exclude_376 hQ hd
  by_cases hn377 : n=377
  · subst n; exact exclude_377 hQ hd
  by_cases hn378 : n=378
  · subst n; exact exclude_378 hQ hd
  omega
end KihelFarey
