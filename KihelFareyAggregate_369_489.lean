module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private noncomputable def F369 : Nat := 0x4e5a81728eb0ce841f365847c61b81cbe72f095693920c3ba34ba42b326cd4d7f7260c43f26b66a3ade981de8bbe24df9d906d5c9b5a2ec98143b15bdb47eea9ca179ee689dc09702c1545812d3c57e0e02573fa00fa3d4b72f5a62db46d8520e25bcd25c10f5e3151f12fd2b6854d2a7225e4614891698849cc4b127c6270b3ccee028e32226d66b11c12a8bff7ffbe4a03d4bc0a1395e100aec54a5d61a739a5b6f2c782ea0b294225352750ecda141336b7dbbd6f806b52893e9659970db64745eb2673b237d257775b3a9b0d1c7795913c7a13dc35f9300c4b6d36dfa72ce8ca9b8398c9ca5b9117a2a2306e4b314e0a159bcafb888e561dd676516c26aacec557cce2ef0d53b8bba74b99c9032c198d452f6d60990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T369 : Nat := 50243409
private noncomputable def S369 : Nat := 7088
private noncomputable def exps369 : List (Nat × Nat) := [(3, 6), (41, 3)]
private noncomputable def certs369 : List (Nat × Gap) := [(1,⟨rootShift (F369*1) 0x39d776396a304e51d5e6d4 1298 4, 3095, 3458, 3257, 3639⟩), (41,⟨rootShift (F369*41) 0x48444bcec16d90efee69dd 1300 4, 4651, 6832, 1207, 1773⟩), (3,⟨rootShift (F369*3) 0x21651791830d373dfa9189 1298 4, 1545, 6691, 901, 3902⟩), (123,⟨rootShift (F369*123) 0x53724d48ee4481fa18c9c2 1301 4, 919, 6408, 147, 1025⟩)]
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
private noncomputable def F370 : Nat := 0x4db84eebb54f14407db0d1c427f80beac4da555aba66c7c27aee758cfaefcae61f83111b8a3fd6594f81055c4fc8cf3ca17ea556fcf84adf5efabaa02ecd9dc16e1d5657243ab7742ef7535ec62ee84f692f26e13bdde3c79ea4583071a8aea8680ec13fc5bdd88ca147d7eebd8918671c6f9fa8a7b786e73b33195d66fd75c305fb85ac772aab533679dad45001957ec94ece2b95d2f9ac4cc891917e0d420ea357a091255302af18146a21af35825966e208a0a1272d83adc1de8b896f55281f9eb1a30926ba7cb09f9a77d4b6ce981beb1c86927c2cd4450ee8ccceedd76f0ee7564a13eed9a58faf215511eb62c2b4b95134148ef869d9521d3ff64b40476ab90be621f9f49132554d5e7ad300c67e4f18fd5463d02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T370 : Nat := 18741610000
private noncomputable def S370 : Nat := 136900
private noncomputable def exps370 : List (Nat × Nat) := [(2, 4), (5, 4), (37, 4)]
private noncomputable def certs370 : List (Nat × Gap) := [(1,⟨rootShift (F370*1) 0x3a13b20cf9ea8833780fbe 1298 4, 25803, 26201, 109760, 111453⟩), (37,⟨rootShift (F370*37) 0x4c61df6836be3831251431 1300 4, 74824, 117413, 78141, 122618⟩), (5,⟨rootShift (F370*5) 0x67e4246b6d36b05c3b0e33 1299 4, 11961, 59686, 20002, 99811⟩), (185,⟨rootShift (F370*185) 0x445183f26cae33faf1c59f 1301 4, 24898, 77787, 38317, 119711⟩), (2,⟨rootShift (F370*2) 0x29110c5e71851fd6ac0b0b 1298 4, 35424, 105599, 23423, 69824⟩), (74,⟨rootShift (F370*74) 0x6c055a192ae4a72dd28b26 1301 4, 2619, 17996, 18605, 127841⟩), (10,⟨rootShift (F370*10) 0x497650032c51c1ac890f8d 1299 4, 2531, 129547, 277, 14178⟩), (370,⟨rootShift (F370*370) 0x609de8ef6b97cd914098a3 1302 4, 88136, 128585, 34497, 50329⟩)]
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
private noncomputable def F371 : Nat := 0xea041b3afeef722d9a2f11d8bf9822d9289dacfb50ce0e8bb9b755adf925c6458a83edfeecfea25876ce0b977453ec0a869b41baa47d0d8c9afc7ed0033b19669a9d7a718ab3c6a17c0731142fb349ae592b7a6cb9b876f2e14c45892e8f34394d2626428535092225ddb866cb9749d623502febed50ee9b625a30c9c2438c7ed47673b6f65fdde457e18570696d61b04aaf60d329eee74edf1452e9366733b37110e9b7bd8eecc37291b9de5082acc1ceb754098e7419932582e401440e3fc7b53db6c4a95ab49748fed7d5c72bb4a4badca4c94102bef510f63969993d7c14bdfef74e8af7659d15ce91ae84ded6291351cabf4449c4027781555ef899c166326d1c9cedf3ba7e4a3dc3cbceadcfb3c45e0da59e8b1b522ab60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T371 : Nat := 137641
private noncomputable def S371 : Nat := 371
private noncomputable def exps371 : List (Nat × Nat) := [(7, 2), (53, 2)]
private noncomputable def certs371 : List (Nat × Gap) := [(1,⟨rootShift (F371*1) 0x42f04d52f4a9822c5033fd 1310 4, 73, 116, 163, 259⟩), (53,⟨rootShift (F371*53) 0x498ed120b6ccbf21fac075 1313 4, 68, 175, 143, 368⟩), (7,⟨rootShift (F371*7) 0x6533a74b21acdabbb3270b 1312 4, 156, 217, 133, 185⟩), (371,⟨rootShift (F371*371) 0xde6b09ce4989165d4e2b32 1315 4, 73, 161, 112, 247⟩)]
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
private noncomputable def F372 : Nat := 0x4bdb86754ded07b6b69c15f060f0399e5a861015e7f2281820ad4570c06972fd69ba36714b05217214388aec5f7486a03188ec426821407e20b2ec96a5f90344542a42b0866f99fae29b8441eb456182d642a832aa9648c344d0c56684cdd01828f67fd5cbce591bdc06638c8329df8ae7fe53bfe889f7a24aadcbafeac72c6a43564702fc4660295e1ed00ed278263dba14afcffe877208d3438ca23cce26141448a749a92de48aaaabbf2f54f9347d3b471aa8fa3fabff74626219b3aa758abe2e8c5aa5d94a0468a7061150f583521afba9c1c5cce2b333719d6d67b5fbd90d83e130a820438f7361ceefa003d2870d9f6ec4df0a2578d4e4c8db355f084e338727c8e5079e165c60c6812c9b8e8f8ac0805acf84537f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T372 : Nat := 2650071791407104
private noncomputable def S372 : Nat := 51478848
private noncomputable def exps372 : List (Nat × Nat) := [(2, 12), (3, 6), (31, 6)]
private noncomputable def certs372 : List (Nat × Gap) := [(1,⟨rootShift (F372*1) 0x3ac91a483b911b45211afa 1298 4, 2788863, 4944685, 27346489, 48485628⟩), (31,⟨rootShift (F372*31) 0x5477306491f6dbc13f213c 1300 4, 2683827, 28272059, 4772483, 50274448⟩), (3,⟨rootShift (F372*3) 0x21f09a7d4e5359684ef14c 1298 4, 29518245, 38218331, 12213311, 15813012⟩), (93,⟨rootShift (F372*93) 0x61884eda611e7c28806ace 1301 4, 25673613, 45486401, 7974026, 14127725⟩), (2,⟨rootShift (F372*2) 0x299152924ea1ff84e75df2 1298 4, 19648472, 27214925, 28347677, 39264117⟩), (62,⟨rootShift (F372*62) 0x7773cea44bca74d2f500f5 1301 4, 24757455, 40206694, 17511889, 28439723⟩), (6,⟨rootShift (F372*6) 0x5fff14ed24298845002636 1299 4, 39468555, 40220669, 27939344, 28471757⟩), (186,⟨rootShift (F372*186) 0x44f74289d2476126515fc0 1301 4, 2330754, 5867935, 19055887, 47975336⟩)]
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
private noncomputable def F373 : Nat := 0x2ca31c9891f514cff1c64ee018da3137664fb292c312ff7d98bd50d092d3cddb1880930c5dc4dcae763879ecd7ac7c24af01e1f9de80a51171dc1ca7abc7c7a366ea3d6d75950a66e3a43aa7bbca73d7c8f59dd70be5f93db895c59236f5c78137ee58333e7793dff7189f5af5f080819ce7b807ac8faf936df4e076b93651d310b9147a0a7b47fb7528016355fd5c02aeb984194371ee109b1c836b4df682f9bd7ff9435f9d04fa869233dd57b7824da12c9492a1ae7577c532f159a8ccc9bfcb0bf69f6c467b5b7793cbf56115db8b6557ba7ac87fd43efaf06b12be0ce52ab354904068a53c9e33c113af462589bb73576c9079d16177f109b126ad9dcde95d1ca568eff3b24045e529cdd4fd805b42469dbfa88cc57ace286ec97380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T373 : Nat := 373
private noncomputable def S373 : Nat := 19
private noncomputable def exps373 : List (Nat × Nat) := [(373, 1)]
private noncomputable def certs373 : List (Nat × Gap) := [(1,⟨rootShift (F373*1) 0x9944a090ba5cdd5bba4d9d 1323 4, 15, 19, 4, 5⟩), (373,⟨rootShift (F373*373) 0xfdf30eb97b8b36b590baeb 1328 4, 9, 11, 14, 17⟩)]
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
private noncomputable def F374 : Nat := 0x14db9ef6c3b04d151a9b1d2625ee676e754adcbb24a3b175f3472c7f2e80c6b3a8ebf9fd8bccbce7610b4207642cb525042f3dba9b56143e0ebf4d01315557722c9fb0a5c4d92a0f321046d77c672f85866b676a4117da3b9e2bbbd00671e62c8b44c53a87cfd4d142364968cb69f8764af67f2b655f317cc28520e7ca4f5f49c9a4dd5ab51bfe1d42faf89be8a732ee00b1aac9b7a0eb5db554a43ec267afa37cce91260fe009c959f3489200d9048f9c1c7326d8a9166bdcbe71d514beffeba61afb951dda9f1d450b307032ecc016427d50e1b4414338e6308276bfd043d7fbb541057cce99da1affc93525af58705d87c2e5e10ec32822b498bdbb923169a79a1008d8362d567c09391e38ac34eead7d45b0f6c201cd17454f10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T374 : Nat := 19565295376
private noncomputable def S374 : Nat := 139876
private noncomputable def exps374 : List (Nat × Nat) := [(2, 4), (11, 4), (17, 4)]
private noncomputable def certs374 : List (Nat × Gap) := [(1,⟨rootShift (F374*1) 0xe0370c51a5faf9d48a7aa4 1315 4, 91413, 92885, 55829, 56728⟩), (17,⟨rootShift (F374*17) 0xd985418c7cf576a21f0096 1317 4, 34464, 81827, 51179, 121513⟩), (11,⟨rootShift (F374*11) 0x8734eda8878b0c9952b1a3 1316 4, 44383, 100219, 46495, 104988⟩), (187,⟨rootShift (F374*187) 0x832b790caae6f7c61b493b 1318 4, 99383, 133286, 14399, 19311⟩), (2,⟨rootShift (F374*2) 0x9e8b4193b2225221fe31c7 1315 4, 41103, 131743, 5239, 16792⟩), (34,⟨rootShift (F374*34) 0x99cf6c13019f7e095eb035 1317 4, 29858, 70283, 46885, 110363⟩), (22,⟨rootShift (F374*22) 0xbf36129d1f235eec5dcb9b 1317 4, 22937, 92105, 23194, 93137⟩), (374,⟨rootShift (F374*374) 0xb9808bc17d3eb0f6a0b889 1319 4, 3026, 13665, 27959, 126259⟩)]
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
private noncomputable def F375 : Nat := 0x1e3a9ca7d8d63dd4e78c8e5f28954cdd159884128876f10c01022a3c83f3e69c889778a60f19dbb765937eb703309278fda27ecbe48dcca1189f99d2dff47b5fceed0097786fab1b39e2e9a2ee2d4d67fcfa3e937952eea97677c22548be6b1379670c0831133e4ee0069740bad655be8f068ac8c2787d8a85372cadaf7d4856f53a05d3f4dba39cf7d7894a3c06239dd7ac5bed039f23c8f8afed57cd42150210cfd109063509b5ce7e5deed896d58926ca58ec94ebbf5fb63f4fc6aaf0ed11a845482deaf4053089c733b85832b2e59ec703c7a119eff7a9f40941ee65cb8ad4ce7200f81ded27f1fbbba29a31b58c7355698174d2586cdd06ed6fa4139d112544074b540cd5aa4ecbba95642de346c6e82e6f623ceb5f577d55b700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T375 : Nat := 19775390625
private noncomputable def S375 : Nat := 140625
private noncomputable def exps375 : List (Nat × Nat) := [(3, 4), (5, 12)]
private noncomputable def certs375 : List (Nat × Gap) := [(1,⟨rootShift (F375*1) 0xba3f22a07bb909350d5039 1319 4, 1371, 11330, 16274, 134489⟩), (5,⟨rootShift (F375*5) 0xa69583d86b708cf5083c40 1320 4, 22108, 128715, 2923, 17018⟩), (3,⟨rootShift (F375*3) 0xd70f1f8721135b753a643f 1320 4, 27303, 40006, 73993, 108419⟩), (15,⟨rootShift (F375*15) 0xc05acc955fcc5e4c776aa0 1321 4, 1671, 7181, 31127, 133766⟩)]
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
private noncomputable def F376 : Nat := 0x2beda6e8f104411552179c6f2cc8ed9bc3a542d3791e7fc244f600aab79f2104897572aa1f0877715d0c1328d4cf6fece5761f7d1ce0b77386222265364e8568c73b233868f040e705c0c7bf5416889a029b9d0bcaf776cd4fb574a3e3678126cfcf3a5e31166e717d017f6ea69da155fef73bbfd271ce64353e3bc762c0a4e86001a12cf7c81bec41a81e58ee921875dd2e177e0f761881ab0af41289fedf55dcaa4d528020aac56e3ba0b47f340173ffd508b6cb96248bd5ee3d996ec7656f1044ec1bfc1b47c55b940220d2076f718f0e6a279f229154421b41e24eee6f04b9719cc584151c8bb3bc25082645689b55adf844d2ee9e78281c6120256fa4f971537f0ac4f73a47d111a525e76fd38e6b7cf10828c7c171cbee60628dfc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T376 : Nat := 19987173376
private noncomputable def S376 : Nat := 141376
private noncomputable def exps376 : List (Nat × Nat) := [(2, 12), (47, 4)]
private noncomputable def certs376 : List (Nat × Gap) := [(1,⟨rootShift (F376*1) 0x9a7febd95bac45a6cf67b5 1323 4, 107480, 115407, 31863, 34213⟩), (47,⟨rootShift (F376*47) 0xb449ece03503e6b1b6672f 1326 4, 42995, 56657, 75268, 99185⟩), (2,⟨rootShift (F376*2) 0xda7edd0e50bc5c8132df2f 1324 4, 33799, 43047, 79443, 101180⟩), (94,⟨rootShift (F376*94) 0xfef781d1ff103ee830541a 1327 4, 22101, 120005, 9536, 51779⟩)]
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
private noncomputable def F377 : Nat := 0x8ad0828b702652556eac8e5f1624f5ed1dfe7e8a9824914916c9da102e6605a2e4e09ff97fe85f57aee356dc032a67f2f8b510b3cca4d7450e89314cee5a9ec70f5a58c2ad1a4787e1de302683600178b15eb12208cc230893193f44a2fd8df15754aee04caec1048024b8cf94521f0cd0cc8ffae4a8bf495cae03faa568a61692230b1f5e1c94bf5d8566d813af8d00570f31bc23d41db1b1cb2947fe31b3769c0168d8810431b7107f9ae5a5bab7307b28f2b66447cdc2d83d539b73266edba34aa5c027442b31dce423707a3f87d6227a4bbd7fa6b6f0f4a58787ef6cdd243316e3a1ebb285c35000039132469b635dc9ce1203afa2ca4d5edd26d71c5123b8497dfa928e40e5fc83db748c36070e4134961f23a067eff5f115fca0e31e0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T377 : Nat := 142129
private noncomputable def S377 : Nat := 377
private noncomputable def exps377 : List (Nat × Nat) := [(13, 2), (29, 2)]
private noncomputable def certs377 : List (Nat × Gap) := [(1,⟨rootShift (F377*1) 0x15ba676ad51e44f05550723 1336 4, 56, 337, 57, 343⟩), (29,⟨rootShift (F377*29) 0x1023a662fe830d65f99adb7 1338 4, 22, 97, 71, 313⟩), (13,⟨rootShift (F377*13) 0x181aeee305e092b8a0bbc6c 1338 4, 244, 255, 355, 371⟩), (377,⟨rootShift (F377*377) 0x11e7a77161a82ff019e3ebc 1340 4, 84, 325, 61, 236⟩)]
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
private noncomputable def F378 : Nat := 0x13ac5607dafbb85b47a14c1f890c9139100ae09bc2b9f6b17cc4d314768cb6316736498a15fac35756ef364e20cd1554d8f42d1dc0240c5e94700df59432b15a4ec9ea039c77795c508a8014dcecfa72e13e148e23ff7479bc590ec87e8a8cfc6ccf7fc74b3602a6c20d992e2b072a1ab42ccef29e5e3faf585b01e2c3add87855a00f4edcc617c27fc7b09fcdc47b66fa0a32fdbb6ebbb95343edd1820bcd0e58bf096ccda225cf1be56d921d4ad1f13be7baa0a0252f8f923f42ffd99e8b3159b22b98ed7b0c7b7700fc241f325a8e7b954f7719961faf9d2f7aea8c040e202431a94ebacf3bcb4520cccb687bcf331ce72d5a1a6c2e5d93005a3c54b4380da8f167cf556676967dd902701de142d7ccc22fb845e818364fb40cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T378 : Nat := 416806419029812551936
private noncomputable def S378 : Nat := 20415837456
private noncomputable def exps378 : List (Nat × Nat) := [(2, 8), (3, 24), (7, 8)]
private noncomputable def certs378 : List (Nat × Gap) := [(1,⟨rootShift (F378*1) 0xe6de0d1c848911ced13b19 1315 4, 8059717706, 20219112991, 531555643, 1333493802⟩), (7,⟨rootShift (F378*7) 0xae84f387516866135160e7 1316 4, 493760269, 5326350408, 1618470004, 17458955099⟩), (3,⟨rootShift (F378*3) 0x854a95ce51f3528cc5fb01 1315 4, 9343804917, 17974126579, 9452683792, 18183570451⟩), (21,⟨rootShift (F378*21) 0xc9847fec5af5bdd67d55a6 1317 4, 3857267102, 13398377313, 2406326627, 8358475375⟩), (2,⟨rootShift (F378*2) 0xa33f7611042c342e38567b 1315 4, 4147678553, 18813678042, 907866570, 4118040763⟩), (14,⟨rootShift (F378*14) 0xf6cec01c3951f1710f7da7 1317 4, 3099235559, 11404984184, 4785036549, 17608621585⟩), (6,⟨rootShift (F378*6) 0xbc809f6c26a4af917e6b00 1316 4, 7537988390, 19783773957, 845252633, 2218401802⟩), (42,⟨rootShift (F378*42) 0x8e7e93f5cb84f1f0c44b01 1317 4, 7570909715, 13325562373, 10839757107, 19079062474⟩)]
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

private noncomputable def F379 : Nat := 0x1bc849fb65d885c787817add8fb70cd24cacfbe36bc6b62920d8316c3639df7405c32e9fde76b0db6f3d76632f8d47677a0230be9caa2da2260986df17b614fd97fe5e53d3991660647d84b4c91034b26034f8e482cbdd90f4b8c8ea664c55e8406f44faa9c493da01f4c2cb3f1086afee2d2703ef032eadef97e2fe7206fd871755f131046414111507f6413b841d0cadc5b1078b59f75a705acf0b4ac6aeaf2bbecde5c3b1051a696d95b0b5b4742bd6dea4d75a1376610bcd5f1ee8b03aaddec41536a2e8302b7e56e3d7c748d57af75ad3304d293b516f95b7ea0e7c23fda1f3077e9204f5ae01106958c4765d167e6881751f62c14f0dd397415a7f99f1bfcba35a9e8f48b2bfb8bffd7f3dc43a70e1cadde37d6ad1b77f4de44f9d5d94caabed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T379 : Nat := 379
private noncomputable def S379 : Nat := 19
private noncomputable def exps379 : List (Nat × Nat) := [(379, 1)]
private noncomputable def certs379 : List (Nat × Gap) := [(1,⟨rootShift (F379*1) 0x30918d515fff71c13955084 1349 4, 15, 17, 8, 9⟩), (379,⟨rootShift (F379*379) 0x27eab2dd10cdd82aeda3513 1353 4, 9, 19, 1, 2⟩)]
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
private noncomputable def F380 : Nat := 0x5b522ae07715b129c409ef55f6e05cc37b1eb04658112b769af0b2c520a645327ee069f84dd77ce3218737a32aa29c5babd693895516866f8329ee7f686227c48a58117a873c092d1d6a354fa94291e5d653c780e90aa7e0817417c8799620674ca8dd6b184a8574712c84dcf5be069d9de5327e3ba9684118b443fe08e24aeb2cc2d5fea169ddecbff53982d7ab4422d888fe745679fe108266800781161f34513e8e4833db9adbdcfed4bc07c3a728274eb397817a6c76fec59a140da6ea834bc61a12bdbe5bb17011741dd4e2b6b9b56641207168b701a94a7fc2b2ee7a4a8fb4abab7fd87f50241cd3d8a44a5c284cd7cb33fb6102dbaf06a904c38934e087990a94313b28f43b4b9afd5d0cd04853c5c0e1f55d34a4b1a4d34d348b4804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T380 : Nat := 3010936384000000
private noncomputable def S380 : Nat := 54872000
private noncomputable def exps380 : List (Nat × Nat) := [(2, 12), (5, 6), (19, 6)]
private noncomputable def certs380 : List (Nat × Gap) := [(1,⟨rootShift (F380*1) 0x1ac9f4adf4e68dee7d61c93 1332 4, 20269273, 51251513, 12138299, 30692082⟩), (19,⟨rootShift (F380*19) 0x18954ab57edb20041ddafe0 1334 4, 6642088, 29823047, 9097295, 40846953⟩), (5,⟨rootShift (F380*5) 0x17f5f12f058291d8d2b0dca 1333 4, 3461837, 49789620, 962475, 13842727⟩), (95,⟨rootShift (F380*95) 0x15fce42e8db5a347058eaa4 1335 4, 1825835, 2539271, 38590986, 53670223⟩), (2,⟨rootShift (F380*2) 0x12f14e99f48168b69829d6c 1332 4, 18982391, 38008210, 13847774, 27727229⟩), (38,⟨rootShift (F380*38) 0x11620782312da36a06c01a9 1334 4, 5395908, 21423755, 9471299, 37604568⟩), (10,⟨rootShift (F380*10) 0x10f15a2154f31e07f657f74 1333 4, 10172719, 11369702, 40647363, 45430175⟩), (190,⟨rootShift (F380*190) 0x1f187457fcb6b9e5714400c 1336 4, 3584919, 44246414, 2256524, 27850865⟩)]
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
private noncomputable def F381 : Nat := 0x2905e292ed22696661505a6dcf58a69df52fc2d79b443a4f049fa59dfd0bb0b807e0f8116a0782448469a6eca3c4a18cba9209979b4c09c9231ad00531bdc5c6c9c3b8de1b8a03c7ed69411b47d637ce50d9a3f6496796043e847630df22c0a7a9cf4d1ba8633d4bf980a4b5f536ec000f2c399eb3638dfc86becb01e4bcfd0d87f2ab74f1dfe91841e0d92b6304ff6df1c3d59e828a759ae7c5142cac788aa65431d5360c63463e715d13773f33334e367594e47e7c2bc32e5f321769f4d8d4128489062fda4f4619de43793a9df8732507a7658bf8b16ce5d31bc0f14b303addd71d88878bf6bc2798f51605c9dc3e9eea2a12c9fc9a2e912c02f1294ae1944d24e8b657ab7c9825c7d7e0c16fa4f30f2eff417158972fce545d1fbeabab9e66c49a54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T381 : Nat := 145161
private noncomputable def S381 : Nat := 381
private noncomputable def exps381 : List (Nat × Nat) := [(3, 2), (127, 2)]
private noncomputable def certs381 : List (Nat × Gap) := [(1,⟨rootShift (F381*1) 0x27f822b0a12a59a6d0cfac0 1353 4, 185, 217, 318, 373⟩), (127,⟨rootShift (F381*127) 0x38bf4884d28cedeb39f4f1e 1357 4, 7, 54, 45, 347⟩), (3,⟨rootShift (F381*3) 0x2e270d68bd7486d9df05b68 1354 4, 32, 161, 65, 327⟩), (381,⟨rootShift (F381*381) 0x20c354b68b4c5d4ed9f9bee 1357 4, 22, 167, 39, 296⟩)]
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
private noncomputable def F382 : Nat := 0x3ce4d7d001987f191ae574ae80bcbdc0cf7b94414354d2cb197a7995f1438b44e67b01919e75848c49811c6e917371bd3bc25a0e27bb8ef9db05c6d1a3157d20ff3d60b9ec6f02d511ffa4cadd32406c82e5c8ea0d9016b8bebcb3e41ec795649acdcfcbb4e455f2e207d6ac1877770b026ae14a115b02aa6b702064bec8cb22c21041319eb5e6a0c8e365cc3783b83bf8daa230a4a861675afe6c4e2d47bc883882e7310ef82aefc333b12e1aeba47aa9206521b7bdf77bde33eb6ba3da7c8c48b10d8059447e28e9b916f531a6d4539c306be9bf6301d16067a41db26736982d2d10bc9a255ec29e5e9af18516fb3e9e45d8bdb7a493030e2ff8abb83fddfe410e61a7912575f028e5d48c52a6eb66a048cbbaeb74bda24f86c5d82e85fb67c92b994806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T382 : Nat := 145924
private noncomputable def S382 : Nat := 382
private noncomputable def exps382 : List (Nat × Nat) := [(2, 2), (191, 2)]
private noncomputable def certs382 : List (Nat × Gap) := [(1,⟨rootShift (F382*1) 0x20ce54a852230f30f4c5de4 1357 4, 127, 382, 1, 3⟩), (191,⟨rootShift (F382*191) 0x25fae8fcbd97526baceb2ba 1361 4, 62, 67, 335, 362⟩), (2,⟨rootShift (F382*2) 0x2e65087db05fcbe05e078a7 1358 4, 34, 113, 99, 329⟩), (382,⟨rootShift (F382*382) 0x35b645766e6aa222b121d3a 1362 4, 220, 269, 229, 280⟩)]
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
private noncomputable def F383 : Nat := 0x87967c1882cd915fe24751625d5e417244fc6607a0efeaab81e718a1c188292596417b6a411822f66dda9f52a195510d1e03ab8cecb03b468d9248c5e06464f16cd2a6537b56de0a75677cea43ad583a9d25acf045db08d7b393237cbc18ddc05640abe2cff33af02310fc1a892a60ec5f8e034a6fcce95b7de155e0d25e0f6e90a3396980277e5999cd74364acc26446906b08ad7617b81a637e91fc20a6ee63ff458ced818cb7a8460254f6ca917e7ae7cc5aea7a3d801aaaf12fd588308ba4c0b5ad3fcc3e5f91109c4024c623b5d7b12410823c96f9837ec4508afb0992baef70bf832299d92cfa91e782e1b3fc55961fdadcddb4de719a3086e3aed154794d309a89fcbad2e92d05ed7c238f2be2e7c96c15f2d9c0e5b9b529e6ef70bdd038a37f8c27c18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T383 : Nat := 383
private noncomputable def S383 : Nat := 19
private noncomputable def exps383 : List (Nat × Nat) := [(383, 1)]
private noncomputable def certs383 : List (Nat × Gap) := [(1,⟨rootShift (F383*1) 0x57f0cd7d8260a96467ef902 1366 4, 1, 17, 1, 16⟩), (383,⟨rootShift (F383*383) 0x47e59b915a8a7f51c6d9712 1370 4, 9, 17, 8, 15⟩)]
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
private noncomputable def F384 : Nat := 0xbdf598701091a99b855b9b1b3138c941290c6545ccfd3fe0b6ee5118ef4cddfe1c9af35f5e5ba40c57e30b7585c9d1a7db639b0289fe0ab48cc04d9b9b0ffd35ad2e2512bfc318697ccd6345a16ba871055e1aac0b3f46cc932c053ca00c5cf3b68751f81e126589168e7d68b7bde3adb88ec6384b299e0635736a26f5cc008cdb069fcc583de2c3ffa0d65172bdcb8f7c1513e5fc3c40dfc7831f82ff3afb1f3b0c962c3530e6c2d2fa1e0808059979072fcd32f745c3fd2f46843041027eb52be9fb7245ae5f571749075f57b32d989f503d24ce0e27fde08cead79c985dcab87e0cca1b6f9053026473431ec4336adfc950ad44759df44ac79d4fa2812e5152ab5a33ff98ba713e0f718fab527a2091a9843261fe951ac99e42d206cd69b31fffcd300865c000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T384 : Nat := 472769874482845188096
private noncomputable def S384 : Nat := 21743271936
private noncomputable def exps384 : List (Nat × Nat) := [(2, 56), (3, 8)]
private noncomputable def certs384 : List (Nat × Gap) := [(1,⟨rootShift (F384*1) 0x1292fd601c42142b0fb977f 1340 4, 6468916715, 12285871793, 6472064177, 12291849504⟩), (3,⟨rootShift (F384*3) 0x157296d73c861d97ed3e1a9 1341 4, 16079509239, 17553982112, 5007458552, 5466636857⟩), (2,⟨rootShift (F384*2) 0x1a44922c6acdf2f0ae60e52 1341 4, 8643290880, 19068058063, 3126513967, 6897436484⟩), (6,⟨rootShift (F384*6) 0x1e54dda152326db67fe3bbb 1342 4, 8622733165, 9778115062, 14417577568, 16349425371⟩)]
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
private noncomputable def F385 : Nat := 0x5974af1a3b35c8031295daa44a9d29c47dbe206141e1176c257e3555cbb247db37cde81346bb61354fa9913c6883466403c5229e9382d65e6394975ab84d8771e210d94a00a1274f3416efd24238bfc23e7954cf7cd04f6fe5bff95881629dfef636c63f4c4d6588e0247f5f3b5b90092217faa879b3dea549a32b046088d193c7bfd2a1efcefc18a5e29dc7754d0ad2ce84c20d91695ef5e4759928f959ffcca84aff239eee0dea2d3f016160d69615e35d8b04157d41c585a3e921629a68380c6ccaf7e93dd45e5d1fa6e76834fb55f7d36467193ddf95fdf052615858045d3b047c3ae23f6936924f028c570588aff206042fc225a5912e545fc59982568af250a4958f594b7d1fabef97de44007eddd965d5c1a764a005fd4e41e8ca6f78aebfe01ddc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T385 : Nat := 21970650625
private noncomputable def S385 : Nat := 148225
private noncomputable def exps385 : List (Nat × Nat) := [(5, 4), (7, 4), (11, 4)]
private noncomputable def certs385 : List (Nat × Gap) := [(1,⟨rootShift (F385*1) 0x362229dd64fb9cd1ea9d4f1 1362 4, 22219, 45704, 68219, 140325⟩), (11,⟨rootShift (F385*11) 0x414992f7140ce783c73e3fc 1363 4, 48757, 97301, 41432, 82683⟩), (7,⟨rootShift (F385*7) 0x51d792ebae73e01bae9ab75 1363 4, 3497, 88158, 3726, 93931⟩), (77,⟨rootShift (F385*77) 0x62b48c837632c1e033b0b3b 1365 4, 44543, 96653, 50247, 109030⟩), (5,⟨rootShift (F385*5) 0x60d63c8f87a3d2f9f95b20f 1363 4, 6107, 19878, 45424, 147853⟩), (55,⟨rootShift (F385*55) 0x74ca2675e753886e2565e65 1365 4, 12903, 147553, 2188, 25021⟩), (35,⟨rootShift (F385*35) 0x4933a84b3f903586fda9cec 1364 4, 1857, 5818, 45598, 142859⟩), (385,⟨rootShift (F385*385) 0x5848e08fee9c0db03aeff7b 1366 4, 42821, 85487, 33428, 66735⟩)]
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
private noncomputable def F386 : Nat := 0x12f7d686ac682ab65a43af0ea1ddf36eef084ef55a7353d6ac09ba5fcdefc9f8d024014a76288acac1968ecb9003d036e4a1858d8489ec4fd31ab07765258e18e127a90a84ec6ef01fccd51e51495a5f93d08c6edb34d7c0f8bce493937714a749e28f5e07caf8a9af00b5a5ce75065b72c8279e1a0c19b1ccb7adf83d3ade87a133c600a197811604601fe5991fd0f397968c32d77713cdbc0269d7d8eb96aed0f956b4dfac540101e3588324c1ce29cb514f25e6056dfe0129a1d39526648155b3af1b9fb4072be2d75a07ac42a8084bde3bceed11100a18c2b29da236ac54005cdc4470632825d8e415dbda1c2c855ac71351e3e819f42fd20e2d13a83da7b5521be94eca61db5807af3fa72e48497812de781d24cd97b62e09d7732c9b41f678fe533e31a506e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T386 : Nat := 148996
private noncomputable def S386 : Nat := 386
private noncomputable def exps386 : List (Nat × Nat) := [(2, 2), (193, 2)]
private noncomputable def certs386 : List (Nat × Gap) := [(1,⟨rootShift (F386*1) 0x758f3d80b36997a54f63062 1375 4, 34, 69, 171, 347⟩), (193,⟨rootShift (F386*193) 0x43b26c1fd5ec21685f5111b 1378 4, 86, 331, 33, 127⟩), (2,⟨rootShift (F386*2) 0x53208c67ca85540177c91a3 1375 4, 262, 365, 145, 202⟩), (386,⟨rootShift (F386*386) 0xbf79d6313801a0bdfd6c89a 1379 4, 86, 147, 141, 241⟩)]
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
private noncomputable def F387 : Nat := 0x12dec690a5d799aa97e077f80738d4a22565a8f199269aeee4767de5df011aa40cd416c604bcfafa711c26f247cc89127af622c98f4aa710c21e42c07afd37059f516e4dc0d1f85a1b843f0af502cf359202c19bf7f2cd9598d517ae4634c1d7aa3b2e8f4304e7a222eccc35a7a284d7e2967a7d0b81516b8b56986f07145e225ba1ea3c14af250e56fd9cb527883e0762897b13e387b1b7b37fd4c07fad127396de396a934adf3237d0447785367ae2a4f0c8bfd1f54daf3d766001d3819c05bdc56f22d8bd1d86472ff99771f6087dacf065155c86e38cffc71f8eaeb4986928e3da748ede5fd68f2836a2051360b32fc510acce4281a8e98121aed4c8ff71e3ec15a263cd2951b8183b606e93030465f3646f28cbca17a31a28c607fc07caa976236a540062df800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T387 : Nat := 57960603
private noncomputable def S387 : Nat := 7613
private noncomputable def exps387 : List (Nat × Nat) := [(3, 6), (43, 3)]
private noncomputable def certs387 : List (Nat × Gap) := [(1,⟨rootShift (F387*1) 0x75dd350a51b8c9c78fec90c 1375 4, 842, 7541, 91, 815⟩), (43,⟨rootShift (F387*43) 0x47e57bdc94166ca3e92b887 1377 4, 328, 5081, 273, 4229⟩), (3,⟨rootShift (F387*3) 0x440c826101e4dc706d88f9d 1375 4, 1334, 6101, 1545, 7066⟩), (129,⟨rootShift (F387*129) 0x5304d274ad249a1ee05dc36 1378 4, 267, 2273, 725, 6172⟩)]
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
private noncomputable def F388 : Nat := 0x1c612df1450af12c657345c05499b6e6ddbeef30fb4f480976ef1a3c86eb2b6f91e4ea584b5a6b629a2cea0ebe4407ae16bc5e62f2bff0c1b1b4da22296f95ecb7b49beda75634c9f5b6709f1ecb4be2e20fbc1fd84a7b37e767331fe2a507656b4e8991c903a19cab1192072d3746708506202d9079dd2fda9f61f0999a7c10bed5dc9e6b6e16f7ce704594356e1755a6f34a260065e2eae44d9ff71903b2fb5126207044a467a3ac6d0d10e64afa88386435644d975bad7cc9980b872ff395889a08d0bf7d0c4646080ec8ea7f1816969fcdafaf32a91b2e680b6b43545d3e118deda13ce70cc663c20b1e9dd41e4de0d738a58f52566a961c267bb93bfdbf14e990fcb354f1b21ae66d40da142b76bae176ffd0ea7649050e300473ff36103228a5984390cfd797280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T388 : Nat := 58411072
private noncomputable def S388 : Nat := 7642
private noncomputable def exps388 : List (Nat × Nat) := [(2, 6), (97, 3)]
private noncomputable def certs388 : List (Nat × Gap) := [(1,⟨rootShift (F388*1) 0xc0381d81fcd102b43d8f826 1379 4, 547, 6073, 674, 7483⟩), (97,⟨rootShift (F388*97) 0x9c229ded49b0b5dfc5c1b92 1382 4, 547, 1875, 1821, 6242⟩), (2,⟨rootShift (F388*2) 0x87eb6459a8958ee38ed4598 1379 4, 2014, 6493, 585, 1886⟩), (194,⟨rootShift (F388*194) 0xdccefd0f98043302ef74689 1383 4, 413, 722, 3991, 6977⟩)]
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

private noncomputable def F389 : Nat := 0x62ce3d53f2a4d1bc15dfd58cd5fadff7646f9fa27c3fdcd9059e014bd129940c5304a87c71aef804fd2e55ce5edff96e1403872c064f0d9dd82ada7f765b908cf370736d273b83cf503192b7191601fed39510b3adc805e0d8eb3dd0279417d152d9e1b8ba049ec2a3dd6ef470e5e503403ddcf92ab42b3a3aaa2d5bcac407a7cbec32b6e39dfbc276f0c55a790a3f8931fd213bf09c3988d3651aa9698caf3bf6dd59e96697941ce910f640c18bf4a15136b01c2b9cb20c71081c1548c4cc11f163ea27876244c34c934f3b745c87352a9e337c439a849dd46ff89b8c5c611657dd6e5e7fb999abd832043732b550969b07c6e5f68d45c1dc08d7627a1ed3566af6928aaf7a41f01a2415c90c91bf7780b0f74e31d2bfdc06b40e608cfafdf160a5a051af62150203b0a10a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T389 : Nat := 389
private noncomputable def S389 : Nat := 19
private noncomputable def exps389 : List (Nat × Nat) := [(389, 1)]
private noncomputable def certs389 : List (Nat × Gap) := [(1,⟨rootShift (F389*1) 0xce08bb48f508dae2ab39b25 1392 4, 5, 13, 7, 18⟩), (389,⟨rootShift (F389*389) 0x14e4873154376d851551208c 1396 4, 11, 13, 6, 7⟩)]
private theorem check389 : (certs389.all fun (r,w) => w.check (F389*r) S389) = true := by decide +kernel
private theorem sBound389 : T389 < (S389+1)^2 := by decide +kernel
private theorem matches389 : (certs389.map Prod.fst) = cores (exps389.map Prod.fst) := by decide +kernel
private theorem T_eq_389 : divProd 389 = T389 := by decide +kernel
private theorem fact_389_checked : F389*T389 = factorial 389 := by
  change F389*T389 = factFrom 1 0 (300+89)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_389 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 389) : factorial 389/Q+1 ≠ y^2 := by
  rw [T_eq_389] at hd
  exact exclude exps389 certs389 fact_389_checked (by decide +kernel) (by decide +kernel)
    sBound389 matches389 check389 hQ hd
private noncomputable def F390 : Nat := 0x7e22cbd62a5cee388086c0686a0d920a7225a4570b733493038cdc994521dcecb6710ee06c22c252657aa2e1d9dea7b9751f35e669881e6982a5a222b15e39add17b92ba5f3d5dec2bf4b98bee747b96c363e10a414e534d5d6d90981e398dbeaf1325e46246a5a44b7ab5af997d9750f0d99a8f56ecc696d68b48d02703c292f1fe3e89d26f171408a1d0c82239258742e7cea73ca51ec8103360df0b2e20a6f87f5d98756a2b3a499f03db3923e5d7498a29e6ab935820c8df63391d52b9c49053503e9b0e07eaff7a5bc2710a2b74967174b7cc6176fdc6784c54d87437c0bf7d17f55ba1a38df03561636e4acc6f7974ae8050b38a72656b4095af73c5fa6971f2ea0996d40045c96b6e1a96d5b1a7de44f6b47b205785c2e6dfd84f070772ac1e83774ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T390 : Nat := 535200926048100000000
private noncomputable def S390 : Nat := 23134410000
private noncomputable def exps390 : List (Nat × Nat) := [(2, 8), (3, 8), (5, 8), (13, 8)]
private noncomputable def certs390 : List (Nat × Gap) := [(1,⟨rootShift (F390*1) 0x5b2d0eb5023175794e7cbc8 1366 4, 6126321594, 6547726619, 20065176473, 21445379269⟩), (13,⟨rootShift (F390*13) 0x6526940b1e4b9d02da8d2d4 1368 4, 4438957461, 8265382817, 9286455812, 17291472823⟩), (5,⟨rootShift (F390*5) 0x518ce05efe8ca1c78801ad4 1367 4, 812980697, 11551791140, 880405415, 12509841267⟩), (65,⟨rootShift (F390*65) 0x5a78d09f011b0881c733dfb 1369 4, 809581822, 22055373419, 413191097, 11256532311⟩), (3,⟨rootShift (F390*3) 0x6947ee7d8ce1b2f0e3a100d 1367 4, 8154867917, 13943428536, 8138478737, 13915405843⟩), (39,⟨rootShift (F390*39) 0x74cc7bc6855afae58d5653f 1369 4, 17454114662, 23031433169, 728933237, 961857846⟩), (15,⟨rootShift (F390*15) 0x5e2a8a5ca122bcaf506bce7 1368 4, 2001681267, 6858769192, 4877903965, 16714158237⟩), (195,⟨rootShift (F390*195) 0x6877ce32ed9665f8d7f9c93 1370 4, 6328582816, 7036200933, 19430928685, 21603559994⟩), (2,⟨rootShift (F390*2) 0x40789eb87d4ec82689b3a46 1366 4, 477498257, 16003322168, 318783806, 10684017951⟩), (26,⟨rootShift (F390*26) 0x47863b5e54886054d6dbbac 1368 4, 7885053229, 21611339979, 1020700788, 2797534919⟩), (10,⟨rootShift (F390*10) 0x73545c9fe6324b19ed3c778 1368 4, 11544673407, 15645930013, 14085036355, 19088759402⟩), (130,⟨rootShift (F390*130) 0x7ff256ad755574be9d69f27 1370 4, 6242048446, 13567002299, 6655773415, 14466227554⟩), (6,⟨rootShift (F390*6) 0x4a71e4c32609e377e07b0b5 1367 4, 19807873671, 20376860227, 17498119969, 18000758222⟩), (78,⟨rootShift (F390*78) 0x5296d5ab1b9ddd85d646feb 1369 4, 9715888014, 17483941645, 4563615067, 8212319801⟩), (30,⟨rootShift (F390*30) 0x4295e5f32718bfcc5b947ec 1368 4, 5691351847, 16337859855, 5234692779, 15026953052⟩), (390,⟨rootShift (F390*390) 0x49deb9e82956c096c870ead 1370 4, 5087851787, 21010943935, 2027378183, 8372321192⟩)]
private theorem check390 : (certs390.all fun (r,w) => w.check (F390*r) S390) = true := by decide +kernel
private theorem sBound390 : T390 < (S390+1)^2 := by decide +kernel
private theorem matches390 : (certs390.map Prod.fst) = cores (exps390.map Prod.fst) := by decide +kernel
private theorem T_eq_390 : divProd 390 = T390 := by decide +kernel
private theorem fact_390_checked : F390*T390 = factorial 390 := by
  change F390*T390 = factFrom 1 0 (300+90)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_390 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 390) : factorial 390/Q+1 ≠ y^2 := by
  rw [T_eq_390] at hd
  exact exclude exps390 certs390 fact_390_checked (by decide +kernel) (by decide +kernel)
    sBound390 matches390 check390 hQ hd
private noncomputable def F391 : Nat := 0x95c116551a23f213e63f95ec051320942e734f40ff17280558ffe77547ae5133a4110787600c4ba4bcedefa5c593a3b5b0446d2f4b23296e44f296688091de77ec52afae96a632c4eb4f4f23fcbccf063b4ad5d9e79ef97b7962c86efb69ff012724a7e8c09b7e5a6974ac5b7fa293a0f92b055b6336fecbd7252694245e95bb17a84f42478619fe16f64de67aebf7a744ed2756813f5bf8171c5526c626495e29d3a211d453b417bf0e732f9eccff66cfcab2bf1324d85ac90b77c80e053dc9f270a32008d20a4184a8dd646dd9e30b63c28c92183e3af41aa1183bac94230c2bda36ed6fc12a807b18f1588cfbcd1ada53966d0b2f0cc54e39c7634c1173b8290b4570b6ec5f8cb90d798d02b7d93022eec1389b7bd0b1942a3dca687ff4507a16b167fffe13101f47d85574000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T391 : Nat := 152881
private noncomputable def S391 : Nat := 391
private noncomputable def exps391 : List (Nat × Nat) := [(17, 2), (23, 2)]
private noncomputable def certs391 : List (Nat × Gap) := [(1,⟨rootShift (F391*1) 0x14eb617bb404f6fed240fef5 1396 4, 9, 65, 50, 361⟩), (23,⟨rootShift (F391*23) 0x1172b244324e2bfaacb100d1 1398 4, 292, 299, 167, 171⟩), (17,⟨rootShift (F391*17) 0x144b7b85f11339c27c2cc75b 1398 4, 290, 339, 219, 256⟩), (391,⟨rootShift (F391*391) 0x10ed54fbd07beee23e2297e0 1400 4, 34, 173, 57, 290⟩)]
private theorem check391 : (certs391.all fun (r,w) => w.check (F391*r) S391) = true := by decide +kernel
private theorem sBound391 : T391 < (S391+1)^2 := by decide +kernel
private theorem matches391 : (certs391.map Prod.fst) = cores (exps391.map Prod.fst) := by decide +kernel
private theorem T_eq_391 : divProd 391 = T391 := by decide +kernel
private theorem fact_391_checked : F391*T391 = factorial 391 := by
  change F391*T391 = factFrom 1 0 (300+91)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_391 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 391) : factorial 391/Q+1 ≠ y^2 := by
  rw [T_eq_391] at hd
  exact exclude exps391 certs391 fact_391_checked (by decide +kernel) (by decide +kernel)
    sBound391 matches391 check391 hQ hd
private noncomputable def F392 : Nat := 0x297f5df98ac7b5a194122dae31fc3f9e2821a7a3ecad5caf57bd28cee5539d704afa72c5d233740008e94fcdb3bfaa41b2661097f7f39df0cbf1075a211a627f7c4a0152a7b4ec7d9f6883c90d3e040f166efad214502be786ed72cdcc6855952b0a9e4e94c3d90f978e5889c7ea44b15ed9d77adb0ebdf1872f1462f1041e1932b84c990af092dfc3bc70b6fe37764a1fbd358c039c882856360543337ce1a73c838f553a15572a0b617e09ac6e67314c46ef46200840196b68c96d26590ec8e6acc569dfa99e21158753b5444d490800b7b507ad4f5b273eb8367630b03631c68e9824eddb1e542fcbd0025714ef4479a20f1bde399f8ef3cf919ccf9a5d2233961e81c9028a3c5c03cd6de3b08e50ac327c7064fd2ae76a09237cea26e9dbd7bec44b4f5975bc8f9794e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T392 : Nat := 3628410392018944
private noncomputable def S392 : Nat := 60236288
private noncomputable def exps392 : List (Nat × Nat) := [(2, 18), (7, 12)]
private noncomputable def certs392 : List (Nat × Gap) := [(1,⟨rootShift (F392*1) 0x9ef5da53da5689d8c5c9e5d 1383 4, 13010047, 30220153, 23347078, 54231339⟩), (7,⟨rootShift (F392*7) 0xf053529460902ef6d354768 1385 4, 3076935, 44833237, 1115653, 16255896⟩), (2,⟨rootShift (F392*2) 0xe0cdcc70ae1bd17c560aa95 1384 4, 30266064, 53185519, 31585087, 55503393⟩), (14,⟨rootShift (F392*14) 0xa9ef8f001525909e1267018 1385 4, 43250406, 56528759, 33275267, 43491142⟩)]
private theorem check392 : (certs392.all fun (r,w) => w.check (F392*r) S392) = true := by decide +kernel
private theorem sBound392 : T392 < (S392+1)^2 := by decide +kernel
private theorem matches392 : (certs392.map Prod.fst) = cores (exps392.map Prod.fst) := by decide +kernel
private theorem T_eq_392 : divProd 392 = T392 := by decide +kernel
private theorem fact_392_checked : F392*T392 = factorial 392 := by
  change F392*T392 = factFrom 1 0 (300+92)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_392 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 392) : factorial 392/Q+1 ≠ y^2 := by
  rw [T_eq_392] at hd
  exact exclude exps392 certs392 fact_392_checked (by decide +kernel) (by decide +kernel)
    sBound392 matches392 check392 hQ hd
private noncomputable def F393 : Nat := 0x15c74631c99e5c63173aa104d841f3b52435f3a1cd549269a3f73d27a444b0fef421eb0f51620bfe64a327ff054ebd79b948f6a395930b47aba4be8a303b304726c810ed4e71b0a2e4a5fc46bd117f2e0d454b12be649e6316ddb91c4f6102f7fa98534e11b03e160adf8ad5290bb5f2bb9584dabfdafbb4846224cf67e1d183d5bf87040d0d8e814394811e8463f1ea4b128f9932bff553deb0bea281bb50956dcc6e4000c79055b63f11f14554ea4bfa57c94fe95ac0c1e45eb376db62d1e3947cebbfb8d573445c25ece2169ae30cf72e5cb7e42d183b5b61d263fd238db91268458eb4bceadee4fd2a3fa5d97320863a4615844cc287076c3ceac8da14697cd1d989a5d153fdd4d730f829706878ec4cee6ba89d4cb9d65ce717c3f27cddb925b719b7fd3f272b03769494bc2a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T393 : Nat := 154449
private noncomputable def S393 : Nat := 393
private noncomputable def exps393 : List (Nat × Nat) := [(3, 2), (131, 2)]
private noncomputable def certs393 : List (Nat × Gap) := [(1,⟨rootShift (F393*1) 0x1b6d9c90ef3b3783ca5cc481 1405 4, 46, 97, 175, 369⟩), (131,⟨rootShift (F393*131) 0x132bd9322e6a2161e53412c7 1408 4, 151, 176, 296, 345⟩), (3,⟨rootShift (F393*3) 0x1fabdbd26741df495d3864e8 1406 4, 19, 237, 17, 212⟩), (393,⟨rootShift (F393*393) 0x162318600492b5779550425e 1409 4, 45, 107, 143, 340⟩)]
private theorem check393 : (certs393.all fun (r,w) => w.check (F393*r) S393) = true := by decide +kernel
private theorem sBound393 : T393 < (S393+1)^2 := by decide +kernel
private theorem matches393 : (certs393.map Prod.fst) = cores (exps393.map Prod.fst) := by decide +kernel
private theorem T_eq_393 : divProd 393 = T393 := by decide +kernel
private theorem fact_393_checked : F393*T393 = factorial 393 := by
  change F393*T393 = factFrom 1 0 (300+93)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_393 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 393) : factorial 393/Q+1 ≠ y^2 := by
  rw [T_eq_393] at hd
  exact exclude exps393 certs393 fact_393_checked (by decide +kernel) (by decide +kernel)
    sBound393 matches393 check393 hQ hd
private noncomputable def F394 : Nat := 0x215931a2c01a83b7a46e193a0f8ae5f429fa809c12bdd6d3454a3aa81af235b26146e98624bce0fd684f5e1addb02d9f9f274d57f267c10959003bbc49a2e073921a53ee0474b400603ca245cfbdbfbe309ecf1c86c1226125d2d72e4bf9e867fd39e26245c2bfadd9655a2659190fc6613c20a539e84ad503dc4dd009f3829214441299829dedc730c8e37de122a2ba18aa8a786411addefa33d5bd23bbf2684429c28450a00a79377c3f2adf48bd8fa819551757addf5977ba098ae1b2cc720272812f8daa66b06673f8d57043902015a7e759fb38cc3eb0198dfb828857c36d1a456a0137fe0ddcd984f3313ecfe7fbc026ac170647ca7709f0e24edf034d466c5ebbd000febf543dde7eb89c83ab75833bbbcadec67eb519c40bc251545d6a146a0d542775874dc7f877e0643d610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T394 : Nat := 155236
private noncomputable def S394 : Nat := 394
private noncomputable def exps394 : List (Nat × Nat) := [(2, 2), (197, 2)]
private noncomputable def certs394 : List (Nat × Gap) := [(1,⟨rootShift (F394*1) 0x162a4cf94feea8ae393f576d 1409 4, 115, 288, 117, 293⟩), (197,⟨rootShift (F394*197) 0x3288deb144bdb8f93e9579b7 1413 4, 111, 239, 98, 211⟩), (2,⟨rootShift (F394*2) 0x1f58ac484112bf9304dd85fd 1410 4, 143, 306, 93, 199⟩), (394,⟨rootShift (F394*394) 0x23bbbf98fe58df730655ae95 1413 4, 27, 71, 143, 376⟩)]
private theorem check394 : (certs394.all fun (r,w) => w.check (F394*r) S394) = true := by decide +kernel
private theorem sBound394 : T394 < (S394+1)^2 := by decide +kernel
private theorem matches394 : (certs394.map Prod.fst) = cores (exps394.map Prod.fst) := by decide +kernel
private theorem T_eq_394 : divProd 394 = T394 := by decide +kernel
private theorem fact_394_checked : F394*T394 = factorial 394 := by
  change F394*T394 = factFrom 1 0 (300+94)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_394 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 394) : factorial 394/Q+1 ≠ y^2 := by
  rw [T_eq_394] at hd
  exact exclude exps394 certs394 fact_394_checked (by decide +kernel) (by decide +kernel)
    sBound394 matches394 check394 hQ hd
private noncomputable def F395 : Nat := 0x333202cfd03f6342dcfc045b92c6e1edba7d5517c7d462f50101276f60365d25bddce9a32b02e45fc1b91d0378b92049ac757067f47241c55e30d05cb560c6ee048901457cc65174ca2e188209be19ee935e92ab60a71883d24c64ee45f3da42b81896afacbc1db1323ec312ca2314d320d613f05d146a361a263e61c6340e6453a0c420d4085734c1f89c2f35dcf5755d616f1615fa20b9317ff5c3de9acee667c02616cfbe1d5d593d6eddc15484f3c1ce812e55fc01b4317dd4bedb655f24c6881b9131dadeb7db568d81437ba64773e0d6ad49216e9cf48f69b178b400a7c9f38f9aed651dfc25b978fdce7733a58009d98147c2fd0417e618b174b9d33c6991d97e1da64eb1da8280e0d104ef094617b15c98af5fda1245d2b9a074ef755c6b6e3097ecbd00c6f3865761dd9c7c2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T395 : Nat := 156025
private noncomputable def S395 : Nat := 395
private noncomputable def exps395 : List (Nat × Nat) := [(5, 2), (79, 2)]
private noncomputable def certs395 : List (Nat × Gap) := [(1,⟨rootShift (F395*1) 0x23c7599259b5b5b925537bf5 1413 4, 67, 206, 94, 289⟩), (79,⟨rootShift (F395*79) 0x20340f1a257876077f8bd72a 1416 4, 155, 213, 147, 202⟩), (5,⟨rootShift (F395*5) 0x20005f20b715307fc76c744f 1414 4, 7, 8, 344, 393⟩), (395,⟨rootShift (F395*395) 0x399b6bca3b99c0cb4d502817 1418 4, 45, 137, 113, 344⟩)]
private theorem check395 : (certs395.all fun (r,w) => w.check (F395*r) S395) = true := by decide +kernel
private theorem sBound395 : T395 < (S395+1)^2 := by decide +kernel
private theorem matches395 : (certs395.map Prod.fst) = cores (exps395.map Prod.fst) := by decide +kernel
private theorem T_eq_395 : divProd 395 = T395 := by decide +kernel
private theorem fact_395_checked : F395*T395 = factorial 395 := by
  change F395*T395 = factFrom 1 0 (300+95)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_395 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 395) : factorial 395/Q+1 ≠ y^2 := by
  rw [T_eq_395] at hd
  exact exclude exps395 certs395 fact_395_checked (by decide +kernel) (by decide +kernel)
    sBound395 matches395 check395 hQ hd
private noncomputable def F396 : Nat := 0x3b7cb4c48a3c395dd5e5fddd4f6c02f68ddda4fdb4763e3adf62ef41b5676d1cceb8440b8f00c704004d5cb1a1611e2a26bc52bd5b786b0bc35d6332ba2d2ab5d84b9529d2475646bde6f146d9978057a99d92623d5bc6f1ae9df2b5a360391f2bd59a38b821bf3ea497fef1e807cfce046f18af3546979e1487912212addb670dd59db2e89f6e25ec71f020cff425bf20af225cd6a9465eea03445c55f0897ae9756eb5096f321f2b395064a21eec36df16574bc1670aedd22c29bb54b8e0a61ae0a53e9deadb7e5546abc8cccbfe62f721934934cdb55368db5812265ebd1ace26ca163fb56a5f5a8a4fca9923938e9f5327e6ba44c95bc928b9f76533609708a0ed39298423290c41db62664f739f11b66efed88b1fafd7d021f62ef6cf0ffeac942ba9f6c40bbbb8f954c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T396 : Nat := 239473065324351559827456
private noncomputable def S396 : Nat := 489359852587
private noncomputable def exps396 : List (Nat × Nat) := [(2, 18), (3, 18), (11, 9)]
private noncomputable def certs396 : List (Nat × Gap) := [(1,⟨rootShift (F396*1) 0x84c437f0158fa2f8fab3759 1387 4, 70400016367, 425636356006, 77848673132, 470670708073⟩), (11,⟨rootShift (F396*11) 0xa01f557708c1f0d4d7dffd7 1389 4, 46406604347, 281546754755, 56711480564, 344065969377⟩), (3,⟨rootShift (F396*3) 0x994e36d6627dd5bb3d65ac8 1388 4, 259247559087, 442298323747, 69988656241, 119406583598⟩), (33,⟨rootShift (F396*33) 0xb8e4b71b7450e6a538fe784 1390 4, 377984676894, 466476237325, 348494806285, 430082370796⟩), (2,⟨rootShift (F396*2) 0xbbc2997da98a3ced121feaf 1388 4, 7136080349, 342444761733, 7229337047, 346919945050⟩), (22,⟨rootShift (F396*22) 0xe27280117f69b50200e7eed 1390 4, 22390318197, 426291789457, 7869165760, 149821933027⟩), (6,⟨rootShift (F396*6) 0xd8ce87459a825f475aaab3c 1389 4, 80780082643, 441989210187, 11505697614, 62953565219⟩), (66,⟨rootShift (F396*66) 0x82bd48afe981a340cef677e 1390 4, 50712476195, 279187321809, 85674931869, 471666078436⟩)]
private theorem check396 : (certs396.all fun (r,w) => w.check (F396*r) S396) = true := by decide +kernel
private theorem sBound396 : T396 < (S396+1)^2 := by decide +kernel
private theorem matches396 : (certs396.map Prod.fst) = cores (exps396.map Prod.fst) := by decide +kernel
private theorem T_eq_396 : divProd 396 = T396 := by decide +kernel
private theorem fact_396_checked : F396*T396 = factorial 396 := by
  change F396*T396 = factFrom 1 0 (300+96)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_396 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 396) : factorial 396/Q+1 ≠ y^2 := by
  rw [T_eq_396] at hd
  exact exclude exps396 certs396 fact_396_checked (by decide +kernel) (by decide +kernel)
    sBound396 matches396 check396 hQ hd
private noncomputable def F397 : Nat := 0xbc89db05784fd85117309debaa06a92c92da0298316bf092f728232dae62f98ca0fbf711fe431efc608734f424e8a5770369dc8d159d50d90451c2d77f4b096719e691f53a5daf5727bedac379256fdeb72f8f8ae21472b5d6843cec5bf8a1b614cb0d3bca11ad2d70bb753b90ef72a41a868d6cc1c6c9b1268859c4d80d6d7d4e2fd208e37127d15ac0a84ddbbe0b3aa608498d5e21459fe1ba2950c69d59ed426f4c5a92b4f88afefc780bbad46726d37b6c2e699e1bf1b17a76284c3c5d9bb4797b5d180e153d484b96ac861eaa926e84b1a328b2a69446eccc6ed945af14dba90d7693a73ebd82f924dedbd1be309fab38037af07fed419bf6d5b9b403cb70bb20d33384aef233d3a33bde094656c9364319ab4bed46163a9cd1daf1eb9c177652dbedbf929c782ae1d4d3218de7a5538b900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T397 : Nat := 397
private noncomputable def S397 : Nat := 19
private noncomputable def exps397 : List (Nat × Nat) := [(397, 1)]
private noncomputable def certs397 : List (Nat × Gap) := [(1,⟨rootShift (F397*1) 0x2549bf259864a4104b50b543 1426 4, 4, 5, 13, 16⟩), (397,⟨rootShift (F397*397) 0x77c596312427b99c0acf3303 1431 4, 11, 16, 9, 13⟩)]
private theorem check397 : (certs397.all fun (r,w) => w.check (F397*r) S397) = true := by decide +kernel
private theorem sBound397 : T397 < (S397+1)^2 := by decide +kernel
private theorem matches397 : (certs397.map Prod.fst) = cores (exps397.map Prod.fst) := by decide +kernel
private theorem T_eq_397 : divProd 397 = T397 := by decide +kernel
private theorem fact_397_checked : F397*T397 = factorial 397 := by
  change F397*T397 = factFrom 1 0 (300+97)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_397 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 397) : factorial 397/Q+1 ≠ y^2 := by
  rw [T_eq_397] at hd
  exact exclude exps397 certs397 fact_397_checked (by decide +kernel) (by decide +kernel)
    sBound397 matches397 check397 hQ hd
private noncomputable def F398 : Nat := 0xbc1095a59df5981848a8c6b08a14cb7b93c4e1240821b2dd35922acf037f0712b529a4c2d519c95c39b151c3eec92ffbdc2b341e18c6bac6762863ccaa119a1a4ca64ffbafed87a9e940f2a7f78e2fe917353aeba8e8a873c5e5acb096ea7fdb92cfafef18ad4a548ff773022b9615162f0ab78591b10ff062414119e5a90d600bbd35349ad491d930b72b18eb4548f31aae375b7c1fe6e59730b0497f5ca2625f366a64a30fda549ddcf5d08642809f028c7ab415bbf16bf0b5f9139d16e84ec5634eabf9c36f3c7c36d0d3f84677f8fa7635b18b01f5eb61c309ab0853043076c4493f9b003b5dd6e7cb5ef122e78567f378d67244ccca91d8ad8800a23218c222dbeb1ce05474cf5ad3109f161da3c0fce129af5e63ac2e9d85451b5c161cfc635f83e6135a48754aef6a28caa2c6427fb7980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T398 : Nat := 158404
private noncomputable def S398 : Nat := 398
private noncomputable def exps398 : List (Nat × Nat) := [(2, 2), (199, 2)]
private noncomputable def certs398 : List (Nat × Gap) := [(1,⟨rootShift (F398*1) 0x2555c2eedaff34c63ef24294 1426 4, 121, 166, 199, 273⟩), (199,⟨rootShift (F398*199) 0x54b1040ff629736b4860d136 1430 4, 95, 124, 249, 325⟩), (2,⟨rootShift (F398*2) 0x69996e87a4851594246428b6 1427 4, 51, 100, 178, 349⟩), (398,⟨rootShift (F398*398) 0x77c596312427b99c0acf3303 1431 4, 132, 191, 179, 259⟩)]
private theorem check398 : (certs398.all fun (r,w) => w.check (F398*r) S398) = true := by decide +kernel
private theorem sBound398 : T398 < (S398+1)^2 := by decide +kernel
private theorem matches398 : (certs398.map Prod.fst) = cores (exps398.map Prod.fst) := by decide +kernel
private theorem T_eq_398 : divProd 398 = T398 := by decide +kernel
private theorem fact_398_checked : F398*T398 = factorial 398 := by
  change F398*T398 = factFrom 1 0 (300+98)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_398 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 398) : factorial 398/Q+1 ≠ y^2 := by
  rw [T_eq_398] at hd
  exact exclude exps398 certs398 fact_398_checked (by decide +kernel) (by decide +kernel)
    sBound398 matches398 check398 hQ hd
theorem band_389_399 {n Q y : Nat} (lo : 389 ≤ n) (hi : n < 399) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn389 : n=389
  · subst n; exact exclude_389 hQ hd
  by_cases hn390 : n=390
  · subst n; exact exclude_390 hQ hd
  by_cases hn391 : n=391
  · subst n; exact exclude_391 hQ hd
  by_cases hn392 : n=392
  · subst n; exact exclude_392 hQ hd
  by_cases hn393 : n=393
  · subst n; exact exclude_393 hQ hd
  by_cases hn394 : n=394
  · subst n; exact exclude_394 hQ hd
  by_cases hn395 : n=395
  · subst n; exact exclude_395 hQ hd
  by_cases hn396 : n=396
  · subst n; exact exclude_396 hQ hd
  by_cases hn397 : n=397
  · subst n; exact exclude_397 hQ hd
  by_cases hn398 : n=398
  · subst n; exact exclude_398 hQ hd
  omega

private noncomputable def F399 : Nat := 0x780f1ddd83b07783101f02a29739f4eaaeb73fbe30f7d8281050677aa891385511d8c7d44a875c57230a819783ef77e8e8cf87cea6d92fc689f03540223af576d828f64a93f9036de3b6ab9538cf37c362be1eb43e32b72fa060dfe67d7995f0e15157fcd0c96a88ab21bd09d60924c4d9ce5660f322ddea2871729205c585948451ccc4c5e7f11d60da6edb31d396af5fe69321e247b57b17e55676cc5731b1f3d99ccf9b8cff7d4597a323cd0d27ddfa430c97d10634e691936bb35d8b04c8321efbfd6b438338b97a77bb6f8aa23edc6f8968c5578fba4bbbddb4db299c3672b667a9823d5e48ad80c1f26e5846bf026fcaea67c6aad801fe097f1aa798cad5a40829694ff216dc41a40448021baacf1e58ffea30cd619ba7aefbfc656cbd69f3c78d66caed3c4216a604bd708ffc7e7da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T399 : Nat := 25344958401
private noncomputable def S399 : Nat := 159201
private noncomputable def exps399 : List (Nat × Nat) := [(3, 4), (7, 4), (19, 4)]
private noncomputable def certs399 : List (Nat × Gap) := [(1,⟨rootShift (F399*1) 0x2eba3d309691fcb27503930b 1422 4, 84873, 105644, 88526, 110191⟩), (19,⟨rootShift (F399*19) 0x2ae14daa146f39ae810ba9c0 1424 4, 28040, 102769, 32889, 120541⟩), (7,⟨rootShift (F399*7) 0x23529a4ceef13d809ba5c569 1423 4, 54866, 82669, 54347, 81887⟩), (133,⟨rootShift (F399*133) 0x206a0fb60acef26dccb47f6d 1425 4, 8806, 142725, 1117, 18104⟩), (3,⟨rootShift (F399*3) 0x35f4cdc86fcb5c6c5fb1e663 1423 4, 27284, 27601, 142617, 144274⟩), (57,⟨rootShift (F399*57) 0x31837f84b5ea81c4d6be0484 1425 4, 4073, 114665, 4296, 120943⟩), (21,⟨rootShift (F399*21) 0x28c97f8d2fb311c93f54550f 1424 4, 144533, 145342, 46272, 46531⟩), (399,⟨rootShift (F399*399) 0x256dc6a38e5c7871d6e74a76 1426 4, 13443, 16861, 122572, 153737⟩)]
private theorem check399 : (certs399.all fun (r,w) => w.check (F399*r) S399) = true := by decide +kernel
private theorem sBound399 : T399 < (S399+1)^2 := by decide +kernel
private theorem matches399 : (certs399.map Prod.fst) = cores (exps399.map Prod.fst) := by decide +kernel
private theorem T_eq_399 : divProd 399 = T399 := by decide +kernel
private theorem fact_399_checked : F399*T399 = factorial 399 := by
  change F399*T399 = factFrom 1 0 (300+99)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_399 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 399) : factorial 399/Q+1 ≠ y^2 := by
  rw [T_eq_399] at hd
  exact exclude exps399 certs399 fact_399_checked (by decide +kernel) (by decide +kernel)
    sBound399 matches399 check399 hQ hd
private noncomputable def F400 : Nat := 0x26f2f27e68b377ff0d54318e5483e9ac317913b61995665ae11a9d65a39e3e32d4578d4d48ec0f08dd86ec67487e5872893ecb400c8ac8c4ca2caa1e4101e786a065df3b1ea462edefa93e1f87533304b3f68bd421d65f001284264ace311bb3e05aa9f76bc23e5928c4ddabdf4f966a48a2cf168b234341df698067f6c5c6ba6781a982874759536099c6231a99519fc50db2782fa7997dc66a88bb382a9997407875fad9ed37382edcdcc7fda2220f1848dd4d0e1bd013ed64561e0e38922a55991fe8c5819a9783ae414e07cc2757017e9f1c405e3001bd8c4d04521a4339f97131daab944fca74d5cd4af1d0265da82ede2e63c25e82cf90249f45a00bda7489bb04c049ae320e05030169859c022946629204a4c9e80f55460dd1de445721d02c6d636c782eb4347fd0bdb9997850c55c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T400 : Nat := 32768000000000000000
private noncomputable def S400 : Nat := 5724334022
private noncomputable def exps400 : List (Nat × Nat) := [(2, 30), (5, 15)]
private noncomputable def certs400 : List (Nat × Gap) := [(1,⟨rootShift (F400*1) 0x29050678f57d2333aa1018df 1411 4, 1254194528, 3151248977, 1316465969, 3307710204⟩), (5,⟨rootShift (F400*5) 0x24b0670d4c43db5c87985791 1412 4, 466557483, 5675084059, 52448572, 637970809⟩), (2,⟨rootShift (F400*2) 0x3a02b13f7147e172670a48b0 1412 4, 4015768129, 5182850867, 504033243, 650517920⟩), (10,⟨rootShift (F400*10) 0x33e2dcf1cfcd8b9f419c4bf9 1413 4, 3859790254, 4186586635, 3170379435, 3438805556⟩)]
private theorem check400 : (certs400.all fun (r,w) => w.check (F400*r) S400) = true := by decide +kernel
private theorem sBound400 : T400 < (S400+1)^2 := by decide +kernel
private theorem matches400 : (certs400.map Prod.fst) = cores (exps400.map Prod.fst) := by decide +kernel
private theorem T_eq_400 : divProd 400 = T400 := by decide +kernel
private theorem fact_400_checked : F400*T400 = factorial 400 := by
  change F400*T400 = factFrom 1 0 (400+0)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_400 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 400) : factorial 400/Q+1 ≠ y^2 := by
  rw [T_eq_400] at hd
  exact exclude exps400 certs400 fact_400_checked (by decide +kernel) (by decide +kernel)
    sBound400 matches400 check400 hQ hd
private noncomputable def F401 : Nat := 0x452ff5d8055b65c06cf2399a45d6cc533c3322259cbd4287cef830d3fafbc96eeb8597225a30545b12d03a0ea5e76362702a3cab0dba4c321a7b6c12442a8611ce0c7836b6731f940f7784f4a3c6f29f45028a244567143fcaae8736bd7abc50d67ec86b5e4b862f61d9c7204e96bf8b87e608b34c065aa4bd51b648d5fc31579e782d471d9c3dd54f8bdea18a720ec669c06208d4e8b89cbb9c838955e3eebdffe539a539215f38ceee4dde4edc6c253258e0f544a5546836ccdc597a60f32143a3a62a58c5621d2095fe3eb945af159110ca9ab3894bbb0757e7a6cd24130a36d6fbfe3589a8251a0f1e415b676719a46078ac80dda110ef138830ecabfe7b44c1c632c1db6914e2922a7749988b742fd50b618b4a319d44e446fd08bf981c524950b7ae1fce5208ba1babbb801e17e15f8f0f8ba51ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T401 : Nat := 401
private noncomputable def S401 : Nat := 20
private noncomputable def exps401 : List (Nat × Nat) := [(401, 1)]
private noncomputable def certs401 : List (Nat × Gap) := [(1,⟨rootShift (F401*1) 0xf63758b51f4affc148d7a78e 1444 4, 11, 14, 15, 19⟩), (401,⟨rootShift (F401*401) 0xc4ba29eef6b6739b741482eb 1448 4, 5, 16, 6, 19⟩)]
private theorem check401 : (certs401.all fun (r,w) => w.check (F401*r) S401) = true := by decide +kernel
private theorem sBound401 : T401 < (S401+1)^2 := by decide +kernel
private theorem matches401 : (certs401.map Prod.fst) = cores (exps401.map Prod.fst) := by decide +kernel
private theorem T_eq_401 : divProd 401 = T401 := by decide +kernel
private theorem fact_401_checked : F401*T401 = factorial 401 := by
  change F401*T401 = factFrom 1 0 (400+1)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_401 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 401) : factorial 401/Q+1 ≠ y^2 := by
  rw [T_eq_401] at hd
  exact exclude exps401 certs401 fact_401_checked (by decide +kernel) (by decide +kernel)
    sBound401 matches401 check401 hQ hd
private noncomputable def F402 : Nat := 0x1bfcf18e4ad34c55bb00bc8edd9e3a7d1c43c910a374e37da833ff999560f9af151552bbc592d791422f0886cb611d5019e6c2bfe7d0e7d83c5410ec278f1bdc6a6de42a483d37bfc8e87608e2c3c9b483f03399deb53eb585aabefe18d4cc01cef18730af812353cc9ee600b7b93172b06e970a115fa1d82bbcc94dc077212ca68e3674c1be64bb8ee4b6d59e147cffa59c4c85592d8959f99c336eb9887c6af1ef9651b8b84f0c98a0cf90b79533ed2ac6e28e5c5952e88746d43a286fde5cc83c964b9e7293ef98f304c17fe3d88af24da7318114afe8d5c96827b020481c49436f78efec05d41b48266f63aabb2f9124b73b278aacec404f4a15a965bd8625f318e9acf12498ad6e89699da2c53bc413579fe9b85407285d28ef397653fae931a880865189405faad609632828e9a94aca7967f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T402 : Nat := 26115852816
private noncomputable def S402 : Nat := 161604
private noncomputable def exps402 : List (Nat × Nat) := [(2, 4), (3, 4), (67, 4)]
private noncomputable def certs402 : List (Nat × Gap) := [(1,⟨rootShift (F402*1) 0x60c78ff913860c1d9c78a2c2 1435 4, 21223, 92640, 25455, 111113⟩), (67,⟨rootShift (F402*67) 0x5e96889577307a54e4741f65 1438 4, 118819, 146418, 129681, 159803⟩), (3,⟨rootShift (F402*3) 0x6fc05af0b5284854a17d63a9 1436 4, 2050, 3809, 86889, 161444⟩), (201,⟨rootShift (F402*201) 0x6d3888ef7fa9ed3c97e5e277 1439 4, 108457, 128932, 105051, 124883⟩), (2,⟨rootShift (F402*2) 0x446ef7da6e935ee85c40f105 1435 4, 54447, 149213, 21146, 57951⟩), (134,⟨rootShift (F402*134) 0x42e242c7e790cfb13835aa4b 1438 4, 71751, 110258, 34928, 53673⟩), (6,⟨rootShift (F402*6) 0x4f052977e29016d231e5ca63 1436 4, 28068, 141259, 5467, 27514⟩), (402,⟨rootShift (F402*402) 0x4d3b15764fdaa06287120d65 1439 4, 22343, 91358, 33492, 136945⟩)]
private theorem check402 : (certs402.all fun (r,w) => w.check (F402*r) S402) = true := by decide +kernel
private theorem sBound402 : T402 < (S402+1)^2 := by decide +kernel
private theorem matches402 : (certs402.map Prod.fst) = cores (exps402.map Prod.fst) := by decide +kernel
private theorem T_eq_402 : divProd 402 = T402 := by decide +kernel
private theorem fact_402_checked : F402*T402 = factorial 402 := by
  change F402*T402 = factFrom 1 0 (400+2)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_402 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 402) : factorial 402/Q+1 ≠ y^2 := by
  rw [T_eq_402] at hd
  exact exclude exps402 certs402 fact_402_checked (by decide +kernel) (by decide +kernel)
    sBound402 matches402 check402 hQ hd
private noncomputable def F403 : Nat := 0x6c1b480812a740833464f15c2d0404b0f6f8b0e23e6bfd7fa5c56189145ec079b4ebaba8a61a55ac6b1198bafcb4f7ca9ed54a98c0e622c784b431c592dbb6ef7690c637e956d9a78a733e1ceca128500ecd52b29c1b03723a0776851742e5faa366afb33d32e6b94fa3558e2fff6361d606cad85a7f5904512004e33a116cffbd7b87d1c3c7c4a53a4af0ec1f6f7ce48b9ef31110af396ed2dd112939816f37cbd114f9ac4f39e9a1f1a52cb21497ced3424f1ab5ce6b9336b2c9e889264dffdca16d4c997226f2863c78ae9f566a7d9aa2102fa1277ec09925896636a4106e1bda1c5ab86877548876f51b1312d07ed9b358077726d88482587091688397bb478ee00e4e84b1b4a5eea3df5c9914247cb439de113101953990b297ddf8e8784855fb1c398444a34446ba5f683e5ada4431dd0769662263c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T403 : Nat := 162409
private noncomputable def S403 : Nat := 403
private noncomputable def exps403 : List (Nat × Nat) := [(13, 2), (31, 2)]
private noncomputable def certs403 : List (Nat × Gap) := [(1,⟨rootShift (F403*1) 0xc4f8c3afedfb414bf5fe7280 1448 4, 181, 394, 17, 37⟩), (31,⟨rootShift (F403*31) 0x8d82385c79fb4362a81d1c1f 1450 4, 105, 338, 32, 103⟩), (13,⟨rootShift (F403*13) 0xda8540e0032a1aef01c5789b 1450 4, 244, 285, 125, 146⟩), (403,⟨rootShift (F403*403) 0x9cfd62035af5de638c8dacfe 1452 4, 14, 359, 11, 282⟩)]
private theorem check403 : (certs403.all fun (r,w) => w.check (F403*r) S403) = true := by decide +kernel
private theorem sBound403 : T403 < (S403+1)^2 := by decide +kernel
private theorem matches403 : (certs403.map Prod.fst) = cores (exps403.map Prod.fst) := by decide +kernel
private theorem T_eq_403 : divProd 403 = T403 := by decide +kernel
private theorem fact_403_checked : F403*T403 = factorial 403 := by
  change F403*T403 = factFrom 1 0 (400+3)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_403 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 403) : factorial 403/Q+1 ≠ y^2 := by
  rw [T_eq_403] at hd
  exact exclude exps403 certs403 fact_403_checked (by decide +kernel) (by decide +kernel)
    sBound403 matches403 check403 hQ hd
private noncomputable def F404 : Nat := 0x6b9271d0c8f7e3704fbb881a02466254bf84cf1d7ae5d8232ca777151a0aff56b2ec64cc4f03faaba9527c9c2fb26f8884e4854c535e82c20afc2ff37072fc944bbab48cbe5982558e0e2e438d04c304768c9cb47d85f4da74046e2716301eea90169e26fba3d03ad9dfb20db16d0f1521127ce22a74cbc0569a441ab33c58124b8045e10358e1088c637b271c02e940501ce03832852d16c4de560bf2faf61910b2d773a39aaac4a47b84e6f4866da17b74b770b128a4756e082ae951e6b349102d151d330b3974421e64b4928d08c741aa564d2eb5e833fc653222ade90d9ea6bd9b8a2c481da9d70c4d8503d37f701e9666de89080918751bfa198f8307a7141d498d0b3f4c5353a864788313086cdd43872208a565ab9d3b49432cb3c6cf2225890f30d1a9b7451c3fc5aad83f1238544e2296261055fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T404 : Nat := 65939264
private noncomputable def S404 : Nat := 8120
private noncomputable def exps404 : List (Nat × Nat) := [(2, 6), (101, 3)]
private noncomputable def certs404 : List (Nat × Gap) := [(1,⟨rootShift (F404*1) 0xc575e34ca257fcda7134703e 1448 4, 2226, 3511, 3229, 5093⟩), (101,⟨rootShift (F404*101) 0x9d2f36f864a927faf63d159b 1451 4, 4343, 7527, 667, 1156⟩), (2,⟨rootShift (F404*2) 0x8ba02b23b9f3f95d0af4e21f 1448 4, 3072, 4055, 6119, 8077⟩), (202,⟨rootShift (F404*202) 0xde4ad7dc6c1cc025517dd14c 1452 4, 217, 662, 2466, 7523⟩)]
private theorem check404 : (certs404.all fun (r,w) => w.check (F404*r) S404) = true := by decide +kernel
private theorem sBound404 : T404 < (S404+1)^2 := by decide +kernel
private theorem matches404 : (certs404.map Prod.fst) = cores (exps404.map Prod.fst) := by decide +kernel
private theorem T_eq_404 : divProd 404 = T404 := by decide +kernel
private theorem fact_404_checked : F404*T404 = factorial 404 := by
  change F404*T404 = factFrom 1 0 (400+4)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_404 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 404) : factorial 404/Q+1 ≠ y^2 := by
  rw [T_eq_404] at hd
  exact exclude exps404 certs404 fact_404_checked (by decide +kernel) (by decide +kernel)
    sBound404 matches404 check404 hQ hd
private noncomputable def F405 : Nat := 0x437e64e2027d90152f366442d3011de4fac9fe5391d5c6e5c4670fbc1e4465b48b25c220a66223f77be8c055bb00870ce2b0fed28ccde505f4e381505b618590908164d9b735ef7cdd6f3b3b0ffd1168008efc00cf8e67d8b96cd9733430b74ad9cfa7a2ffa27ce22a85fe7fb908d1bfdef9dace5f43e1b36d20c95eaf0b64b933899c79824e8a6e14d7b7f8560bbcd66998852c719628ed504a082646ca8b094f0c7b469f494e1786d71190864916fb860e61eb0a6b6d11361f689eabcbd1b7f214428451622475592273feb38d0607446e8ea1e7e4e6240d3be9520fda33897ac982b17b1c0b9e72779e3ea4b4c780327239a315e80e7ef27c1ee63350ecbfec7a4009fb130c5b00a8a81d8331f6d40cfe5274070b5de8fb089bf0b6cbf399111686fff1961104f48c61fea1d2a29b6cd4a494b826d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T405 : Nat := 10896201253125
private noncomputable def S405 : Nat := 3300939
private noncomputable def exps405 : List (Nat × Nat) := [(3, 20), (5, 5)]
private noncomputable def certs405 : List (Nat × Gap) := [(1,⟨rootShift (F405*1) 0xf94944c80d67b047cabe83e6 1444 4, 1859069, 2032293, 2083704, 2277859⟩), (5,⟨rootShift (F405*5) 0xdef7e67e077e49cd69c3d079 1445 4, 545933, 862943, 1740426, 2751049⟩), (3,⟨rootShift (F405*3) 0x8fecead0e445374fce229551 1444 4, 14337, 19990, 2353231, 3281097⟩), (15,⟨rootShift (F405*15) 0x80bb1888deedc366a849ea56 1445 4, 629106, 1763977, 590551, 1655871⟩)]
private theorem check405 : (certs405.all fun (r,w) => w.check (F405*r) S405) = true := by decide +kernel
private theorem sBound405 : T405 < (S405+1)^2 := by decide +kernel
private theorem matches405 : (certs405.map Prod.fst) = cores (exps405.map Prod.fst) := by decide +kernel
private theorem T_eq_405 : divProd 405 = T405 := by decide +kernel
private theorem fact_405_checked : F405*T405 = factorial 405 := by
  change F405*T405 = factFrom 1 0 (400+5)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_405 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 405) : factorial 405/Q+1 ≠ y^2 := by
  rw [T_eq_405] at hd
  exact exclude exps405 certs405 fact_405_checked (by decide +kernel) (by decide +kernel)
    sBound405 matches405 check405 hQ hd
private noncomputable def F406 : Nat := 0xa7ae00f870c8981c92da75de5d1cd3441615eabdf9a7941ed5a340b0dd20d0eac1f6011a37a8a900d811dd2b3919d3e24de5b8d385df4df43c4792e2616bc0dfc9f79e637a01f46a6085ec432abca729c96f9ed2c22da0060a345768c90716a3199dd3c7a3b7c30569073642cff169e0fd2d18c3e3da31779d0a2f0ad7c5db0fe09e5bd0746214f52d1076ad45ec88e6f4a0b342fadf988f9c257722162bb98237dabfc6336a88088fbc2c2bcae94c49b24c6878873ec69dc24aacaef86c6e9cd49b4e8785c0cb955a4db5b70c658f2b4591c6510e378efd23a9316d411c365275a320d055e05bea8abf47c92a42dcb3dfc81e0ef57129ba3d4401c4372371d76fbba08d7c1dc6b0c415356990a903c73b40398c9e19f11a5e3da4fe4685b780b57c05c04315fb04a8936eecf517280203fd2964aae31ec8d4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T406 : Nat := 27170906896
private noncomputable def S406 : Nat := 164836
private noncomputable def exps406 : List (Nat × Nat) := [(2, 4), (7, 4), (29, 4)]
private noncomputable def certs406 : List (Nat × Gap) := [(1,⟨rootShift (F406*1) 0x9e284fdc5087793b6250b17b 1452 4, 1200, 1393, 141457, 164208⟩), (29,⟨rootShift (F406*29) 0xeaf3ed1e7ac75c703e262518 1455 4, 623, 67657, 1089, 118264⟩), (7,⟨rootShift (F406*7) 0xef1c92ef614c9bbc9957926f 1454 4, 48003, 80990, 65531, 110563⟩), (203,⟨rootShift (F406*203) 0xb19b8ef95ebd3cb26f2186af 1456 4, 82071, 86179, 99592, 104577⟩), (2,⟨rootShift (F406*2) 0xdfab1eb0c92b5dcb264f0bbe 1453 4, 127673, 163357, 1585, 2028⟩), (58,⟨rootShift (F406*58) 0xa62301ab7f486881868a7891 1455 4, 97157, 99534, 92947, 95221⟩), (14,⟨rootShift (F406*14) 0xa913d37e3715b1efea65b607 1454 4, 6625, 24362, 43298, 159219⟩), (406,⟨rootShift (F406*406) 0xfb2cd67e87e0205b7670dd6c 1457 4, 45527, 64799, 109596, 155989⟩)]
private theorem check406 : (certs406.all fun (r,w) => w.check (F406*r) S406) = true := by decide +kernel
private theorem sBound406 : T406 < (S406+1)^2 := by decide +kernel
private theorem matches406 : (certs406.map Prod.fst) = cores (exps406.map Prod.fst) := by decide +kernel
private theorem T_eq_406 : divProd 406 = T406 := by decide +kernel
private theorem fact_406_checked : F406*T406 = factorial 406 := by
  change F406*T406 = factFrom 1 0 (400+6)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_406 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 406) : factorial 406/Q+1 ≠ y^2 := by
  rw [T_eq_406] at hd
  exact exclude exps406 certs406 fact_406_checked (by decide +kernel) (by decide +kernel)
    sBound406 matches406 check406 hQ hd
private noncomputable def F407 : Nat := 0x29b38d18b9c3f1d4cbfa58565ab59c3e9a58d28ea942861cfc3fda2c79473ae6dfe5c9519ddff3b5b6dcaaca15224094320b97664ffb03ec47d0daf86da94b7e89b4d5d166ab372e05f3bdc7e70ca793dd02addd9019d06f9ff9842440fd76c133ee6d012501c97bed0e988d5c3b3b1d7c88bb8878e6cb514a90cb6323a001362c8017217e46b9c69a473bd9bbf4c9a3f231341eb9cdfcce225a1077f5151c0eee772b9e3b1adadc02db22c8c6efebf6abba45bb1901302aab117b092b97ce8ae185b6b8b7f7b621283b78b6adca1a847713de08e63234bf0a11360c723dbffd1972d9e064b18c429bf42fe6d4cb9379037c167fef31b2a53a5224995a994a379678f9fd77a08eec5c2b48dd68d3726d86a23d4d55f6c0d80ab22704b61323480ad021028fa74fb8d97b483a61203e5120df2b5262bdafc94ced9ab660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T407 : Nat := 165649
private noncomputable def S407 : Nat := 407
private noncomputable def exps407 : List (Nat × Nat) := [(11, 2), (37, 2)]
private noncomputable def certs407 : List (Nat × Gap) := [(1,⟨rootShift (F407*1) 0x13d248afc958350d983431608 1465 4, 227, 324, 110, 157⟩), (37,⟨rootShift (F407*37) 0x1a11a838e510654331b42f691 1468 4, 132, 283, 139, 298⟩), (11,⟨rootShift (F407*11) 0x17e7d11240e16781e97a48908 1467 4, 271, 295, 192, 209⟩), (407,⟨rootShift (F407*407) 0x1f70bbbb1b522d28cc2bff06f 1470 4, 105, 106, 316, 319⟩)]
private theorem check407 : (certs407.all fun (r,w) => w.check (F407*r) S407) = true := by decide +kernel
private theorem sBound407 : T407 < (S407+1)^2 := by decide +kernel
private theorem matches407 : (certs407.map Prod.fst) = cores (exps407.map Prod.fst) := by decide +kernel
private theorem T_eq_407 : divProd 407 = T407 := by decide +kernel
private theorem fact_407_checked : F407*T407 = factorial 407 := by
  change F407*T407 = factFrom 1 0 (400+7)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_407 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 407) : factorial 407/Q+1 ≠ y^2 := by
  rw [T_eq_407] at hd
  exact exclude exps407 certs407 fact_407_checked (by decide +kernel) (by decide +kernel)
    sBound407 matches407 check407 hQ hd
private noncomputable def F408 : Nat := 0x4092301ed7a626a4c00845440fb9f8aea35734a716a597c36e8f929ccce130165f3584e547333033a58e26a59ac1d208a1b34b714a0aa572e456953552cb8ec3913eccdad9323a2a09bf79ba7ffb5b2fa13eca8879e8dbee9c9e301f4322e8aa289b6b14755571b07d606f46b64c06f5bcf1e7c0541fdb46dfc718a48f402714eea3c3e47784806d2f37d4be9afeecc4105fb61b7c59dbd48cd0b80c8ee4257950eb302bb85020c9efcfa129342908b111dc000a67788838c65e94d159ebadf363136d0534dc55639669e0e82b285c3e71cace9e4d58d874f451f359c87528d765acade44d74f24c9c0a48440798d48d4cf8bb6ae1f7fd0e86365dc7aa8124ae7e0760ddaf8b5d365442b7af4d2fcd0fe6f022d8b1c130715e4ecab01134e0226e2ddd3863084b2c925f6e973f7b62441a1f94e9167633de31900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T408 : Nat := 767858691933644783616
private noncomputable def S408 : Nat := 27710263296
private noncomputable def exps408 : List (Nat × Nat) := [(2, 24), (3, 8), (17, 8)]
private noncomputable def certs408 : List (Nat × Gap) := [(1,⟨rootShift (F408*1) 0xfedd90f1d08486ea4ebb56c7 1444 4, 8381886841, 16186508488, 7581408967, 14640682095⟩), (17,⟨rootShift (F408*17) 0xf7417f282cb8c92f9f9a8ed1 1446 4, 5363691587, 8841782847, 15399841820, 25385884897⟩), (3,⟨rootShift (F408*3) 0x93258b926e51a1668b194e16 1444 4, 2281570336, 17008916915, 2591733947, 19321160814⟩), (51,⟨rootShift (F408*51) 0x8ec0d3a6b8168b2d07b11b7d 1446 4, 8353800500, 27156964027, 324466963, 1054793880⟩), (2,⟨rootShift (F408*2) 0xb43795114bb148c15143e7a7 1444 4, 12994057476, 21995120545, 16073949073, 27208471884⟩), (34,⟨rootShift (F408*34) 0xaed616d2c3545125e295d9ad 1446 4, 2242019189, 2695144198, 21533683300, 25885764891⟩), (6,⟨rootShift (F408*6) 0xd018c81e73bf2cbd6009fee5 1445 4, 13535174929, 27011959278, 9922491817, 19802178125⟩), (102,⟨rootShift (F408*102) 0xc9e2308c66d399add2c15995 1447 4, 745579892, 24375526773, 427345049, 13971354103⟩)]
private theorem check408 : (certs408.all fun (r,w) => w.check (F408*r) S408) = true := by decide +kernel
private theorem sBound408 : T408 < (S408+1)^2 := by decide +kernel
private theorem matches408 : (certs408.map Prod.fst) = cores (exps408.map Prod.fst) := by decide +kernel
private theorem T_eq_408 : divProd 408 = T408 := by decide +kernel
private theorem fact_408_checked : F408*T408 = factorial 408 := by
  change F408*T408 = factFrom 1 0 (400+8)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_408 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 408) : factorial 408/Q+1 ≠ y^2 := by
  rw [T_eq_408] at hd
  exact exclude exps408 certs408 fact_408_checked (by decide +kernel) (by decide +kernel)
    sBound408 matches408 check408 hQ hd
theorem band_399_409 {n Q y : Nat} (lo : 399 ≤ n) (hi : n < 409) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn399 : n=399
  · subst n; exact exclude_399 hQ hd
  by_cases hn400 : n=400
  · subst n; exact exclude_400 hQ hd
  by_cases hn401 : n=401
  · subst n; exact exclude_401 hQ hd
  by_cases hn402 : n=402
  · subst n; exact exclude_402 hQ hd
  by_cases hn403 : n=403
  · subst n; exact exclude_403 hQ hd
  by_cases hn404 : n=404
  · subst n; exact exclude_404 hQ hd
  by_cases hn405 : n=405
  · subst n; exact exclude_405 hQ hd
  by_cases hn406 : n=406
  · subst n; exact exclude_406 hQ hd
  by_cases hn407 : n=407
  · subst n; exact exclude_407 hQ hd
  by_cases hn408 : n=408
  · subst n; exact exclude_408 hQ hd
  omega

private noncomputable def F409 : Nat := 0xa7fd0b2556d712a2aada8f685e333e490aa3fbb3fabe9666120de4053285c73ae7a8abe8ee0ce6ea9ada98b93e036c06f263ac76c21472fe246f14436530cca13dc9305b3e550ba9d83080a998a02cdd8a7e7ea310a172b58607387afb9d31b1efd7ed447d8efd61fe08716c99beef39c6cd06b88535ec913ca345ff127d03187e8296d9f37e068817b9e1253b8f72c2fd33ea7cff3a1776a5ff091ddcf8678074ebc035d68974fddb99e8b53eff22bfad4940ae3834dea38ea22c1ec57fa5a29bf78e05486015936cc8267de1098cfb5eb89892d0394725e47cdc1ee269c1135abaeee87fae6fc89ca97c7210e734270b88006ac1e8bee5d7de925ce3707082aa82ce90918db1d65c749a6bd1f2c301de9be5f7b6318249adb288c4e32b2b2b2ab5ca6d774ea85300b9bf8a9335bf841075fcf60e497fda7efaeb7a40dc3900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T409 : Nat := 409
private noncomputable def S409 : Nat := 20
private noncomputable def exps409 : List (Nat × Nat) := [(409, 1)]
private noncomputable def certs409 : List (Nat × Gap) := [(1,⟨rootShift (F409*1) 0x2780c59d961ddc4f146e13aaa 1478 4, 3, 4, 13, 17⟩), (409,⟨rootShift (F409*409) 0x3e816ba41dd654da1205ff319 1483 4, 5, 17, 3, 10⟩)]
private theorem check409 : (certs409.all fun (r,w) => w.check (F409*r) S409) = true := by decide +kernel
private theorem sBound409 : T409 < (S409+1)^2 := by decide +kernel
private theorem matches409 : (certs409.map Prod.fst) = cores (exps409.map Prod.fst) := by decide +kernel
private theorem T_eq_409 : divProd 409 = T409 := by decide +kernel
private theorem fact_409_checked : F409*T409 = factorial 409 := by
  change F409*T409 = factFrom 1 0 (400+9)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_409 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 409) : factorial 409/Q+1 ≠ y^2 := by
  rw [T_eq_409] at hd
  exact exclude exps409 certs409 fact_409_checked (by decide +kernel) (by decide +kernel)
    sBound409 matches409 check409 hQ hd
private noncomputable def F410 : Nat := 0x415530a3fa8465f11de420891e811f1ee171a3519d79421614416ad46c9a67bddf1868d71cfe73ace5c923feb02e4cf53c95ce38ecb7204e2a760bed1dbcca69569c2ae83e50a34e90444ba799d2bc8ca385aad4682f7eaf0ef9a738ce697930d520d1371a720730f9842767938364287782ae8a517fc3be8ace818ad6b688919baa4b9cf79fbae933e3922af5219f771f93adf354f73cfe7acd898c364803a9eb1ab7c5dca5501dfe7eb4a3ff35f451f0812bc844022db58602b27e169093de64d339ea24bb138026b4632abb01735a54c768b1c3c3159b09d30728babb58c527ab20140f15dc13990163bf5da52a151e79769970e4383f143bf05609b56fbc963d55694eb9e7609080e7f519e2947ee79ef55d210c11eff6889f54e835056869b55001f444ee335fdab4ce7689fd7e3041dd1c9f951bf9b040f88ce9a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T410 : Nat := 28257610000
private noncomputable def S410 : Nat := 168100
private noncomputable def exps410 : List (Nat × Nat) := [(2, 4), (5, 4), (41, 4)]
private noncomputable def certs410 : List (Nat × Gap) := [(1,⟨rootShift (F410*1) 0x1fac0312f12150559b8ca2249 1470 4, 73188, 108601, 68881, 102210⟩), (41,⟨rootShift (F410*41) 0x13c908f2458c88aab3b362679 1472 4, 10337, 60576, 28559, 167359⟩), (5,⟨rootShift (F410*5) 0x1c5406c2759232882cd780180 1471 4, 56733, 128161, 39217, 88592⟩), (205,⟨rootShift (F410*205) 0x11b24e132746ba5fae383ee5b 1473 4, 154649, 166403, 116217, 125050⟩), (2,⟨rootShift (F410*2) 0x16653af325e1bc921922f39f8 1470 4, 6559, 138944, 2346, 49697⟩), (82,⟨rootShift (F410*82) 0x1bfb0a868d9fd9d27c837d867 1473 4, 39094, 68637, 61013, 107120⟩), (10,⟨rootShift (F410*10) 0x1407f5011af878eabcc8195e3 1471 4, 1679, 108760, 1876, 121521⟩), (410,⟨rootShift (F410*410) 0x1906d19935f250f9503766ad5 1474 4, 98359, 104938, 66679, 71139⟩)]
private theorem check410 : (certs410.all fun (r,w) => w.check (F410*r) S410) = true := by decide +kernel
private theorem sBound410 : T410 < (S410+1)^2 := by decide +kernel
private theorem matches410 : (certs410.map Prod.fst) = cores (exps410.map Prod.fst) := by decide +kernel
private theorem T_eq_410 : divProd 410 = T410 := by decide +kernel
private theorem fact_410_checked : F410*T410 = factorial 410 := by
  change F410*T410 = factFrom 1 0 (400+10)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_410 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 410) : factorial 410/Q+1 ≠ y^2 := by
  rw [T_eq_410] at hd
  exact exclude exps410 certs410 fact_410_checked (by decide +kernel) (by decide +kernel)
    sBound410 matches410 check410 hQ hd
private noncomputable def F411 : Nat := 0x10bbc1b08b3ca3b394255e1c3fa7458acbb8865c8c49165afab66ed4900ea5c2b49832efcb100d0dd4af9fd12044cb952d68bd47f6f008fe50dcb72b92297dcca263be772d28f47bb7eed0787c1cb8b8dc1b72914a820388e975ddf7b3f45c6e05d307ba4c10baef52cb813052abd0f48fb9514aea3378b24075ce1c5acb3bf19686bcc58296d999f1e88bb0efc2a93245d181e836934b2546480526600f588bbed6b9b17d468b0b5ef0cafe8d84cc4bfb52a79adf52be4695f813fab92b2f546160e0145cd2a25f7edfdba6d5c9e59bfa20db4ff20131cd2fc51377bb6d0ed659110b63bebec414a86f543e8c5e37b9ecb12f327f77842f8db700e6fbb34ad520ad21ee8edf949d725540ebc0b736fc295e3157a9106b88c857b1162796977ad3da44fbf3685dcf6000fbf6da6589da7c9fb58581904bdf92bddb7edef031c4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T411 : Nat := 168921
private noncomputable def S411 : Nat := 411
private noncomputable def exps411 : List (Nat × Nat) := [(3, 2), (137, 2)]
private noncomputable def certs411 : List (Nat × Gap) := [(1,⟨rootShift (F411*1) 0x3e94ec2a0458e1458c2d1029d 1483 4, 19, 20, 381, 401⟩), (137,⟨rootShift (F411*137) 0x2ac6140963b82a46ae660c897 1486 4, 10, 89, 39, 347⟩), (3,⟨rootShift (F411*3) 0x2421af15dced0b82c2423c589 1483 4, 95, 404, 4, 17⟩), (411,⟨rootShift (F411*411) 0x31640faf800910fcb3a2210e8 1487 4, 61, 172, 133, 375⟩)]
private theorem check411 : (certs411.all fun (r,w) => w.check (F411*r) S411) = true := by decide +kernel
private theorem sBound411 : T411 < (S411+1)^2 := by decide +kernel
private theorem matches411 : (certs411.map Prod.fst) = cores (exps411.map Prod.fst) := by decide +kernel
private theorem T_eq_411 : divProd 411 = T411 := by decide +kernel
private theorem fact_411_checked : F411*T411 = factorial 411 := by
  change F411*T411 = factFrom 1 0 (400+11)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_411 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 411) : factorial 411/Q+1 ≠ y^2 := by
  rw [T_eq_411] at hd
  exact exclude exps411 certs411 fact_411_checked (by decide +kernel) (by decide +kernel)
    sBound411 matches411 check411 hQ hd
private noncomputable def F412 : Nat := 0x10a6fca5974120b7cac053c18c0ca9e65e798c0b57fbf7cbbe45992231c343ece0c603c49f5a8a71e9a52cc54feda3ebaa849dd388170ebdba72b3b7deace697bebeef5d297d25ef87ad719d0fc182089e9af561fe63fbc65a36510d05f1cb15937686205538127da23a44e46dd9f7dbc6ad8bf8aa9b5c22e8c6373b8f4406b0f5452879fbbcec63fe0e9871458a3a45937f24b3c680964d52e4e3d01651adb197994e8e3e91e7e8b16bd26854009a3b204eafeaaadb8ef40d5f54da909d9292056f0ad0628833bf383819bf268a0dbc8a5ab8da3741295e884c2db8209c9a0170b3acce0b141ab875373a9b21137b361d28835791befa127811a68d4df4cf781fc3eab58d93099d06efc2c2e41a277769b5d67d8515b9195d79850e9abfb9f5f286192e84ebcc57df58049caaeb77c8520c372c70b71ca4e4f3f51434f71c4afe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T412 : Nat := 69934528
private noncomputable def S412 : Nat := 8362
private noncomputable def exps412 : List (Nat × Nat) := [(2, 6), (103, 3)]
private noncomputable def certs412 : List (Nat × Gap) := [(1,⟨rootShift (F412*1) 0x3ebbe722059a7f67f984ff629 1483 4, 2945, 7753, 362, 953⟩), (103,⟨rootShift (F412*103) 0x31736f1a604c9b24be8978d33 1486 4, 52, 301, 1437, 8318⟩), (2,⟨rootShift (F412*2) 0x2c5c10f3c38decfba1d0b2afb 1483 4, 3958, 6963, 2467, 4340⟩), (206,⟨rootShift (F412*206) 0x22f79255ff391322f68ff3e56 1486 4, 6526, 8231, 111, 140⟩)]
private theorem check412 : (certs412.all fun (r,w) => w.check (F412*r) S412) = true := by decide +kernel
private theorem sBound412 : T412 < (S412+1)^2 := by decide +kernel
private theorem matches412 : (certs412.map Prod.fst) = cores (exps412.map Prod.fst) := by decide +kernel
private theorem T_eq_412 : divProd 412 = T412 := by decide +kernel
private theorem fact_412_checked : F412*T412 = factorial 412 := by
  change F412*T412 = factFrom 1 0 (400+12)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_412 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 412) : factorial 412/Q+1 ≠ y^2 := by
  rw [T_eq_412] at hd
  exact exclude exps412 certs412 fact_412_checked (by decide +kernel) (by decide +kernel)
    sBound412 matches412 check412 hQ hd
private noncomputable def F413 : Nat := 0x2b06c69eb4ca8e0fdcedab0b6cc322783301e9445f7a86b7a086c8bc7a31ad482da34b7255b6c9f3d5945c140c708375cd63ad63cba77716281423e21761cbbe75deab4c009ecc2f6d25c3d6d4683521572108d6211e65f8b52f572b836f185be94ccb592a6d7914529a035add89c3585fffcc97860848429bbd7e99d2ef87c68f661f4c2a67c881b238c8913fd8ec976859c47e55b0d2afe23cfca9b36bdf1c98a33c6cf0645b2589784319bf603f29c0caac8addb0f2e2498357b50c7ddea8d866ddbd15f096a12b42b3a72cff764423874165586d69877a9e96e0da3bd0f24d1cf6c7a9ea0bc01af4ba3a0a2878988dfd5ce899a816761b54501b4f3e1782090dcd5829f303a920cbda43ad7abe01bba525bb18a873252e0db36aaabaf1a7f4f1a6c412144c4da2770cd4ef0346bbe0b2cbdbd2e1320087654ae5efcb60798e2e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T413 : Nat := 170569
private noncomputable def S413 : Nat := 413
private noncomputable def exps413 : List (Nat × Nat) := [(7, 2), (59, 2)]
private noncomputable def certs413 : List (Nat × Gap) := [(1,⟨rootShift (F413*1) 0x4e0e24c6b54be36c98fb541b6 1491 4, 13, 249, 20, 383⟩), (59,⟨rootShift (F413*59) 0x514ba0d00600bebe843a153c5 1494 4, 349, 358, 194, 199⟩), (7,⟨rootShift (F413*7) 0x7602295dd0182b12ae2aed4d8 1493 4, 41, 59, 262, 377⟩), (413,⟨rootShift (F413*413) 0x7ae8396bcf08f66a3cfc33c26 1496 4, 118, 335, 31, 88⟩)]
private theorem check413 : (certs413.all fun (r,w) => w.check (F413*r) S413) = true := by decide +kernel
private theorem sBound413 : T413 < (S413+1)^2 := by decide +kernel
private theorem matches413 : (certs413.map Prod.fst) = cores (exps413.map Prod.fst) := by decide +kernel
private theorem T_eq_413 : divProd 413 = T413 := by decide +kernel
private theorem fact_413_checked : F413*T413 = factorial 413 := by
  change F413*T413 = factFrom 1 0 (400+13)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_413 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 413) : factorial 413/Q+1 ≠ y^2 := by
  rw [T_eq_413] at hd
  exact exclude exps413 certs413 fact_413_checked (by decide +kernel) (by decide +kernel)
    sBound413 matches413 check413 hQ hd
private noncomputable def F414 : Nat := 0xa1fc14ca291ae3e61af97355c372d68f5dc9585130f17405761350ddbc06d57e1275e5f1a2ac5700515d68287ac235aafd66b056c0d09552874e97a18ba2a2a4e63ef76afabb1581f9f893e1df20662f5ecd79c2c1f2395b79dcaaa6c9255add7f469007f5aac3adbef872cb4e4debec9ac68834cb97e35a469215f8521d554700318f3ef95dc781b946755e6ab86a7533a1ea6a0f29ed5afb32271495910498dd5c208464d6941e83da69fe0eb5c2603ccbcc92c3f2c01a998934c8b9ddd1ec524a51b15938c12f8ec94f54084bb0acc12111cc69dbb9c17b681c8696cc4d76c6ec4dce68dcb578b8a31e205b5e61462f0aae1895a0b2ad8226f0149276cfc3c84d30dc4f4b102226efcc430fab3e725014acd5acc814b666241ca4dc71e8f357e78ab65bda716f036536587a7dfc931adcd7f60eb1c6fbd60947da87ea0ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T414 : Nat := 5035029816707136
private noncomputable def S414 : Nat := 70957944
private noncomputable def exps414 : List (Nat × Nat) := [(2, 6), (3, 12), (23, 6)]
private noncomputable def certs414 : List (Nat × Gap) := [(1,⟨rootShift (F414*1) 0x283a79b835083ea8ea68cf68b 1478 4, 17917859, 30530893, 32590685, 55532456⟩), (23,⟨rootShift (F414*23) 0x218d85b628576049ef6edb42f 1480 4, 11424301, 61257144, 4622116, 24783803⟩), (3,⟨rootShift (F414*3) 0x2e73a7b8f9e8b1c8c1f4b6d70 1479 4, 716135, 4873857, 10076343, 68577370⟩), (69,⟨rootShift (F414*69) 0x26be5377234629945b787051d 1481 4, 49075711, 60751554, 10545157, 13054007⟩), (2,⟨rootShift (F414*2) 0x38e43e61a1a72aba5328bd7b3 1479 4, 15872593, 24692325, 30437214, 47349893⟩), (46,⟨rootShift (F414*46) 0x2f736b400e7781f706c46b03c 1481 4, 2830697, 5414129, 36478665, 69770872⟩), (6,⟨rootShift (F414*6) 0x20d8ab859e2b4512f141ceada 1479 4, 5919166, 8661127, 47687349, 69777767⟩), (138,⟨rootShift (F414*138) 0x36caa19621854e4f9cb087ec9 1482 4, 5671128, 38365247, 7817111, 52882847⟩)]
private theorem check414 : (certs414.all fun (r,w) => w.check (F414*r) S414) = true := by decide +kernel
private theorem sBound414 : T414 < (S414+1)^2 := by decide +kernel
private theorem matches414 : (certs414.map Prod.fst) = cores (exps414.map Prod.fst) := by decide +kernel
private theorem T_eq_414 : divProd 414 = T414 := by decide +kernel
private theorem fact_414_checked : F414*T414 = factorial 414 := by
  change F414*T414 = factFrom 1 0 (400+14)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_414 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 414) : factorial 414/Q+1 ≠ y^2 := by
  rw [T_eq_414] at hd
  exact exclude exps414 certs414 fact_414_checked (by decide +kernel) (by decide +kernel)
    sBound414 matches414 check414 hQ hd
private noncomputable def F415 : Nat := 0x6fb6d15c7a2b93ae8b953de92085bb8fa46755d1dcefc6238dda1fe8b498953a365d36cb1b02f28262f265690056d4bdb118ba7b95dc790438fbdd12cff9028725785188457137f121949a3f1ca065332a3024d6241e7b8655344b0ec0f670f008f2c8a298eb0344743f88d8c46041f0e797966fde1479da99967a5c674b67deef0f9ce9bca1d0d899fa218acf79818a2b13b19fe205c05e238cb1d8428386004f7f93b5ed786ec4975ee11592bbd6b696f87fe91fd70a5d27c4545423f4c323572e31ecb3c8e1343e5a4efc6abbfa49373bb5346a230174eb4b2d0652ffdb34e4c9e09fb3f42e9f2072987f271ae4860493a61e97866a424c9a3e806bb86a927123a3b68e2d55ce7364407f82dc549f74671e23f87b052023bb90863c9ad73d670336192752d817baf7bb1c47c85c1b74557c6fb7cc7fd87a85328bfb7c94d3e4f5ce95000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T415 : Nat := 172225
private noncomputable def S415 : Nat := 415
private noncomputable def exps415 : List (Nat × Nat) := [(5, 2), (83, 2)]
private noncomputable def certs415 : List (Nat × Gap) := [(1,⟨rootShift (F415*1) 0x60e1f3bb5f5b1652d0e083aef 1500 4, 140, 151, 331, 357⟩), (83,⟨rootShift (F415*83) 0x5512f17e020d4c7d1bca3e8bf 1503 4, 3, 322, 1, 107⟩), (5,⟨rootShift (F415*5) 0x56a78a52f45b61bd2705d2fd4 1501 4, 14, 29, 197, 408⟩), (415,⟨rootShift (F415*415) 0x4c17add9cdff9e489bb1255b6 1504 4, 16, 225, 17, 239⟩)]
private theorem check415 : (certs415.all fun (r,w) => w.check (F415*r) S415) = true := by decide +kernel
private theorem sBound415 : T415 < (S415+1)^2 := by decide +kernel
private theorem matches415 : (certs415.map Prod.fst) = cores (exps415.map Prod.fst) := by decide +kernel
private theorem T_eq_415 : divProd 415 = T415 := by decide +kernel
private theorem fact_415_checked : F415*T415 = factorial 415 := by
  change F415*T415 = factFrom 1 0 (400+15)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_415 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 415) : factorial 415/Q+1 ≠ y^2 := by
  rw [T_eq_415] at hd
  exact exclude exps415 certs415 fact_415_checked (by decide +kernel) (by decide +kernel)
    sBound415 matches415 check415 hQ hd
private noncomputable def F416 : Nat := 0x19e8cf349dc3f5f2eb633823628d80bce76c959096c937ac9a1bc46aa7a30907d59e686e7c181809ad765d7ab7c7d392976d3ba80c0bd388e203857100712e2e1704cc77eef3cffbad617e81f21474da03e06dfc4a6981769d7662fee2ff6c1bf4b693b09eb0ceadfda59de834a13c12c0e04114b9c0e6dabe80bd7309a470e862518c2175da9a1356fd7b5c8427505698d58cf8f42affa6f6e7e0863c201b54201d433c799b594ecd2e16c3f400200e8e11bc3958b01d570ae42499c3739b2b2e009458075d5a059b5d52f20aa5cc1dccd8da67ae6a364b2c2740623afdffcd70a7f34574e7b2c51e01ceb01296e9e30f038aaa004a94c07283d5ad75b879f9a7e6a70552456bf5b01d260572bb06eac16e3f72f073b0bdb04e244834f34278afd8bf0644ffd258a9834623c8197bb3dfa3030f2b945dd5ab2129c158078fe60925fa2c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T416 : Nat := 5182746699759616
private noncomputable def S416 : Nat := 71991296
private noncomputable def exps416 : List (Nat × Nat) := [(2, 30), (13, 6)]
private noncomputable def certs416 : List (Nat × Gap) := [(1,⟨rootShift (F416*1) 0x324b1db9fc074848d5ee9f823 1487 4, 8185227, 41629481, 13999058, 71198211⟩), (13,⟨rootShift (F416*13) 0x37cba8ac0f5fa72a368dd73a0 1489 4, 34467117, 37701730, 33715921, 36880037⟩), (2,⟨rootShift (F416*2) 0x239014f8795e4d4dc4cdfd1ea 1487 4, 9311689, 36206783, 12505923, 48626972⟩), (26,⟨rootShift (F416*26) 0x27741271eeb25b22578739f18 1489 4, 42953331, 59073370, 12840742, 17659769⟩)]
private theorem check416 : (certs416.all fun (r,w) => w.check (F416*r) S416) = true := by decide +kernel
private theorem sBound416 : T416 < (S416+1)^2 := by decide +kernel
private theorem matches416 : (certs416.map Prod.fst) = cores (exps416.map Prod.fst) := by decide +kernel
private theorem T_eq_416 : divProd 416 = T416 := by decide +kernel
private theorem fact_416_checked : F416*T416 = factorial 416 := by
  change F416*T416 = factFrom 1 0 (400+16)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_416 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 416) : factorial 416/Q+1 ≠ y^2 := by
  rw [T_eq_416] at hd
  exact exclude exps416 certs416 fact_416_checked (by decide +kernel) (by decide +kernel)
    sBound416 matches416 check416 hQ hd
private noncomputable def F417 : Nat := 0x124dfe36480f3c1215cc5e6b4bcc01af37e8c52fb863cd37346d78a6993d6ef690ef0f073cc4e4c166cb24dd5e034721844f4120a355a329bca828ec77ea71e3760c872fe42c8c2e398e1167da7664bedb941a422bb3083d6ece7907cdc6d81541c6295f555a21cc325d2871acfa405f530e4950d6b802d31e10bd80c29c9ca7c0ee0d3b26d92b3a11a80100bf1b0a32d3e668a8c4486f12ee00f02fb9df36ca5fa9f5d28bec0032b263c91f2d0b5300aea28f43753fa6c10d8195c7650650ece7720fc45bcc74b45379f11fe9b7cafae3be322ab8e797615ba580d8673fa5d297814d32c3a7c454e34dc5ca12047d3419de6ef6abf47ac155304f0154032b86af5b9f1094d59d2c28a4abed06140caadf2b9eac1d57b6c66ad12f15b2fddebf12e0ce81a0eebda543bebd62f6aa5d12d6623058ad0f6b54167e0db3136531dad8bd1471d5620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T417 : Nat := 173889
private noncomputable def S417 : Nat := 417
private noncomputable def exps417 : List (Nat × Nat) := [(3, 2), (139, 2)]
private noncomputable def certs417 : List (Nat × Gap) := [(1,⟨rootShift (F417*1) 0xef5794b79b9430fcd447ce3a0 1509 4, 131, 283, 156, 337⟩), (139,⟨rootShift (F417*139) 0xa267e6bcb217d30f00efa6328 1512 4, 95, 326, 51, 175⟩), (3,⟨rootShift (F417*3) 0x8a2f29eaf946e8391339275a2 1509 4, 51, 226, 58, 257⟩), (417,⟨rootShift (F417*417) 0xbb87b733cb70194c2cf527fff 1513 4, 41, 390, 43, 409⟩)]
private theorem check417 : (certs417.all fun (r,w) => w.check (F417*r) S417) = true := by decide +kernel
private theorem sBound417 : T417 < (S417+1)^2 := by decide +kernel
private theorem matches417 : (certs417.map Prod.fst) = cores (exps417.map Prod.fst) := by decide +kernel
private theorem T_eq_417 : divProd 417 = T417 := by decide +kernel
private theorem fact_417_checked : F417*T417 = factorial 417 := by
  change F417*T417 = factFrom 1 0 (400+17)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_417 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 417) : factorial 417/Q+1 ≠ y^2 := by
  rw [T_eq_417] at hd
  exact exclude exps417 certs417 fact_417_checked (by decide +kernel) (by decide +kernel)
    sBound417 matches417 check417 hQ hd
private noncomputable def F418 : Nat := 0xb282ce3d44cbd347aef4cc0a7c08bdfb166dbe436b020a03f241cc366e76b34f26d4023a8398b1a0bb646141470399e649160e6ce7da163f2c75191d5716d91bbb055cadf5d4a1a59a02a35ce915d7a5eeb859a79d53f87db73ca8faf224489f8d2f5209811e44118cf43969dd40960a878b220f7692b9eeca38cd2eebd93cf1a7a8d27ca18e0fbcddbc10ee4075bda1b1ca98726961169cd94dccede119586db4dda1be2236c9536afc2b42a6ec5369a600d1f34301372d5d56dedbeb144e7da6e09225d53f43ae2514afbf10818f541b86c5188e20d5ac51dca221915ee2fe795a44fc200465b1ae23534578b479563217df61ddba997869313ba6a93571b412e608cf47494cd30fe4ca3a9ddb54388e9c497c5173b34c2afb1e5fd6284b44a64ecf309f351444fb91ae4a6f455c91009bb30f67da8034964cc1d8caaef65a10a2a62204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T418 : Nat := 30528476176
private noncomputable def S418 : Nat := 174724
private noncomputable def exps418 : List (Nat × Nat) := [(2, 4), (11, 4), (19, 4)]
private noncomputable def certs418 : List (Nat × Gap) := [(1,⟨rootShift (F418*1) 0x4ca4620979441a1cce9f94aac 1504 4, 49359, 111578, 54506, 123213⟩), (19,⟨rootShift (F418*19) 0x4654e5f1b93b8be841e390db1 1506 4, 36165, 113906, 22751, 71657⟩), (11,⟨rootShift (F418*11) 0x5c6f127ac8fb5d71b7fd2aa75 1506 4, 7825, 21192, 61678, 167039⟩), (209,⟨rootShift (F418*209) 0xa9a572d5746ac5e4caf5f07a4 1508 4, 11829, 98093, 9563, 79302⟩), (2,⟨rootShift (F418*2) 0x6c636963a700130b49cff984b 1505 4, 76673, 167480, 8251, 18023⟩), (38,⟨rootShift (F418*38) 0xc6ed8ae17647b6e7776736e97 1507 4, 162, 50701, 421, 131760⟩), (22,⟨rootShift (F418*22) 0x415c519d4ce86dd22167a57b5 1506 4, 52211, 100208, 48779, 93621⟩), (418,⟨rootShift (F418*418) 0xefea83e2686234c9ddff89597 1509 4, 4225, 10266, 71711, 174245⟩)]
private theorem check418 : (certs418.all fun (r,w) => w.check (F418*r) S418) = true := by decide +kernel
private theorem sBound418 : T418 < (S418+1)^2 := by decide +kernel
private theorem matches418 : (certs418.map Prod.fst) = cores (exps418.map Prod.fst) := by decide +kernel
private theorem T_eq_418 : divProd 418 = T418 := by decide +kernel
private theorem fact_418_checked : F418*T418 = factorial 418 := by
  change F418*T418 = factFrom 1 0 (400+18)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_418 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 418) : factorial 418/Q+1 ≠ y^2 := by
  rw [T_eq_418] at hd
  exact exclude exps418 certs418 fact_418_checked (by decide +kernel) (by decide +kernel)
    sBound418 matches418 check418 hQ hd
theorem band_409_419 {n Q y : Nat} (lo : 409 ≤ n) (hi : n < 419) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn409 : n=409
  · subst n; exact exclude_409 hQ hd
  by_cases hn410 : n=410
  · subst n; exact exclude_410 hQ hd
  by_cases hn411 : n=411
  · subst n; exact exclude_411 hQ hd
  by_cases hn412 : n=412
  · subst n; exact exclude_412 hQ hd
  by_cases hn413 : n=413
  · subst n; exact exclude_413 hQ hd
  by_cases hn414 : n=414
  · subst n; exact exclude_414 hQ hd
  by_cases hn415 : n=415
  · subst n; exact exclude_415 hQ hd
  by_cases hn416 : n=416
  · subst n; exact exclude_416 hQ hd
  by_cases hn417 : n=417
  · subst n; exact exclude_417 hQ hd
  by_cases hn418 : n=418
  · subst n; exact exclude_418 hQ hd
  omega

private noncomputable def F419 : Nat := 0x4f4d97ff5703f63a001ac714cdf41e7d4dd9e1772071f7d8a48c7ae38f7b9fceb1b5f1c382ed9b816ad1596567ea69ef4cc230230547a18c79d9b41a8f1545462ed78c7ccde6bbbf4e47fa5d656f288bf87e84ccc8ff7548addefe61933cba0cc0a06e8a2f2e1e32b9cf67a09c5f694c384955f9f77c02014569607ec84dcb2a334f9d421a9847c773ac2a70a4142718bc13c12184069a090990e4316493bbf778ab1e8cb6887190fb91bb5029c46b9d3d9cad0e4046b0ec65c145ca093a5094b39647bc422d64ed460708140c7d58964d119b6709ae450db53f7cd986ad25074a174fab5298db3a6cb87f4f3f43f9330993eefc88c6f9898077f018938fc902f6103bf3e96f89ab6715099fc862e790127b941a465296e8559c8ec532af6f845647042cc5be894e6b27974eccfe49edf4d7f51db86fcc6161935826c9a0fb092a0e7c1428c4a987040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T419 : Nat := 419
private noncomputable def S419 : Nat := 20
private noncomputable def exps419 : List (Nat × Nat) := [(419, 1)]
private noncomputable def certs419 : List (Nat × Gap) := [(1,⟨rootShift (F419*1) 0xe5fa2cc7f51fb0a1ed0aab1b0 1522 4, 0, 1, 1, 20⟩), (419,⟨rootShift (F419*419) 0x167862210ff083568c3d12eed9 1526 4, 1, 9, 2, 17⟩)]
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
private noncomputable def F420 : Nat := 0x8f59ee560f60717711675b64a4b4b18bd91eeb6f72763de7501157e66caf90440c778a13e018b884bd86f5a7c6cb8d6600d4e7d147cedda48f742d4b7e76861e8bf70e6271e881ab3cd1b679141e4d4210f065c41ea50b188f0f79254bbd8c6d429d1b7afa312d744de40b35fa5de13a7bd8b4b52b415c10b80195e80b5b15b96281a9f20a88f9740bbb95fed8cd5e6b3601e5c5013d24aaca7516f50d96fc88b43c7b8d73a0a168e9a60debf78ee7b12647833e29443ab04e3ea0b784bbf2d91923d34b71680efe1bd361bf6779085ab23724092e7c1f4ac7eb5af9b679c5c5bd56bd4e2c96b39adb899971710fd4e012df3534d69508327f4cd5f0faaa268e4332026c99d3756ca335fc0535d3da49fd63a62660970679c9528906d0ed2720e162e2db455540b8b16c325720c2603ae0c7c1ff5cc4a54abcc8bbb0d56bb81fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T420 : Nat := 30129469486639681536000000000000
private noncomputable def S420 : Nat := 5489031744000000
private noncomputable def exps420 : List (Nat × Nat) := [(2, 24), (3, 12), (5, 12), (7, 12)]
private noncomputable def certs420 : List (Nat × Gap) := [(1,⟨rootShift (F420*1) 0x2ac35a58f34888f553c95d59e 1478 4, 1911325390474097, 4412431432212774, 531794196339708, 1227684955734103⟩), (7,⟨rootShift (F420*7) 0x20536bc3a9d688aefa2e34fcb 1479 4, 1517412019032043, 2812096912844696, 2824619570038429, 5234638893879781⟩), (5,⟨rootShift (F420*5) 0x263f9c30e26f3180e77aa6be3 1479 4, 4910830651197109, 4926835760026949, 3027662816912350, 3037530408838561⟩), (35,⟨rootShift (F420*35) 0x39d385e5c1b6e5ef0227f2344 1481 4, 703388925318844, 1157517430840787, 2633072621950211, 4333061478321474⟩), (3,⟨rootShift (F420*3) 0x3160ea103d3e40f288e09d75a 1479 4, 3269648184233537, 5307165025275565, 343597255560985, 557713623834852⟩), (21,⟨rootShift (F420*21) 0x2553a20e56a6c5a06e9aedfec 1480 4, 289155286972037, 2020990918816778, 566356790936715, 3958433350049737⟩), (15,⟨rootShift (F420*15) 0x2c2a60a269b3faf1fce16fbff 1480 4, 4438199783008391, 4586296652282495, 1545279666867575, 1596843609908664⟩), (105,⟨rootShift (F420*105) 0x2162d169212f5613d7fa347fb 1481 4, 3900082003027225, 5175525457961158, 722590445627297, 958899131895373⟩), (2,⟨rootShift (F420*2) 0x3c79e51cd5a15b62648726bb3 1479 4, 1552273669575663, 3087501982697537, 1408409717029013, 2801353832772460⟩), (14,⟨rootShift (F420*14) 0x2db736698b338212c6c366a68 1480 4, 1050647571749713, 2392334447193039, 2199161154642143, 5007510726377552⟩), (10,⟨rootShift (F420*10) 0x36176d864c3f8b065f4524c27 1480 4, 1862545319551287, 4346273115519179, 1173266459766992, 2737832157906441⟩), (70,⟨rootShift (F420*70) 0x28e3abe90f3b1472e43285dc4 1481 4, 1394148908686583, 5069786643466499, 1282853313815008, 4665063075674777⟩), (6,⟨rootShift (F420*6) 0x22ea79ea283c2d5af1eeb4caa 1479 4, 2562535772486687, 4949293968044928, 2483813182055501, 4797248776655521⟩), (42,⟨rootShift (F420*42) 0x34c9b4b144d1de7f0f6da3f67 1481 4, 235418697177171, 1609095912069911, 648326279611256, 4431335228335165⟩), (30,⟨rootShift (F420*30) 0x3e75a1e31119d00624a6d609d 1481 4, 1917524051802799, 2191282403960867, 4554682147025633, 5204938543028190⟩), (210,⟨rootShift (F420*210) 0x2f3706a45c4f3b0f4409b3e49 1482 4, 269077703995332, 504785887286965, 2697336420472381, 5060164176007752⟩)]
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
private noncomputable def F421 : Nat := 0xd4f2afa25a3c577186bfe78cd17900cf20c88bf9ce538832f0fa690c860d4a031a1a3c8daad6e08de840df38d8a5e92ddff1811a49f174c02242a22b412e71e0915034f231350f2d97c82f3e429c18b4bae85bc195ca57838542c6bb2b4a14e6b64fcc5376e8aa7ede09fa97bb6603d3f7348caa149a31b241cf1268f1054507f5804c9abd41e0de878fd2862fd74d6bdf285b9e6b716a273c7bdd80d1bee3c0693a1f2c81352a53fc46372725e7bba85ead72824080d29d08cc97d29fff62d90cac0de87903bcff530669a535f9a59cb83ac3771272c0d4eb2dd6d46c2f776a2ee7d0a25eef0cce4668fb7b60361a6d183c08c08597ab9945c40feb3e5d1d17bf955fbcda58cd810df0f1b3da29f52552616e94fdcd4dd127c3412f6e362e472f5cfa29e98dbedb5ea473c04d5ce3acc472d5e62a7dd4a38def93b9477411977fba9d1671e8f5e8d8b1b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T421 : Nat := 421
private noncomputable def S421 : Nat := 20
private noncomputable def exps421 : List (Nat × Nat) := [(421, 1)]
private noncomputable def certs421 : List (Nat × Gap) := [(1,⟨rootShift (F421*1) 0x118b0044169197d451d818e5f8 1530 4, 4, 11, 7, 19⟩), (421,⟨rootShift (F421*421) 0x1b5c188f267b58417b21e7966c 1535 4, 13, 14, 14, 15⟩)]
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
private noncomputable def F422 : Nat := 0xd471811d1d5bbe5d3d07085dc60e8e2734b98326b62db90380c94941456e51b915cb4fd27cefd8be1a0dc2c9b285f9017b516312571d2b122e4fd250c3741909e4af422aa459f034286877ed6e212fb316ac5b89ec2f2ba0ef1b2fd0907eaeefdf218139c9bc6fdac675efafa34bb01a708d99ad51378dc97e5101fcb6366504e82e19773011cc51434c25226178c38820c0871456901594566d033242152fa5deaa3626f085b8c9793ffb926e0144eb4eae3fe30142a40293b2a12b4d1db8262f3862cdd6264ebfa11590383b4e974462dd33d608177c6e7fda9f1dedbfbbae7b3afb3601497a938c9ce7794378b472e70a25d98b579d3d4eb337eb4af48d40562e7fa99986b253404244d86e45c36d6c454bbde3b8cc6b5a04ea4830ae2a8751d4439494ad8fb1994300375a8686ed4496f62687d008e9895a623c7ad91a0b01da52b4b939174c63b4e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T422 : Nat := 178084
private noncomputable def S422 : Nat := 422
private noncomputable def exps422 : List (Nat × Nat) := [(2, 2), (211, 2)]
private noncomputable def certs422 : List (Nat × Gap) := [(1,⟨rootShift (F422*1) 0x119054e41efb804891604dfc08 1530 4, 74, 81, 349, 382⟩), (211,⟨rootShift (F422*211) 0x1358a4cb91ceedde13a3fe1128 1534 4, 1, 215, 1, 214⟩), (2,⟨rootShift (F422*2) 0x18d6c5ec5de4ca3a58f1ee424b 1531 4, 19, 173, 29, 264⟩), (422,⟨rootShift (F422*422) 0x1b5c188f267b58417b21e7966c 1535 4, 384, 413, 53, 57⟩)]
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
private noncomputable def F423 : Nat := 0xd370aa9b8f5ef51101fafbf19b9f80668e903654b5c82519b687044c5139673e37713ad0082308d60d927025b2c135e5279d376ac2a83fe64068cc15f4e29be19d4335c7b618957cf991712dcbe92524993e6aca49660ee29a5f9963ec7f36665a40872b10edfbb9cf3a666e606ee02a628338fd8d81b32230593e735de0d59daf52d49bc73a275ec98bc5b06baae3832be0f4bbe9acfa83ecbb953e58b8f7db81e044313910489ecd4b3a5e883cc247e9dda2a16a520567c8f523a6f72ab111378bc01bf7e69ffd1823947c10399c86ada241e6c716905d155e5f6d6c6b6030ea18d367fcc5720d78832769c5c9fb9fc8c640c71a1f0108dfefeb01f81162f1551621f054101966d16b1171ca6a89e275aca3643560f276267c40a117bfb15b323e1fe57606b8d5e56833dd5fa8c4ce9991ae25e7afed3d6404d8673537616df8de1dd0e3c045fc1f46a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T423 : Nat := 75686967
private noncomputable def S423 : Nat := 8699
private noncomputable def exps423 : List (Nat × Nat) := [(3, 6), (47, 3)]
private noncomputable def certs423 : List (Nat × Gap) := [(1,⟨rootShift (F423*1) 0x119afc8606ca5a5e9425b071b5 1530 4, 1386, 2075, 5717, 8559⟩), (47,⟨rootShift (F423*47) 0x148b4ad34e4d4d7fb8ab9178e3 1533 4, 609, 3488, 1229, 7039⟩), (3,⟨rootShift (F423*3) 0x1454383ab3fa06b26ad5d9d72d 1531 4, 1525, 7221, 1106, 5237⟩), (141,⟨rootShift (F423*141) 0x17b8e85ac4ee92155a8ba34d25 1534 4, 3779, 4538, 5905, 7091⟩)]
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
private noncomputable def F424 : Nat := 0xd1f2954921407294f43ebc0c9ed3d7027136b81d2c279594169750e34e5a260a8a1d15fe8322ae2c28fe771797e5c4cf066e677c1f01abd05a3ec01de13dbbbac46dbdf2dc41460dcb65b72483fb293ef2209aa7a97af9e5a61925e82b76aca2cef22f03371d63ca05c4293d71f8eb3d1d3a334b3789e932979b406948c8dcfd8ff01af440a5a329e1e0bdc45e360d853b34ad2803cb948d124ccd915d8044b132e4d7034b5dcdb926720f1be640bfa26759a969da3031d3cdcde769c8440aa7613de959b2dc9d440292d20fce75117fb1b4edd7a6e7b60fbefc7d10b0c184b4e2c05bfa104e8d2a20ae5cd0d1914d0545c0c5096b34cf3fbbca05dd3fd6ac21f4664344919157dc0ab8467f858625449f1a4f008212e750fa2f2f35d9777aa5b3d58b2a0a57c12f77dbdc76aab21f061913e120aaa674a944872fe4bd1950de24cbc968e09f81f881b92af000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T424 : Nat := 32319410176
private noncomputable def S424 : Nat := 179776
private noncomputable def exps424 : List (Nat × Nat) := [(2, 12), (53, 4)]
private noncomputable def certs424 : List (Nat × Gap) := [(1,⟨rootShift (F424*1) 0x11aafa63ada0bebd6cf9f6ec92 1530 4, 42305, 120218, 54042, 153571⟩), (53,⟨rootShift (F424*53) 0x136a3b061f8bf1af394ec4ff98 1533 4, 108399, 147589, 65446, 89107⟩), (2,⟨rootShift (F424*2) 0x18fc74fa8a9907942f1a9db1bf 1531 4, 12947, 16584, 137387, 175981⟩), (106,⟨rootShift (F424*106) 0x1b74f7ac0f1466c4ec51a122ad 1534 4, 3850, 132901, 2001, 69074⟩)]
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
private noncomputable def F425 : Nat := 0x23d36b2538b9ac550b1caa2deb786b9f8e47673f314ce967a16ab3c75262859ba93bda07ad1d1c5992d9d508ea56ca27eb81785633309f43a019a011c19ddc855bd4391124300e72452ee7f073ef877166d9b562aa4a5ef060f7a60f236d0d590eb296b0ed71f82fc0e8455e39e46ce486f2fefb10ed5469befcfb33002f4773cb0fc40e939e2751010f2a2c9623bd106047fcfda71b373732752f3d003281d9aac858526c9ce887154cad02e19c03637a8c7bf3515c7ce3e70ef489dfc36deebcdae6d3bf1d445e1062fb0f40de61d3a2ea7f026059a0148d9e695345d1ce5d41b41464a1e8eecee4be5e326e9ea7d9d5ef4acbe02240058df59546247bbb7ff5ac5c06adce8bca2ed76a9411cd4f9747ab2055211289c0b6e3924edff4c87824952695ab32987414171100557197ba6a96bbafef75854dc634f1ffad414f98304eec027278bd376c525160f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T425 : Nat := 76765625
private noncomputable def S425 : Nat := 8761
private noncomputable def exps425 : List (Nat × Nat) := [(5, 6), (17, 3)]
private noncomputable def certs425 : List (Nat × Gap) := [(1,⟨rootShift (F425*1) 0x2ac52e79e99470dfcb62da71ea 1539 4, 7006, 8691, 79, 98⟩), (17,⟨rootShift (F425*17) 0x297e4430407ceec8dea2bb3a1c 1541 4, 5287, 8680, 522, 857⟩), (5,⟨rootShift (F425*5) 0x26413ee5e64c6506a857e3ae1c 1540 4, 4408, 7241, 1321, 2170⟩), (85,⟨rootShift (F425*85) 0x251cd8077137611e2f1262827a 1542 4, 539, 1114, 3788, 7829⟩)]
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
private noncomputable def F426 : Nat := 0x2392fb8a3021afd70f525caa5551ef9ab172551f76a88e8b4b71a92992f85f8edbbd27e3f8fe34bd4a590400fce5d4d28f3ded54fdbb423f1880def334c712f58962f98fa26452f6d9f2598b6350be9bd880d8340c04f8a5e167a3faaa40ac3c56151296fc0ef5e9f1c6e797b6d45d8da9a11e259216b85b66c499f6ff31ccfac5c38c8641aa00206d9769508e95e78b6dd87c109123fd2880d1187eef622fbf4be3c91c35fcca89c3f28b0d9b6ff7636ffe593a13214f4e89b31a391ceaaabd6f75cebde30ffc3842650853dd67bc9e3119fce6ca822abfcd3842e0a355be835287498b20f9ea772feb21b20e3b53e2740667ba44b4fb21defcbcf6b63cd1297ac264ea4260c18601a81e14c0b44394e6f575ead4c02703ab8557ed5127671c8ce643bafbc0c855e90e911f00fc986fcba6941e6403acfd0b6cd4ef172210b2d17b474990e03cec9a2f5375a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T426 : Nat := 32933538576
private noncomputable def S426 : Nat := 181476
private noncomputable def exps426 : List (Nat × Nat) := [(2, 4), (3, 4), (71, 4)]
private noncomputable def certs426 : List (Nat × Gap) := [(1,⟨rootShift (F426*1) 0x2aebd9336b9d7a3d585efbc198 1539 4, 55957, 152696, 17213, 46971⟩), (71,⟨rootShift (F426*71) 0x28c0243f82dcd8840aab99a783 1542 4, 13457, 43415, 50729, 163662⟩), (3,⟨rootShift (F426*3) 0x318facacb4e41febf7ed9aafb4 1540 4, 20257, 88843, 25550, 112057⟩), (213,⟨rootShift (F426*213) 0x2f0dffe039bcc44334a5c57ce0 1543 4, 60768, 149899, 44035, 108623⟩), (2,⟨rootShift (F426*2) 0x3cb32a0eabe193d7c72178b6f9 1540 4, 115325, 163524, 14849, 21055⟩), (142,⟨rootShift (F426*142) 0x39a146b041f3f8918bed1223ea 1543 4, 60055, 167681, 9751, 27226⟩), (6,⟨rootShift (F426*6) 0x230b8a6a3f7f4140624cb7dc24 1540 4, 136244, 176487, 8799, 11398⟩), (426,⟨rootShift (F426*426) 0x2145ced55fecacaf0c660f72a9 1543 4, 9952, 61141, 19709, 121084⟩)]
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
private noncomputable def F427 : Nat := 0xa38a5a5fd190143db7bfb783a65697da2eb60428f3e19aa49f07755d713b12c9bdc36f189382271d3d4266f6573214a5621ad68022fa77e9b1dc992e3bb0e6a2d34d48803da2f83ad37b3deb88d959a3bda6eae7a3b79e302ec5c6b7b1cbffef99ca7a5be10eb40a7b6d67c43ddc091b4d7650d7f9b595c80ec04d8bb996068799f3812cc85638be8a50a4837c6cb571e09263b95bd291b87ca8f7b47be51ac57ab1129ec28b3a6761801585753ab3f9741fa29c546bf6f5d9889142f0027c7564a23c9785b658358a7b1c42785426b8930e35e56aa8b69d4d3068a298b6d55321e457b7a630205286d48654651f5cc2bae4f230b10772ab9743d852709161a12c255cd15ff0b5481913e8f854d996a8c59284dfa89666735521bc74cf2b7c6ab0fa66fd1add558cf537f78f45be4c991df974c23683ff7b771bde4e371138d9724e8f154c4097c1ea16d5dfc2e4952000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T427 : Nat := 182329
private noncomputable def S427 : Nat := 427
private noncomputable def exps427 : List (Nat × Nat) := [(7, 2), (61, 2)]
private noncomputable def certs427 : List (Nat × Gap) := [(1,⟨rootShift (F427*1) 0x28095fc25b092cf81a98b23d35 1552 4, 199, 389, 22, 43⟩), (61,⟨rootShift (F427*61) 0x5204c41971cf6b82ff6ea4bf61 1555 4, 70, 201, 101, 290⟩), (7,⟨rootShift (F427*7) 0x3c8798d8ee7eeaea61cde4b00c 1554 4, 242, 419, 67, 116⟩), (427,⟨rootShift (F427*427) 0x7c00205c09be9ad096d97f666e 1557 4, 264, 365, 149, 206⟩)]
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
private noncomputable def F428 : Nat := 0xa2c6f1c4c9c096c065e34a32f0b4fb47b5f111018676ea51729f923267f76ac7dd02ae0181ed4a938ae1feef687068abbfef5bfc8fd7b7a6f9d653a2c8697769feae45659a9cd3c47ab90b4d84fea092cfc9c992db3b5f0aa892aca737428d5b9bf1eaa1680cb3b092e6fc12a85e2df3de1c0fe620a24abb2834d0a92d27177a96e2288e5262d80c8c5f48a6a76aa7276b54c67353b41903c082d5051ec07138657fb773787894ce2bc288c1006d9b6132116dbd802ee49df426a495a35c2ed9a37bc38028a68210f798831f4b7f3cd102b1db7c74fab1bf9d272dbe0b78ae0e9bf25c30237454eb37e06035e3f960ebda3926760d2d03513da8e28d6e9785ca338853b46b668cbf17bdfa74f56f5a2aafd2626737b835ff00015a8bf5c927967031ab979484d7b7f14bbc77cb8b0797ae6a7815574fe52671e7feec8950e3844794d4940e83912b20ee7ea9f724905200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T428 : Nat := 78402752
private noncomputable def S428 : Nat := 8854
private noncomputable def exps428 : List (Nat × Nat) := [(2, 6), (107, 3)]
private noncomputable def certs428 : List (Nat × Gap) := [(1,⟨rootShift (F428*1) 0x282160953f1230abf1e3fecc0a 1552 4, 3669, 4978, 5020, 6811⟩), (107,⟨rootShift (F428*107) 0x7c2546993250578cdc962a2032 1556 4, 6077, 7795, 902, 1157⟩), (2,⟨rootShift (F428*2) 0x38c0bfddb8d829e1bc8b517bef 1553 4, 4806, 6871, 1429, 2043⟩), (214,⟨rootShift (F428*214) 0x57c8c17001942d2c3841a092df 1556 4, 1073, 1883, 4190, 7353⟩)]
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

private noncomputable def F429 : Nat := 0xa1a437cb080cb9260e6184fcb8095e2a7a35b2f83f033575206e1b5b287f06a4050ab05abcf9383400110f79b89af52afd02773d397f6892bc364502ced9625d87fb07d904a05354be9481930e772ed971cf8894b70f88430cb7d4102f5b10d5539ede1c71ad83780a954a3ce388fefe553a45626751938147014ad3c11db5dbc593e12860a0fcd9cf30acc323f218b8634d51ebcc925c70b2aee178dcfb6c566e0f4c734f0762c7c57e9d9e952270000f8b5596b918f8e93b4cc043c9293466b1520ebac49d42a49309a12e51c8d04c248034827d0d7e95fce45e6f1aaf91b32a419789482fba5addc5721b571b9a7a65a82a21a38bd6b070cd1e2bc4e742f3f3d091306826b518e9e9916553fc7d3f650cd874314588463d84bda260262e349526b9b9f7ac792e8e01c92a798162e9985bcd1f1ee908ee1129d05de42d79ffc6236ce20114eb3fe39a5ee6531bdf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T429 : Nat := 33871089681
private noncomputable def S429 : Nat := 184041
private noncomputable def exps429 : List (Nat × Nat) := [(3, 4), (11, 4), (13, 4)]
private noncomputable def certs429 : List (Nat × Gap) := [(1,⟨rootShift (F429*1) 0x284567335312d0db1a1fae4f40 1552 4, 10988, 15885, 125681, 181693⟩), (13,⟨rootShift (F429*13) 0x2cad418104ad9bcd8bd9d872ed 1554 4, 57195, 67276, 102016, 119997⟩), (11,⟨rootShift (F429*11) 0x30919ba5846b8b1058c730032c 1554 4, 44444, 149385, 25817, 86776⟩), (143,⟨rootShift (F429*143) 0x6bc3b2fd4387610fd591626e5a 1556 4, 86734, 168225, 37089, 71936⟩), (3,⟨rootShift (F429*3) 0x2e8045f9acff6eef11c1b95c6f 1553 4, 12029, 117812, 7364, 72123⟩), (39,⟨rootShift (F429*39) 0x672d36063cf3a4747c48e815cf 1555 4, 84273, 151972, 74302, 133991⟩), (33,⟨rootShift (F429*33) 0x702a300c75d5b10caa3cd9aa0c 1555 4, 40901, 143875, 28968, 101899⟩), (429,⟨rootShift (F429*429) 0x7c6f87f5aaa7db57f506f6c8f2 1557 4, 78487, 108497, 69770, 96447⟩)]
private theorem check429 : (certs429.all fun (r,w) => w.check (F429*r) S429) = true := by decide +kernel
private theorem sBound429 : T429 < (S429+1)^2 := by decide +kernel
private theorem matches429 : (certs429.map Prod.fst) = cores (exps429.map Prod.fst) := by decide +kernel
private theorem T_eq_429 : divProd 429 = T429 := by decide +kernel
private theorem fact_429_checked : F429*T429 = factorial 429 := by
  change F429*T429 = factFrom 1 0 (400+29)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_429 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 429) : factorial 429/Q+1 ≠ y^2 := by
  rw [T_eq_429] at hd
  exact exclude exps429 certs429 fact_429_checked (by decide +kernel) (by decide +kernel)
    sBound429 matches429 check429 hQ hd
private noncomputable def F430 : Nat := 0x10cfd8558cf205c1ddda83a32a1fe21464e6ba513b18d4edb2fa11d9ce7d5af58eda9b94ba88849844d481d3aa24c738892292238978653bf2458c2980d0a23bcd29fb0885014c9037c7e3030c84699e25dbf86f22276f477ad5be1a388cad022bf9e684091b99587e1dd2d4e1ce6b99fac4a8e9db218b760bb6e626f80c0e1195bfbdc0111cbc5fb6a499f4070994e7463b76aa331652c8bc50c039b81708e0bb63878f4db81f7af31ca56297f3dfea66edadd9f62fe392e3a658891475a99395426bd8b4a9a705cb214050573fbada7c82d77bd335fa5587a293fa8d40ddf6c5e850c18b0dc3c2a766c87c3d64c61a9c19f8a16b2413259b3b392bdb0b1e0a90f21040f5ad271a24e918889e2bb1b6f5e66bbf87b290300fb7d81119cfd81b018d1c7ee8b21415ac5cf171132b3574c5cc8c809769f6dbd24cf29aa179bf270e47630bc322ca3e2f6049ab68e8eab2d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T430 : Nat := 34188010000
private noncomputable def S430 : Nat := 184900
private noncomputable def exps430 : List (Nat × Nat) := [(2, 4), (5, 4), (43, 4)]
private noncomputable def certs430 : List (Nat × Gap) := [(1,⟨rootShift (F430*1) 0x7cdefa9c904aedfa19ef326cc9 1557 4, 3461, 67542, 8669, 169177⟩), (43,⟨rootShift (F430*43) 0x4c2baca251ef66a8169e448d97 1559 4, 723, 179807, 23, 5720⟩), (5,⟨rootShift (F430*5) 0x6fb0229bb39d6a173e25e70495 1558 4, 136601, 170982, 45731, 57241⟩), (215,⟨rootShift (F430*215) 0x442109f9038de4450e87b61535 1560 4, 18255, 168893, 2132, 19725⟩), (2,⟨rootShift (F430*2) 0x584c114d9ea721bcafb37a8ae3 1557 4, 29266, 94963, 28445, 92299⟩), (86,⟨rootShift (F430*86) 0x6bb8b434c4c3544215963ebd61 1560 4, 14155, 71023, 29052, 145769⟩), (10,⟨rootShift (F430*10) 0x4ef9b1537e61233d4b7981ce81 1558 4, 28249, 72776, 50759, 130767⟩), (430,⟨rootShift (F430*430) 0x60595a94d1e61b6388e33707a1 1561 4, 37375, 41297, 152883, 168926⟩)]
private theorem check430 : (certs430.all fun (r,w) => w.check (F430*r) S430) = true := by decide +kernel
private theorem sBound430 : T430 < (S430+1)^2 := by decide +kernel
private theorem matches430 : (certs430.map Prod.fst) = cores (exps430.map Prod.fst) := by decide +kernel
private theorem T_eq_430 : divProd 430 = T430 := by decide +kernel
private theorem fact_430_checked : F430*T430 = factorial 430 := by
  change F430*T430 = factFrom 1 0 (400+30)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_430 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 430) : factorial 430/Q+1 ≠ y^2 := by
  rw [T_eq_430] at hd
  exact exclude exps430 certs430 fact_430_checked (by decide +kernel) (by decide +kernel)
    sBound430 matches430 check430 hQ hd
private noncomputable def F431 : Nat := 0x85d2ad57178fccb3f3bcc165b86e43104b77cd68976fa6aafa7adea31fe0b0886e225c3a36a83462a81bfffae4814e1e839ec47a88905371e303324f28a43fed7ec04d06654bbae8003c0ae92812436069d2d4321860a70c9ebb82a96198e9369ed9268a16898136faaef4a6422f629eeba7022995f26088727aac6fdc79e887c59bc3c38386169e563433f39496a5d52ed54f69b0f4a9afa31e2ec490770d4a0b4c771839936de0aa87e452cfa3fdc9877df32b97d05fb3d74f336daea31b773abe3368d8016b19f90569fb00376b939d63e4b8ff78366d9b30b97cb99c8ba1883e5332ec80f83f6207c6a8cc70c6b23e08c796fd7058b858327a9bb038a2dcaf17141981c00a8ebe2ddac292ba24feba30a8ea443a2229bc15403cf9a1cf47a3a89ae5eb1650a4fcd8d0623d410f766c5e81420873a6d4aea5ffd708fbc19781f090f71acd18f9127f3e66ebf95005d1fc237f90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T431 : Nat := 431
private noncomputable def S431 : Nat := 20
private noncomputable def exps431 : List (Nat × Nat) := [(431, 1)]
private noncomputable def certs431 : List (Nat × Gap) := [(1,⟨rootShift (F431*1) 0xb10988d56b40423f666f2f9243 1574 4, 2, 3, 13, 19⟩), (431,⟨rootShift (F431*431) 0x8870fbe88c2183d8ae5f790b39 1578 4, 5, 14, 4, 11⟩)]
private theorem check431 : (certs431.all fun (r,w) => w.check (F431*r) S431) = true := by decide +kernel
private theorem sBound431 : T431 < (S431+1)^2 := by decide +kernel
private theorem matches431 : (certs431.map Prod.fst) = cores (exps431.map Prod.fst) := by decide +kernel
private theorem T_eq_431 : divProd 431 = T431 := by decide +kernel
private theorem fact_431_checked : F431*T431 = factorial 431 := by
  change F431*T431 = factFrom 1 0 (400+31)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_431 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 431) : factorial 431/Q+1 ≠ y^2 := by
  rw [T_eq_431] at hd
  exact exclude exps431 certs431 fact_431_checked (by decide +kernel) (by decide +kernel)
    sBound431 matches431 check431 hQ hd
private noncomputable def F432 : Nat := 0x207c5eea19abdcfcb1aa6f8b57df09e04fe404864e95c1ccf44b528a8d116e0e6c717c7bd9dc8bb332c2d35e7af54d4c061020b6b655a40dd61a15c063e276ead9c18c99cece970e825bc2b059b6dd5d38f094d87ddda2d182377d60e235abfab1bd65c0ac1ab0b8a28a62d852f182aea8eb46c5d72b43d5ead17a7a272e18748c6560135ad5ae32a6bc18e5ac7793160963ea57eec4c860c3c481639a31a0c753f647071966f58106503a8d13be202db999c6f3b1b36f84f99efbb32e9e4ff4fb24d9d3de3a34b70d6cc276e350004bf25920833cffd14ca747d952f9deab10815b8ea7d1220b3416470fc15cdbcb740b45c688bd7aef97212ff4baf48c37c63b792eb52eb98f0a8b562e724a731a91a10443f9a4064cced3fd9460894b4ae78e8d5709fbbcc6542edd6d810f01b54333304d40e1702cb86954e138258d9b210fe558ea77330adf9b4bddf97f17d77b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T432 : Nat := 226379693794030958489370624
private noncomputable def S432 : Nat := 15045919506432
private noncomputable def exps432 : List (Nat × Nat) := [(2, 40), (3, 30)]
private noncomputable def certs432 : List (Nat × Gap) := [(1,⟨rootShift (F432*1) 0x2cea486ffb2e682598807b7a88 1539 4, 446368445063, 2189087341381, 2767741972826, 13573604908535⟩), (3,⟨rootShift (F432*3) 0x33dd12d264a4fae6bd145017f3 1540 4, 6435221996511, 13869927634033, 1873652605885, 4038310732564⟩), (2,⟨rootShift (F432*2) 0x3f8507179f3ab6b58b785f652f 1540 4, 11093907806883, 14458855078637, 1209660320897, 1576568291236⟩), (6,⟨rootShift (F432*6) 0x24ac4f086cf9c2cdd8223faf7b 1540 4, 3334543453893, 8099724439741, 3361108508992, 8164251901747⟩)]
private theorem check432 : (certs432.all fun (r,w) => w.check (F432*r) S432) = true := by decide +kernel
private theorem sBound432 : T432 < (S432+1)^2 := by decide +kernel
private theorem matches432 : (certs432.map Prod.fst) = cores (exps432.map Prod.fst) := by decide +kernel
private theorem T_eq_432 : divProd 432 = T432 := by decide +kernel
private theorem fact_432_checked : F432*T432 = factorial 432 := by
  change F432*T432 = factFrom 1 0 (400+32)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_432 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 432) : factorial 432/Q+1 ≠ y^2 := by
  rw [T_eq_432] at hd
  exact exclude exps432 certs432 fact_432_checked (by decide +kernel) (by decide +kernel)
    sBound432 matches432 check432 hQ hd
private noncomputable def F433 : Nat := 0x17c331c187f20bb43016934344e8ac2e83b68cdc436bd6533a2c134a6d2810b8a9b65fea62368c1548a3c0cb17d529d4111510195601c8a127f4504de852724df6d2bb6d53ba9b773412a95bf89a8630bdaa6ca7c92e218990ab81aa7d917be12fe2c504e312788eb83152f7099e93fe020e0eb54c5d22be1a7be26078e1319723c9b199d679ae422b8492fd8f71640043a9e672df68e1a56cf1db03ed3af3bf16d39ae1b0313ab1b5a7d33de858b98f69ec104ecc9c030e5a0a533cc8d37c5f82d147f6ece2f87983a4c31a8ec0d73d1d217ddc0d74e382245f7ddfb2a1591735c6391bf9d8c29499332b7977154278245de518c28e93f0f3c12e9f67217e8339a31414ab770e9feaaafa692eb7c793af25a5ee610f6692f322b20113bf886353826f4935675d5fdbd9abb881aa6e73e22c23e9aeaa312ea1e6ffd6b9db5c171c15ac6db0a54d203215d21f9c84ac0298924a79a59cd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T433 : Nat := 433
private noncomputable def S433 : Nat := 20
private noncomputable def exps433 : List (Nat × Nat) := [(433, 1)]
private noncomputable def certs433 : List (Nat × Gap) := [(1,⟨rootShift (F433*1) 0xd210b05988aa4a8dc640e4a56a 1583 4, 0, 1, 1, 20⟩), (433,⟨rootShift (F433*433) 0x1430af7bbe80d439e5606569ed7 1587 4, 12, 13, 13, 14⟩)]
private theorem check433 : (certs433.all fun (r,w) => w.check (F433*r) S433) = true := by decide +kernel
private theorem sBound433 : T433 < (S433+1)^2 := by decide +kernel
private theorem matches433 : (certs433.map Prod.fst) = cores (exps433.map Prod.fst) := by decide +kernel
private theorem T_eq_433 : divProd 433 = T433 := by decide +kernel
private theorem fact_433_checked : F433*T433 = factorial 433 := by
  change F433*T433 = factFrom 1 0 (400+33)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_433 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 433) : factorial 433/Q+1 ≠ y^2 := by
  rw [T_eq_433] at hd
  exact exclude exps433 certs433 fact_433_checked (by decide +kernel) (by decide +kernel)
    sBound433 matches433 check433 hQ hd
private noncomputable def F434 : Nat := 0x83fb0d9406cf01092fce3a2b86b5b46e80491a1fd900d751fe8ad3cac273f72f6837bee1de15e1613a25ba94a1d205e0c77700901ce49c3c5e7483bcedad2ad51f8c9b305bd20d0f7403ac854b065a5e54a1bc37a4d67e6d3b91e86610351ed8dbde0ec3f972f9a342205e4882a19b4cfe547321e7d60198ed6c37bcd13e8a342745f9fb015f711a18c84fc38fa6b96edf5ca197afc82376e11d13d310aef176b651ed66af2ef888743ba4a8e58e746ac800d8f310c98ee8b11c1106970b5e82a2f2fe35ee6758adb9e92448c0de3a00348c62f060dd3b5074116940a6aabe1fdfaf47d9842ac9ee053c269389be98f585d16279a5d26d04fae8782f426cc332b8929c6ddc9e635f1ac0c2183c30c4dee6c965c8b76dcc9e7cf04898bf65d8dd207c76d1e5ba82b920332f739b384b7b532f8c94795ad2693507d6ef37e1836d60000181f0e247d5caa33d667030e59326efc41aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T434 : Nat := 35477982736
private noncomputable def S434 : Nat := 188356
private noncomputable def exps434 : List (Nat × Nat) := [(2, 4), (7, 4), (31, 4)]
private noncomputable def certs434 : List (Nat × Gap) := [(1,⟨rootShift (F434*1) 0xb244c0ef13ae8ba1cd8454d322 1574 4, 60907, 87415, 129849, 186362⟩), (31,⟨rootShift (F434*31) 0x80126964825d81d7733c63ccd7 1576 4, 54689, 93819, 96088, 164839⟩), (7,⟨rootShift (F434*7) 0x86c224a135824bef6a1779e772 1575 4, 95549, 102242, 105585, 112981⟩), (217,⟨rootShift (F434*217) 0xc1a06530155dbb1c8b14e5ffc3 1578 4, 161733, 176161, 11602, 12637⟩), (2,⟨rootShift (F434*2) 0xfc1c1daf02f7a8141b806c1013 1575 4, 71305, 183929, 1919, 4950⟩), (62,⟨rootShift (F434*62) 0xb51efcf260e96f974c395eeb37 1577 4, 16430, 20253, 140117, 172720⟩), (14,⟨rootShift (F434*14) 0xbe93bde864a85d0fbe4e6db2ee 1576 4, 84722, 159185, 46709, 87762⟩), (434,⟨rootShift (F434*434) 0x88ea25ff23d99f289b75afb652 1578 4, 62027, 137397, 41294, 91471⟩)]
private theorem check434 : (certs434.all fun (r,w) => w.check (F434*r) S434) = true := by decide +kernel
private theorem sBound434 : T434 < (S434+1)^2 := by decide +kernel
private theorem matches434 : (certs434.map Prod.fst) = cores (exps434.map Prod.fst) := by decide +kernel
private theorem T_eq_434 : divProd 434 = T434 := by decide +kernel
private theorem fact_434_checked : F434*T434 = factorial 434 := by
  change F434*T434 = factFrom 1 0 (400+34)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_434 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 434) : factorial 434/Q+1 ≠ y^2 := by
  rw [T_eq_434] at hd
  exact exclude exps434 certs434 fact_434_checked (by decide +kernel) (by decide +kernel)
    sBound434 matches434 check434 hQ hd
private noncomputable def F435 : Nat := 0xde357d2cbb198d8aaa0c1dac638bd2962d48b48442485e1e7bda17235dc785b945cb3dcfe4cc62896c570548e8531e323549db27169f51542b861b10b5b3897a914b443eac6ce63c6a51c3a9b48ae908265991cf3aedfcb8f9b532f412facafdf0339a9003efd34804a750a75933774f37d65cedaf7a1cce9f391d0b4b53baa09512ed6f8e59110aa533c427d39059aa602a092f7f4379137d9967e440f783006ece65acf778a9e8cd63f671495687f70e996933489bd4ac4f4b1adabc577b3153ef02c68744bb93ae014771a2d2a8224fb666a873b1b09f5e6da1f89dfa14fd5f2d8cc5f9d34b0219b54ff06f80ebf80e3a3e7332359f33ad5337d9ddba3f248f0c96aaec01b1fae1b4c01f20e6e968fdf258322a7448dba3ea57b5292b6ee6e7d7135292f45e14ce0570b65a5163ae3b79fac75969e7e87de372fd376c553f66b67c675b0dc702ab3429fd5c149047be6f593b3e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T435 : Nat := 35806100625
private noncomputable def S435 : Nat := 189225
private noncomputable def exps435 : List (Nat × Nat) := [(3, 4), (5, 4), (29, 4)]
private noncomputable def certs435 : List (Nat × Gap) := [(1,⟨rootShift (F435*1) 0x89635bf780194e257b80dff259 1578 4, 107787, 176459, 22949, 37570⟩), (29,⟨rootShift (F435*29) 0xcc194274ba65c7ae7055546c09 1581 4, 14169, 77651, 25667, 140664⟩), (5,⟨rootShift (F435*5) 0xf5c470aad7ca6688c1403c937f 1580 4, 26832, 158905, 22345, 132332⟩), (145,⟨rootShift (F435*145) 0xb68d2892cf9317aec1486bfe9b 1582 4, 48007, 181855, 14261, 54022⟩), (3,⟨rootShift (F435*3) 0x9ea46330526e371688442d945a 1579 4, 100064, 153309, 42869, 65680⟩), (87,⟨rootShift (F435*87) 0xebac3f88e67462e6fc484e4c27 1582 4, 14899, 76249, 27564, 141065⟩), (15,⟨rootShift (F435*15) 0x8de4d2d98e6cdafad5b1b3e709 1580 4, 76082, 183655, 2387, 5762⟩), (435,⟨rootShift (F435*435) 0xd2cacda3054024b7d1eb7349ed 1583 4, 14956, 115489, 22069, 170415⟩)]
private theorem check435 : (certs435.all fun (r,w) => w.check (F435*r) S435) = true := by decide +kernel
private theorem sBound435 : T435 < (S435+1)^2 := by decide +kernel
private theorem matches435 : (certs435.map Prod.fst) = cores (exps435.map Prod.fst) := by decide +kernel
private theorem T_eq_435 : divProd 435 = T435 := by decide +kernel
private theorem fact_435_checked : F435*T435 = factorial 435 := by
  change F435*T435 = factFrom 1 0 (400+35)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_435 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 435) : factorial 435/Q+1 ≠ y^2 := by
  rw [T_eq_435] at hd
  exact exclude exps435 certs435 fact_435_checked (by decide +kernel) (by decide +kernel)
    sBound435 matches435 check435 hQ hd
private noncomputable def F436 : Nat := 0x27ea76db8a7c4b3276386f9e9d9ea42b62b1c34e20adef58e335b3c021fdfd59176872bfd2e5d661b539abff9252e16bceffc17c5c82c803a0456071dae51586fda2475554457e11c64986bd31214387482a337e1e24a5c62d40f7a6089240c67c699688e055763154964bb84bce9d9b0f7672e8766497420cf52f92d3d94edb60ed4d9a8b4bfb5f440d30df82dbfba72cefb199550d29a45d42400486740e3f86e34175387598cff0f2ba28fc214bd4c51b11bdaeca397f52029899d87399efe56e2a2673b02cdff001bb66512ae47c99da89e94d2e69a23aa3dac7020334330398b624c6df511db501703ce1a79598a09dfd201587dc8a5d828c0aaa4149fedcae8e4da932a761285bf3b12d77d4a1d581641246f60b2eda412dd16baab92e7f8be8efdfc49e098ee7625064e4c8c310669e545579699dcc7fb663ef093c454c274ee880d51f70fed9b5cb1f7229bd1430076606225d6e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T436 : Nat := 82881856
private noncomputable def S436 : Nat := 9103
private noncomputable def exps436 : List (Nat × Nat) := [(2, 6), (109, 3)]
private noncomputable def certs436 : List (Nat × Gap) := [(1,⟨rootShift (F436*1) 0x144288508ef1c17dbcf364ef614 1587 4, 5549, 9031, 400, 651⟩), (109,⟨rootShift (F436*109) 0x1f0c79b526d45ce70d62c2902ed 1591 4, 4791, 8626, 436, 785⟩), (2,⟨rootShift (F436*2) 0x1ca6dd54b57e331bd1d5bb24395 1588 4, 5033, 8772, 1443, 2515⟩), (218,⟨rootShift (F436*218) 0x15f46bbe209a0f56cb412c0a83f 1591 4, 57, 319, 1591, 8904⟩)]
private theorem check436 : (certs436.all fun (r,w) => w.check (F436*r) S436) = true := by decide +kernel
private theorem sBound436 : T436 < (S436+1)^2 := by decide +kernel
private theorem matches436 : (certs436.map Prod.fst) = cores (exps436.map Prod.fst) := by decide +kernel
private theorem T_eq_436 : divProd 436 = T436 := by decide +kernel
private theorem fact_436_checked : F436*T436 = factorial 436 := by
  change F436*T436 = factFrom 1 0 (400+36)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_436 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 436) : factorial 436/Q+1 ≠ y^2 := by
  rw [T_eq_436] at hd
  exact exclude exps436 certs436 fact_436_checked (by decide +kernel) (by decide +kernel)
    sBound436 matches436 check436 hQ hd
private noncomputable def F437 : Nat := 0x738434e3d5bb8f778844a2296b675f9a8c661367354bd0d5e3269df117cabca879eb61d6486bf6f38fc5ccc10bd2e43c8cc08458e23b5dc673de782d815fc67cf982dec60e675667e1df79935f8e3312b0b0e3c4476e0b0516bbfd0f756adde8c7891a32f00def40e97742897e66ca8c760fd97e9055fde5eceb6c45f32ec3c2f5300debfbacc63159c309832b92bb688f6235f5777b7d39fbdebd5186b182dd9de06e6c45ea614cf647a1f018180957f153cc8b9b9e2f02f63d8d04e9a6166f8c4069fc6a76224c30f70dbdf550617f532c07145cb01f2e46a265b2e9cec061ce5f045ab6f62ad8f0cf4a0b9adf49fc3e70ed180028a5da073b60b0e04785006a3c2c60cf117dee20ac90f6e93e7f3fae6649c3c9f3e949766304974c7f2833346afba47a8c00123f0200e36e2c76f98dc2cc90b9784768c7085584bfc73f068ee20c6d0a85430f7daed0cee88e2eebafad6ebd12358054db800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T437 : Nat := 190969
private noncomputable def S437 : Nat := 437
private noncomputable def exps437 : List (Nat × Nat) := [(19, 2), (23, 2)]
private noncomputable def certs437 : List (Nat × Gap) := [(1,⟨rootShift (F437*1) 0x17d1966c36a2cc8c9d8a0cf7b50 1596 4, 261, 352, 109, 147⟩), (23,⟨rootShift (F437*23) 0x13ddbd574516e976a18c48959bf 1598 4, 1, 9, 48, 431⟩), (19,⟨rootShift (F437*19) 0x15db87b6569baf9a36fc0efa123 1598 4, 103, 382, 24, 89⟩), (437,⟨rootShift (F437*437) 0x123afea76db2b55fbcb41db0411 1600 4, 43, 134, 112, 349⟩)]
private theorem check437 : (certs437.all fun (r,w) => w.check (F437*r) S437) = true := by decide +kernel
private theorem sBound437 : T437 < (S437+1)^2 := by decide +kernel
private theorem matches437 : (certs437.map Prod.fst) = cores (exps437.map Prod.fst) := by decide +kernel
private theorem T_eq_437 : divProd 437 = T437 := by decide +kernel
private theorem fact_437_checked : F437*T437 = factorial 437 := by
  change F437*T437 = factFrom 1 0 (400+37)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_437 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 437) : factorial 437/Q+1 ≠ y^2 := by
  rw [T_eq_437] at hd
  exact exclude exps437 certs437 fact_437_checked (by decide +kernel) (by decide +kernel)
    sBound437 matches437 check437 hQ hd
private noncomputable def F438 : Nat := 0x433560faff103dfd31d09615b3615aee0a3c3ceefd80e475656a0c857342214fed2df308e43cf45280a2c5b784a47fb5c82bbe3aac72f56df5897b9fad3fab33caf2db647930b4adb30acccf89fb3fda8412921416f041cac6c85af8c42ad3910bfcb71d183998d36ae8472baa845451721261ca947962477ab2c3158a953fc2026b2ee62fa969479e211e9a8d883c1c30b01752305916b66d094f73c7586cc2665fdd3156e45a244bf14fb5aebdf9f63fe4b2c021f9429bd18748139db86989d5cd6ba92ac3389981240c1025bb1a0ab6dc33ec11589e65e7b7a41993c2b3b44317aeba837af7d59f9f207af1462544fd4ebe31d842b9281e37f57c40100c96c6565fb336bb74af5e63540f87e6be623d7b41d3f439902e2b5878199ba3f7f9d0b137ff91757d308b80719975236d6510f0be0836fd92fa38c426fcc74e3a82221e94f4280f1fde9bfe3ac7af6ea878a5045d031f15fe37500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T438 : Nat := 36804120336
private noncomputable def S438 : Nat := 191844
private noncomputable def exps438 : List (Nat × Nat) := [(2, 4), (3, 4), (73, 4)]
private noncomputable def certs438 : List (Nat × Gap) := [(1,⟨rootShift (F438*1) 0x1f3a1132a3c5d4dbeef29fa2976 1592 4, 29748, 51943, 104695, 182808⟩), (73,⟨rootShift (F438*73) 0x1d3d140e8e33b867af03d5abe91 1595 4, 158957, 191549, 153080, 184467⟩), (3,⟨rootShift (F438*3) 0x120760786f47153784ab9ebef1f 1592 4, 22474, 37027, 109005, 179591⟩), (219,⟨rootShift (F438*219) 0x10e1831257278e4186ad23a1bf6 1595 4, 107748, 146147, 129503, 175655⟩), (2,⟨rootShift (F438*2) 0x1614a8bb87f4887a3ba00a188e8 1592 4, 36556, 147977, 13513, 54700⟩), (146,⟨rootShift (F438*146) 0x14acbfe9848369062330d2b4b74 1595 4, 46667, 114064, 39524, 96605⟩), (6,⟨rootShift (F438*6) 0x197f20e6a464be1474de5731d93 1593 4, 69092, 72563, 121543, 127649⟩), (438,⟨rootShift (F438*438) 0x17df8a770173b883906d1370f38 1596 4, 76623, 178483, 81748, 190421⟩)]
private theorem check438 : (certs438.all fun (r,w) => w.check (F438*r) S438) = true := by decide +kernel
private theorem sBound438 : T438 < (S438+1)^2 := by decide +kernel
private theorem matches438 : (certs438.map Prod.fst) = cores (exps438.map Prod.fst) := by decide +kernel
private theorem T_eq_438 : divProd 438 = T438 := by decide +kernel
private theorem fact_438_checked : F438*T438 = factorial 438 := by
  change F438*T438 = factFrom 1 0 (400+38)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_438 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 438) : factorial 438/Q+1 ≠ y^2 := by
  rw [T_eq_438] at hd
  exact exclude exps438 certs438 fact_438_checked (by decide +kernel) (by decide +kernel)
    sBound438 matches438 check438 hQ hd
theorem band_429_439 {n Q y : Nat} (lo : 429 ≤ n) (hi : n < 439) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn429 : n=429
  · subst n; exact exclude_429 hQ hd
  by_cases hn430 : n=430
  · subst n; exact exclude_430 hQ hd
  by_cases hn431 : n=431
  · subst n; exact exclude_431 hQ hd
  by_cases hn432 : n=432
  · subst n; exact exclude_432 hQ hd
  by_cases hn433 : n=433
  · subst n; exact exclude_433 hQ hd
  by_cases hn434 : n=434
  · subst n; exact exclude_434 hQ hd
  by_cases hn435 : n=435
  · subst n; exact exclude_435 hQ hd
  by_cases hn436 : n=436
  · subst n; exact exclude_436 hQ hd
  by_cases hn437 : n=437
  · subst n; exact exclude_437 hQ hd
  by_cases hn438 : n=438
  · subst n; exact exclude_438 hQ hd
  omega

private noncomputable def F439 : Nat := 0x23feb13a53dc300b705ed7aeabc15c958a05647e6e25af7db21f07aa1f5a19a4174c34812283bca55b4848bc0d60f61cc11d4fb20e680af43dbbfbb3f95e2e04d315d3521dee8374f3652e71bcb30173e73bb56b1a6b56afd632a3aa08a03b83a1c812e1b4b0daa82a392ea62e88f12a9d11b2fcb2e12afc764b2dccc0282ba10039eb627b48359c1f779587758660efd2bbec700a9849b910a784924bd46c8e9ad3d2e3970e89fdd81e1cf5100eaf6a5d291295fbe1459672961cfe5ff6ef934e67381b0c402025d40ac7ed8e86bc2d4fca26cfebc854ca087429b4f5badc8fe77b4623bbe664ac879158b7dd74da02da1ca4a845dd9375f841154ab396eb6894ec3227dcf662a00ae39ed400b222f40a427d5b9558571bec8824299e2ad3fe6c436d2f0f81df6fa3fc21a87ec3d637e175d19d3da78dddd62783186976228e70db583ecaece12254adcfc5aa8b237c0be64e0471270cacc51989525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T439 : Nat := 439
private noncomputable def S439 : Nat := 20
private noncomputable def exps439 : List (Nat × Nat) := [(439, 1)]
private noncomputable def certs439 : List (Nat × Gap) := [(1,⟨rootShift (F439*1) 0x2aab71123f8f6136f219443eca0 1609 4, 19, 20, 1, 1⟩), (439,⟨rootShift (F439*439) 0x20958f0f785af09c48d63c21059 1613 4, 0, 1, 1, 20⟩)]
private theorem check439 : (certs439.all fun (r,w) => w.check (F439*r) S439) = true := by decide +kernel
private theorem sBound439 : T439 < (S439+1)^2 := by decide +kernel
private theorem matches439 : (certs439.map Prod.fst) = cores (exps439.map Prod.fst) := by decide +kernel
private theorem T_eq_439 : divProd 439 = T439 := by decide +kernel
private theorem fact_439_checked : F439*T439 = factorial 439 := by
  change F439*T439 = factFrom 1 0 (400+39)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_439 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 439) : factorial 439/Q+1 ≠ y^2 := by
  rw [T_eq_439] at hd
  exact exclude exps439 certs439 fact_439_checked (by decide +kernel) (by decide +kernel)
    sBound439 matches439 check439 hQ hd
private noncomputable def F440 : Nat := 0x164a0f924c2d45f318e3971328c985c3a725fc1e5a4395dedd7730a8944c6caa2d1ec7578272ab40377abe4537b5ea72a47de367c946d6ddabe243e632ef7d483a09daef916b45eec1a968700ce3f3952340e7c40511e9b531ae6e8bd83f941135dceccdde71fc0df6091218c15128156d6d66e9cba767e022b068fe8373615b9390d6c7d3f460113cc4f99c4dbb89e9b631787e6dcfe40b00afda8fbe8ade6d8ed88ceb6636420c59d595d4d135a4da47191cc4053d71156dac4c3cb4aad0f147a98632dc64bc5cdae5f38d66ad999a752779542215e48ef3f5bc2b87f07d2e5ae9dd95f2b445610289b5cb5ebeb74cd970c03b4b115a21076fa53ea5248a9f56f51adbbe647c0c011bf2c8c63cc8fe1d0572721e99d021088ad1c1d7e46576c24d67282254dd8e5ac1dc851208d7e6c41f7ac87740ec931905204e01de8f34f5983b3ad13fe93f5123991cdaf6b54ba3f4a9b2a38e2203a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T440 : Nat := 1404822362521600000000
private noncomputable def S440 : Nat := 37480960000
private noncomputable def exps440 : List (Nat × Nat) := [(2, 24), (5, 8), (11, 8)]
private noncomputable def certs440 : List (Nat × Gap) := [(1,⟨rootShift (F440*1) 0xd8e566bcd4894bdc9959bfc318 1583 4, 3855179387, 36701909034, 176304367, 1678445071⟩), (11,⟨rootShift (F440*11) 0x82cb13aa74f39667574b5691c2 1584 4, 2847859292, 22911333553, 3650240513, 29366576564⟩), (5,⟨rootShift (F440*5) 0xc1ff6dc14c285d42a8a2a461cb 1584 4, 410234891, 1813264272, 8383264716, 37054562461⟩), (55,⟨rootShift (F440*55) 0xe9f85943dd61577b960e9d1fa7 1586 4, 80074324, 9936729393, 268967673, 33377228162⟩), (2,⟨rootShift (F440*2) 0x995e6346e724a72b52f21020e0 1583 4, 4239602676, 19166180623, 6322930987, 28584385525⟩), (22,⟨rootShift (F440*22) 0xb8f838aa4a45d56974a0fe91e0 1585 4, 8506388317, 21134156836, 13071664225, 32476603647⟩), (10,⟨rootShift (F440*10) 0x892d58e43a490ccc55eed179eb 1584 4, 370429999, 3616930350, 3601181041, 35162435651⟩), (110,⟨rootShift (F440*110) 0xa5711d449e284c16a359af7ff2 1586 4, 19339641433, 32736680335, 16157778375, 27350663528⟩)]
private theorem check440 : (certs440.all fun (r,w) => w.check (F440*r) S440) = true := by decide +kernel
private theorem sBound440 : T440 < (S440+1)^2 := by decide +kernel
private theorem matches440 : (certs440.map Prod.fst) = cores (exps440.map Prod.fst) := by decide +kernel
private theorem T_eq_440 : divProd 440 = T440 := by decide +kernel
private theorem fact_440_checked : F440*T440 = factorial 440 := by
  change F440*T440 = factFrom 1 0 (400+40)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_440 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 440) : factorial 440/Q+1 ≠ y^2 := by
  rw [T_eq_440] at hd
  exact exclude exps440 certs440 fact_440_checked (by decide +kernel) (by decide +kernel)
    sBound440 matches440 check440 hQ hd
private noncomputable def F441 : Nat := 0xfcfd60a8826692a968e779ff88d29f68454098199424636974019608888ba1dfcf847552b2e2665a3ca6c381cd3882b81c2427d0446e237461fb33b4d48764e323409a1ac891c07123f4a81d93fa7d509bac99f63351213610543c443a2ae25ca21047e3b6913fc8d57d1183f70ad0879fb2511d0930a00c79b36bc80b69cb8fb197dc4adcb22709a81fb489043f2be2ce8e1ea391d7a78b21938e1aae6e2f8cd5c4640af82a8924bc5ad58c81499bc535548763ae0e3abc0f70b9998dd38b031da312578de9f57b6c442db673fbb305427e7ef79912727b683965f13da78b2db920704f3ae7e5eba2ca5f0e02f8c6414936fd992698386c18cdcb71cfe2fed124f691cf54f312f8e573e15cc6cf8c6529c71d046b8745f0c08c22d62aa592c5260a83a648ddf6330a9262c9bf34be0569c5fbf14ba15b9f6b71a0247c9790f34cc1e76a5b7fc5bcd94558e7d6bb28eaa6b009ab521218075bbc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T441 : Nat := 794280046581
private noncomputable def S441 : Nat := 891223
private noncomputable def exps441 : List (Nat × Nat) := [(3, 9), (7, 9)]
private noncomputable def certs441 : List (Nat × Gap) := [(1,⟨rootShift (F441*1) 0x10184be31bd004cb6e5181fc60a 1602 4, 184219, 576819, 256490, 803111⟩), (7,⟨rootShift (F441*7) 0x30aa9af911fef61255e4c3643dd 1604 4, 9039, 280411, 22687, 703804⟩), (3,⟨rootShift (F441*3) 0x252b6ac1ed684a4476c7cf1c1c9 1603 4, 424232, 743795, 193867, 339902⟩), (21,⟨rootShift (F441*21) 0x3831f55477b5d39115618e6894e 1605 4, 799547, 879299, 11439, 12580⟩)]
private theorem check441 : (certs441.all fun (r,w) => w.check (F441*r) S441) = true := by decide +kernel
private theorem sBound441 : T441 < (S441+1)^2 := by decide +kernel
private theorem matches441 : (certs441.map Prod.fst) = cores (exps441.map Prod.fst) := by decide +kernel
private theorem T_eq_441 : divProd 441 = T441 := by decide +kernel
private theorem fact_441_checked : F441*T441 = factorial 441 := by
  change F441*T441 = factFrom 1 0 (400+41)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_441 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 441) : factorial 441/Q+1 ≠ y^2 := by
  rw [T_eq_441] at hd
  exact exclude exps441 certs441 fact_441_checked (by decide +kernel) (by decide +kernel)
    sBound441 matches441 check441 hQ hd
private noncomputable def F442 : Nat := 0x23821fc998fc12241e835bb4dcfa9a53ecd05fa5dcfe3eca66ddade28bdfceb8c0b0e87034b2f475b2d94057bc195017d18b6db356b09fa89ceaf72fb015aadb49f8ff2cdd814ebf4958f6e1246ea8e8f258658d572ab1506e581c67ad851d53890cf1b3aa0ab9786fd7fb58c07fcf66be730b65d7de50cbd6ec5a617f9f1be6c2b80289ad2ee76e30910092335950957568c7bd1312601250c61ffaaf1d76cab6a95f615cb50e78e7dab97a9fd210966469865d81a03e4f58fd38b651ff86e19e9f581384ece4b2ae125597c2f155dfae335046bb748d7c558061c533003196b294b7d4311ac7afa4ecf9c529fd397ddace9e2505f4e72d58ea0834d2f7461a1d9cf4fc15cec9ac2d80e2986aaff6fb94ca964ebc77e8a7410ed8676dd6c90addebfc40c35b3fa85660b4a86f34af5fe01e73eb53e48729effefa2d841b8cdf07f6886c4446ea198f4c59290d4aa4830021b68f40b1cfc0e605d0fa9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T442 : Nat := 38167092496
private noncomputable def S442 : Nat := 195364
private noncomputable def exps442 : List (Nat × Nat) := [(2, 4), (13, 4), (17, 4)]
private noncomputable def certs442 : List (Nat × Gap) := [(1,⟨rootShift (F442*1) 0x2af6085d151e7eaa98e3ae53220 1609 4, 72761, 140472, 33009, 63727⟩), (17,⟨rootShift (F442*17) 0x29ada8ae6c0fd17213df7ccd91c 1611 4, 39426, 149693, 34913, 132558⟩), (13,⟨rootShift (F442*13) 0x2fa938c54e347a20176360286a9 1611 4, 3732, 87707, 7091, 166648⟩), (221,⟨rootShift (F442*221) 0x2e3cec7d16a20661b275cf05641 1613 4, 128931, 195221, 212, 321⟩), (2,⟨rootShift (F442*2) 0x3cc19124688b13f7b6f591edc40 1610 4, 64827, 115862, 74693, 133495⟩), (34,⟨rootShift (F442*34) 0x3af12d24850a515d9252b386101 1612 4, 21404, 76803, 36695, 131671⟩), (26,⟨rootShift (F442*26) 0x21b3910fb17eeb62dfacd3b64b7 1611 4, 97495, 159421, 30491, 49858⟩), (442,⟨rootShift (F442*442) 0x20b1f8155ab42f74ee7bf7f5ec7 1613 4, 55828, 76239, 110871, 151406⟩)]
private theorem check442 : (certs442.all fun (r,w) => w.check (F442*r) S442) = true := by decide +kernel
private theorem sBound442 : T442 < (S442+1)^2 := by decide +kernel
private theorem matches442 : (certs442.map Prod.fst) = cores (exps442.map Prod.fst) := by decide +kernel
private theorem T_eq_442 : divProd 442 = T442 := by decide +kernel
private theorem fact_442_checked : F442*T442 = factorial 442 := by
  change F442*T442 = factFrom 1 0 (400+42)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_442 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 442) : factorial 442/Q+1 ≠ y^2 := by
  rw [T_eq_442] at hd
  exact exclude exps442 certs442 fact_442_checked (by decide +kernel) (by decide +kernel)
    sBound442 matches442 check442 hQ hd
private noncomputable def F443 : Nat := 0x13b8b1aa173c58be5eda49a37a83803a7123c25a338926e044119394816796e281de38f963e7a29e4c3ab3c68d0cb48eca148c29e0d78b07c8d3e09d847ed8de2b4f304351687dfddd37df6fa86c77d1f0eb0e1c7ab0ba3329fab19466710c9abe3affe5914394e062d57656c78702b3bb2d4b1dec0c77e00eedf310ad2dcecbf6824942c57f1ea5b7224691e2b0700d2d4760d6895f9780dd8aa8db7308bf2c6957ec8102f7a8387539666860a8ef82335a65f0a08bd2c6e60c7f4b45231b55de5574f823ff2da62481f3f5819f6282645f6fccc9a9ab7fcb8a04f8a0a1e6245386a46b2d9525927221f2f06320b132b8a3466b8e760941c343a21bff8f25a3d42e0437b0d1d209ae28c8acc53004d22ea072e43447ac3113538b87cf1e2662bcf27a0cf603a6980e92de08789e866bba229808f46e5dc251b2b24223f589bead011eccdc4a4964f5ac146c0acd831bad90736629b7a211187dcb2dfbe9329f90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T443 : Nat := 443
private noncomputable def S443 : Nat := 21
private noncomputable def exps443 : List (Nat × Nat) := [(443, 1)]
private noncomputable def certs443 : List (Nat × Gap) := [(1,⟨rootShift (F443*1) 0x734ad6307eded2b438f614ccb65 1627 4, 11, 16, 9, 13⟩), (443,⟨rootShift (F443*443) 0x57a4ace3b60d57633283eb8f0f6 1631 4, 2, 13, 3, 19⟩)]
private theorem check443 : (certs443.all fun (r,w) => w.check (F443*r) S443) = true := by decide +kernel
private theorem sBound443 : T443 < (S443+1)^2 := by decide +kernel
private theorem matches443 : (certs443.map Prod.fst) = cores (exps443.map Prod.fst) := by decide +kernel
private theorem T_eq_443 : divProd 443 = T443 := by decide +kernel
private theorem fact_443_checked : F443*T443 = factorial 443 := by
  change F443*T443 = factFrom 1 0 (400+43)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_443 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 443) : factorial 443/Q+1 ≠ y^2 := by
  rw [T_eq_443] at hd
  exact exclude exps443 certs443 fact_443_checked (by decide +kernel) (by decide +kernel)
    sBound443 matches443 check443 hQ hd
private noncomputable def F444 : Nat := 0x22cb55ab0dfd9b1412d4ee7439a1ce9482ac7da46f3504deeb743ebffb98433e4d16f55c5fe0bece85f16954c833e8105c672e4d18c04a4275a12f94872a7476488acebf7448c73ff3b2ad7796c5d9d629fe7bfaee7b00995e09463f9fd5490cec40d3eabe40d3ee75a4845f9379cd784364d252faa5ae4ad91a1ca04f0c94b8a87ac1f4b68283a0846fdbe61b4f87ea72c43d9cd4d9b7ab45105b8482d9840d9f2e2014b7ac7dd48821ad02add7ec0b9a7bd2e63a33265c02c469922b49b32f0391a9201a5278e5656be5789bd187e302a4461dd59e6b862bc0e35cd99bb2887af5f3ca976f08559b45480091753f2b98a9af66f839fe8b78517028c672de30c52fdb8cd83641a92ea87262a8394bc3d2e10ec659c252afcb3ecbf9869adb5dc48ac49594556c39e6c03e6808190116b583a23c1ca8e26211d86aa20bbe22d71b65d42970c6e0d44346370629c4583553f0d5ff17dbe2fb10faa9a42340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T444 : Nat := 7661218005651456
private noncomputable def S444 : Nat := 87528384
private noncomputable def exps444 : List (Nat × Nat) := [(2, 12), (3, 6), (37, 6)]
private noncomputable def certs444 : List (Nat × Gap) := [(1,⟨rootShift (F444*1) 0x2b664e643beffa5bc81afb66187 1609 4, 30104887, 43512703, 31486877, 45510190⟩), (37,⟨rootShift (F444*37) 0x39142f4a2fdf9ee76b977d5783c 1612 4, 76559437, 85944344, 2244262, 2519371⟩), (3,⟨rootShift (F444*3) 0x321d139a1bfee6bc12bd15159c6 1610 4, 16768502, 23323737, 52791637, 73429234⟩), (111,⟨rootShift (F444*111) 0x20f45949f6f9f035ba847e5860a 1612 4, 5980919, 7353025, 68123189, 83751596⟩), (2,⟨rootShift (F444*2) 0x3d60588208312942d2440953d39 1610 4, 50621168, 59742697, 49236617, 58108661⟩), (74,⟨rootShift (F444*74) 0x285c5ff9f0a0e9fa77cd81a6b0d 1612 4, 46527566, 52135247, 67821021, 75995071⟩), (6,⟨rootShift (F444*6) 0x236f86ec0a83aa5a4606aaf4b03 1610 4, 10703232, 10909291, 76576579, 78050834⟩), (222,⟨rootShift (F444*222) 0x2e9acc82a4bfbb30188b887436f 1613 4, 38089255, 47697941, 34352751, 43018838⟩)]
private theorem check444 : (certs444.all fun (r,w) => w.check (F444*r) S444) = true := by decide +kernel
private theorem sBound444 : T444 < (S444+1)^2 := by decide +kernel
private theorem matches444 : (certs444.map Prod.fst) = cores (exps444.map Prod.fst) := by decide +kernel
private theorem T_eq_444 : divProd 444 = T444 := by decide +kernel
private theorem fact_444_checked : F444*T444 = factorial 444 := by
  change F444*T444 = factFrom 1 0 (400+44)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_444 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 444) : factorial 444/Q+1 ≠ y^2 := by
  rw [T_eq_444] at hd
  exact exclude exps444 certs444 fact_444_checked (by decide +kernel) (by decide +kernel)
    sBound444 matches444 check444 hQ hd
private noncomputable def F445 : Nat := 0x220cf97081bc7fbb1953686ff2df9cf4b9953a8ee2c741f1efc5ef08986a8f0a5f745e40ede7a87a1ad3326351494a1ed7c8be8d4dd10f6d49a84945c164af03d5e7b5a86fc8e1a91822a29930d8b0a408ff8ca244b2970fdf0d25f7a3f73bc6ae941676e4747137ce997e988bd36aa92dbcdd07b77e7af27c7008c939887bed719726d9a8c971217b8e9f53e20c7b23436665364c3bbe58c544d85873b1c0f198cbd7f0424ac1402f49715d0b0fd567a901c06bc4833ffa2a3b3d8b8d01bab1846a9d05a39dd3848c640172cec5242487b5ee009a48038cbf4f4ca0cc7ff1ef069d3e61803d354d787e283ea260fe7588a95e404d79e01298a9b0e918a8ba53e5b5062f6f73551e7775a4c3af9b2fdfdbab3add16464889e90930e6cf0d77afed275d9b493b113f2f86d62be026a1d06adc401e58b9fd67f7499381f68dc1c16c7c559564b9e5dbbc331d2f12e74f3fe31b366b34bd07bd88f70919180f1a1c5c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T445 : Nat := 198025
private noncomputable def S445 : Nat := 445
private noncomputable def exps445 : List (Nat × Nat) := [(5, 2), (89, 2)]
private noncomputable def certs445 : List (Nat × Gap) := [(1,⟨rootShift (F445*1) 0x57bded7b78228a10bbe3a6cbed8 1631 4, 21, 242, 23, 265⟩), (89,⟨rootShift (F445*89) 0x4a67ad3359f41811d227471e93f 1634 4, 235, 336, 121, 173⟩), (5,⟨rootShift (F445*5) 0x4e7a8f11d8b1b32255b13a6f615 1632 4, 35, 313, 17, 152⟩), (445,⟨rootShift (F445*445) 0x8519850a654c11775b4997cef0b 1635 4, 15, 28, 232, 433⟩)]
private theorem check445 : (certs445.all fun (r,w) => w.check (F445*r) S445) = true := by decide +kernel
private theorem sBound445 : T445 < (S445+1)^2 := by decide +kernel
private theorem matches445 : (certs445.map Prod.fst) = cores (exps445.map Prod.fst) := by decide +kernel
private theorem T_eq_445 : divProd 445 = T445 := by decide +kernel
private theorem fact_445_checked : F445*T445 = factorial 445 := by
  change F445*T445 = factFrom 1 0 (400+45)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_445 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 445) : factorial 445/Q+1 ≠ y^2 := by
  rw [T_eq_445] at hd
  exact exclude exps445 certs445 fact_445_checked (by decide +kernel) (by decide +kernel)
    sBound445 matches445 check445 hQ hd
private noncomputable def F446 : Nat := 0x3b0e942a9814704076960b79116088f47de61f629a8932f21fd7cf9c0dacf50f6c5b876428d0d3a0a335fef34a632fa8a30e237a0eb02997addc29810e83bd0a7881cb7e2c03180bae2193ce654b726aab98f14f588d36efcb31fa138f487b4bb7f28ef88ce3385abf8a5b7f0ffb8701ad240570d6c8f5a0b63fa5968fbba44d14b29faf142b62f576d160abf0c2f5f4298cc643398a717ecd028dd604fb34a652766763515c87317e5abae55ff7cf20d68e327cc6a0fdf20160219a028ebdca93febaa7a39fa3abde9f0db6c8339e36536b5184203f257508075ce1e43015cf5608ce5b24f712c5b61f3c49da047663579062dc2f4525c7367c0808e8021c141d90615264661bfa000262fee222c4146a3e5497946b6b220169e1562897cdd6406cee9dd6cd3a5e257e9c0af66baf39ed2ce8bd62d0684b80c37218e476ce963c51c972bd78ab5d471949be6d36da2a15c79498962a7a90e751a36689cd302bf8f4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T446 : Nat := 198916
private noncomputable def S446 : Nat := 446
private noncomputable def exps446 : List (Nat × Nat) := [(2, 2), (223, 2)]
private noncomputable def certs446 : List (Nat × Gap) := [(1,⟨rootShift (F446*1) 0x853fc87692247b0d0e4b6b728eb 1635 4, 203, 282, 221, 307⟩), (223,⟨rootShift (F446*223) 0x8ec4b404d7c5ee95197fd0d3355 1639 4, 319, 357, 361, 404⟩), (2,⟨rootShift (F446*2) 0xbc7158a32074b70dbc3fbcbf8ad 1636 4, 59, 443, 2, 15⟩), (446,⟨rootShift (F446*446) 0xc9e7abf7e0184094f5f724ecd97 1640 4, 208, 335, 95, 153⟩)]
private theorem check446 : (certs446.all fun (r,w) => w.check (F446*r) S446) = true := by decide +kernel
private theorem sBound446 : T446 < (S446+1)^2 := by decide +kernel
private theorem matches446 : (certs446.map Prod.fst) = cores (exps446.map Prod.fst) := by decide +kernel
private theorem T_eq_446 : divProd 446 = T446 := by decide +kernel
private theorem fact_446_checked : F446*T446 = factorial 446 := by
  change F446*T446 = factFrom 1 0 (400+46)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_446 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 446) : factorial 446/Q+1 ≠ y^2 := by
  rw [T_eq_446] at hd
  exact exclude exps446 certs446 fact_446_checked (by decide +kernel) (by decide +kernel)
    sBound446 matches446 check446 hQ hd
private noncomputable def F447 : Nat := 0x66a879608e2ce7f55a7343acc03847b23b87670103324dc1f7157c9042672eacc07fffa2b6f3173e59461ebaefb91a75bd4c6f0c09715831439d76369c63b170abc4576e08e89056f3ccd1b0d323d6736dab2c8ef2426dee0e971daad2ddc536d5543b68044b82eafd944a60434a43fa62cfe9b54d203e3ac5f6d9f603c8508774d8c14383b21ca78e4c5ee394949dcfd7de2a5b23556371c245d8376ff169387d5b709f3f483924d811f4eee19142be159a992cf59679004822d1514e8ec4063299bf006aa99230ccabf1beb41daa18d511c5a2d1934766f818530eedbd4946cef528ed0582481165dc4ab909a97e38e8b42cd989664ae0a25a171824d6356883bfac2e2818e7aa393bb38bd4ab451ca688c96f5419666cbfc139089af2797b6b9afe3f73edd1d16aae06a3a0fc62cdeb40266e380dcc58a6a7ede0b16ea0dc9dbd18750ff5cfe4f668ba415c77ce2f9dee4d63e809e4e4ec2851738e84d423a1ae2c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T447 : Nat := 199809
private noncomputable def S447 : Nat := 447
private noncomputable def exps447 : List (Nat × Nat) := [(3, 2), (149, 2)]
private noncomputable def certs447 : List (Nat × Gap) := [(1,⟨rootShift (F447*1) 0xca2195cae05bdd55b35756ddcf4 1640 4, 19, 151, 56, 445⟩), (149,⟨rootShift (F447*149) 0x84794edd61a42ea7e94dbc6242d 1643 4, 11, 194, 19, 335⟩), (3,⟨rootShift (F447*3) 0xe966a7ae64a785192ddb9791cc7 1641 4, 83, 443, 3, 16⟩), (447,⟨rootShift (F447*447) 0x98f7b70f9440d6bb2f67ccdac1a 1644 4, 8, 131, 27, 442⟩)]
private theorem check447 : (certs447.all fun (r,w) => w.check (F447*r) S447) = true := by decide +kernel
private theorem sBound447 : T447 < (S447+1)^2 := by decide +kernel
private theorem matches447 : (certs447.map Prod.fst) = cores (exps447.map Prod.fst) := by decide +kernel
private theorem T_eq_447 : divProd 447 = T447 := by decide +kernel
private theorem fact_447_checked : F447*T447 = factorial 447 := by
  change F447*T447 = factFrom 1 0 (400+47)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_447 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 447) : factorial 447/Q+1 ≠ y^2 := by
  rw [T_eq_447] at hd
  exact exclude exps447 certs447 fact_447_checked (by decide +kernel) (by decide +kernel)
    sBound447 matches447 check447 hQ hd
private noncomputable def F448 : Nat := 0xae596739625a37ed773374a4305e39b11521c9dcab5eb62af08644c5a2e61bd0a8a706929bd17c2f991409d3191e6daf190dfd2d4e2e317330dab98658a30e3b7af2233c6fbf2f3ba11ccf5c921e93e152ed811cecea68a82073ace8d955d09c53b3711d71adedd5313d30e6f27599e5c69aee3490c69c5d9fef6e5c8704e34b9abe8dbea395b0f423895a3df859ce47ec52739eb2dcacea2025a4e60b8d568dba5c25f1338ea2b2fa293734fb56642e5231d89c6f2ba585e664ea550b3e062cb5ce57e010e4068902019ce38ec743ae08ffad1235b2fe8a9e8e66fee2ba582d9499fc1ac60701d1df3bba32bd98c4061e3f147a098e7fb52b152393d3c1b1e500c4db0535cf42605f22800df020e709a04a1f9e48e344af28a0429361953f76f91ee0eb64e025768f916309ee56833104e55b31efd9c2385f1b334f6e58ab0775fda910dd74e1eef04809bde6685d68e51ab63d73306d4c5f2c070017a7f343dcf06480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T448 : Nat := 3621980417894121472
private noncomputable def S448 : Nat := 1903150130
private noncomputable def exps448 : List (Nat × Nat) := [(2, 42), (7, 7)]
private noncomputable def certs448 : List (Nat × Gap) := [(1,⟨rootShift (F448*1) 0x4d8d2c03195f613b82f242d4d0a 1622 4, 155309672, 986604791, 252674431, 1605114485⟩), (7,⟨rootShift (F448*7) 0x753f2cb609b2fe9579a48063427 1624 4, 712804885, 1848694986, 46036996, 119399243⟩), (2,⟨rootShift (F448*2) 0x6dac9fff412a733d3689f5dd29a 1623 4, 160626951, 1382799485, 217306886, 1870743659⟩), (14,⟨rootShift (F448*14) 0x52e7eefc2d2ab5939ff9f18ac3e 1624 4, 159125608, 309360699, 960583571, 1867498316⟩)]
private theorem check448 : (certs448.all fun (r,w) => w.check (F448*r) S448) = true := by decide +kernel
private theorem sBound448 : T448 < (S448+1)^2 := by decide +kernel
private theorem matches448 : (certs448.map Prod.fst) = cores (exps448.map Prod.fst) := by decide +kernel
private theorem T_eq_448 : divProd 448 = T448 := by decide +kernel
private theorem fact_448_checked : F448*T448 = factorial 448 := by
  change F448*T448 = factFrom 1 0 (400+48)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_448 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 448) : factorial 448/Q+1 ≠ y^2 := by
  rw [T_eq_448] at hd
  exact exclude exps448 certs448 fact_448_checked (by decide +kernel) (by decide +kernel)
    sBound448 matches448 check448 hQ hd
theorem band_439_449 {n Q y : Nat} (lo : 439 ≤ n) (hi : n < 449) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn439 : n=439
  · subst n; exact exclude_439 hQ hd
  by_cases hn440 : n=440
  · subst n; exact exclude_440 hQ hd
  by_cases hn441 : n=441
  · subst n; exact exclude_441 hQ hd
  by_cases hn442 : n=442
  · subst n; exact exclude_442 hQ hd
  by_cases hn443 : n=443
  · subst n; exact exclude_443 hQ hd
  by_cases hn444 : n=444
  · subst n; exact exclude_444 hQ hd
  by_cases hn445 : n=445
  · subst n; exact exclude_445 hQ hd
  by_cases hn446 : n=446
  · subst n; exact exclude_446 hQ hd
  by_cases hn447 : n=447
  · subst n; exact exclude_447 hQ hd
  by_cases hn448 : n=448
  · subst n; exact exclude_448 hQ hd
  omega

private noncomputable def F449 : Nat := 0x223bad640defad0e8c7e51afd0a8297ea90d4f6df7b2fca374c41345fca46ba5c87413eee473affcd313e1b70598edf90dfac3a421b36aef232f7f76c2e87fa077cf95e91cec864b4eaa097f1bf7c474fd40baa48bcca563ac4791ef23fbbef9e0894bfc901e06aa5acd0ce17dd2e533382eb3bfc0bddaefe41e14a9b76dceb47457b08a16a7e151a2e7ef1cc246cb383640c3401cd44b3ca026f7af702c52d2cbdf91ae3acda26a1d85548d37662f2b82450dfd14ce0e49fb4a142ca9d52419a6844e68167583786ddd94c9e444d811f277da7392fca9b583fe6fa51d80c6d61ebb233e8a56345e7d1772d6f8531033c7f77e806767357344941881599f4a6abdf672f583180a734ed874cbe29840189f5fb352e3d57d887ecd75dbeed858511b557919609978ab9643dbc5cd42cf164187340bb949380bfa3ca5df516f75706af9d5ce87f548083ea04b3f8c12e1909f795278a7316a03238123adafa912cc40f81869e3de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T449 : Nat := 449
private noncomputable def S449 : Nat := 21
private noncomputable def exps449 : List (Nat × Nat) := [(449, 1)]
private noncomputable def certs449 : List (Nat × Gap) := [(1,⟨rootShift (F449*1) 0x15e07fc26ec716df6f8373c1ea10 1653 4, 7, 16, 4, 9⟩), (449,⟨rootShift (F449*449) 0x1084dcbdc276e49ef5a4a471b2c7 1657 4, 3, 13, 4, 17⟩)]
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
private noncomputable def F450 : Nat := 0xa89f0bcd0f2fdd0ff6a2038576b4e576bbcdeda0753100e60484143ec0fa2ae062cf06da449fc7a15b0b2c92a833d411c1ba98901be52405ded1c8da134b1b01c4c20248d4f3875cf1b1581117b08da25f45f7ce2845cafa0c61b2bb392f73835634b6662a267956440c739888e5efaeeb5cc906e9583f06192d7cea7439190657aeb3b1c3c7422e7cadc5229cb052eb27299d9d01a81f9e8862238fe47efe7641c2330401ffef4779d95bfd5a3a887e546d9b59259388fc4b5ae9f350acecc354105c1b78621dee58316dfb9c020bf4290e7c061f173255eb5b6925078fe6675adb575fce7a9091c7966336c10dc6ad85eac6f899032d87aa126fec95dd3f67b5cac6f0ca27a601d08e81201ba55797b50666e666a07a9d3d28f0851a8834518a727a1ac4309b9920becdf936740178585ebf86194a9ecffd536db8ce3ffb577bac10012d24a7ffd8ceece18ebdd46332f66b2db68f13500263e43bc4f65e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T450 : Nat := 756680642578125000000000
private noncomputable def S450 : Nat := 869873923380
private noncomputable def exps450 : List (Nat × Nat) := [(2, 9), (3, 18), (5, 18)]
private noncomputable def certs450 : List (Nat × Gap) := [(1,⟨rootShift (F450*1) 0x4edb8e45bef0b1a4e52ad9e4beb 1622 4, 274909177793, 854907157007, 24297164867, 75558845676⟩), (5,⟨rootShift (F450*5) 0x46884c7d1ebc74132cf688e64e3 1623 4, 100616894137, 406072222625, 148186571558, 598055137677⟩), (3,⟨rootShift (F450*3) 0x5b0e94dcdcc4319630c233f3cbb 1623 4, 159925992007, 210544507759, 551149526040, 725595034337⟩), (15,⟨rootShift (F450*15) 0x51719e307a9c3fc35904f4427cb 1624 4, 184291532127, 537150885764, 267584118437, 779922140621⟩), (2,⟨rootShift (F450*2) 0x6f8583dfe7b1887b3d762c81bcd 1623 4, 349704226086, 829923802975, 48890273827, 116027199434⟩), (10,⟨rootShift (F450*10) 0x63bf766eb69324ce3a0d2825e64 1624 4, 377085058613, 513848624664, 537379343271, 732279442411⟩), (6,⟨rootShift (F450*6) 0x406311fbcf9fc0dedcbb8a4ee63 1623 4, 263521908556, 512212191737, 283277942009, 550612343172⟩), (30,⟨rootShift (F450*30) 0x732dcffc43765ddf599489c39e7 1625 4, 383662341943, 619292314713, 494493495301, 798191502884⟩)]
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
private noncomputable def F451 : Nat := 0x3be8964c1a88f54e061afc367376ad43963d14918a5e82fff2f45093656e9f0735aa8900cd4d73ec770c507b5441b7d5f715d5c7f94abbc9d8e35016a43b7f504d8e4a1a2c69d3168c1ffaf3a09ed7e7b69a46582084b16189beb89b569837e8ef39ebe67486ec4b5b420fa558823a564058ca18071456afd959fb23fca50553221c86ede5905225dbbe9fed6da79b4ab8e08be66b7f8ff55af298ee27b4cddfaa1cb9f8ed5ac82294e999cea26d1ba829d75d9c71bc21951d439a8d41d025042de09c87ac05a8dd68d106a3d0a654f6edca96851f1d4b99ef50b8dee4780da2729d0e1dfe00c43016a57976b85890605d76423c5f3edd91e711a98de513531d0b58db0426c97252ead885d523b96bbc1e647e36e3eff2e8c0fe41664d19bf463d642c6d3b2f0f98a95b523739ae29b47efa17fd798480a1fb138b8e7ee62e5e15f58b475398b381f9d6188bc7dbd84db3402920fd638fe0c881834466d635a7a7f56f5f29c614000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T451 : Nat := 203401
private noncomputable def S451 : Nat := 451
private noncomputable def exps451 : List (Nat × Nat) := [(11, 2), (41, 2)]
private noncomputable def certs451 : List (Nat × Gap) := [(1,⟨rootShift (F451*1) 0x10898ef33a0d0f730f2c501af2da 1657 4, 317, 445, 265, 372⟩), (41,⟨rootShift (F451*41) 0x14a95dada06e17dbd2bbd0e1e460 1660 4, 295, 308, 227, 237⟩), (11,⟨rootShift (F451*11) 0x13f1dd11017c6c4f229035222a69 1659 4, 122, 325, 119, 317⟩), (451,⟨rootShift (F451*451) 0x18eb37202e0a31b55137e0fa04f2 1662 4, 89, 413, 25, 116⟩)]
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
private noncomputable def F452 : Nat := 0x3ba4cd18e95fba1c1d7e1d220436696216c7feb60d5e1b44bac69bfcf644f8051f1d18d1e2d45821aa3dffc95592780abf93e201207242d1eba889c9ef992ab61067e01383b392525dd7adde036ce1cb6bfedd9ce99caa7797b9071493b45ce7297144d63415adc9e2ba3ea218fb18ae41b6c3fa5cc4088015e3755edac32943b9c316510e323ba192d5dd3f91b46cc5f47572710b1e4edff34ab6b0c951f24252d1ca72815b44d8e176bcd5c82dd0f0b38f7171f534f20de68f0dfbd083c5ec3d327c526133802d93ce01ca45fcd918f28fdbd632cd19c606d17ca130b4278c156285fdd1cd6042c4445b6e849d87cf20e215aef222e8cc34ee13b70cd3f656072c56f5f14a941f783c38d895994c9b0d8d81bb3f149d09f87772ab071e5effc4a7dcaec366268d4a26405048f635f2c5b17e1fcc87725600a770ded361b911059485ceb945dc6ce2b09f54ebe89af1e7c0f183489d2614c96c8f9c0bced08f9d694ff0d85c73400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T452 : Nat := 92345408
private noncomputable def S452 : Nat := 9609
private noncomputable def exps452 : List (Nat × Nat) := [(2, 6), (113, 3)]
private noncomputable def certs452 : List (Nat × Gap) := [(1,⟨rootShift (F452*1) 0x1092f208c4ae4ba6f7ef1b7e57dc 1657 4, 8107, 9247, 2681, 3058⟩), (113,⟨rootShift (F452*113) 0x18f248a1d8c7de08324830405ee5 1661 4, 6521, 7871, 2990, 3609⟩), (2,⟨rootShift (F452*2) 0x17706e55a8c858027ee809583771 1658 4, 1792, 3299, 4043, 7443⟩), (226,⟨rootShift (F452*226) 0x11a3c8d69c5c20ab1d7a5dfe0d2f 1661 4, 321, 622, 4831, 9361⟩)]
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
private noncomputable def F453 : Nat := 0xb9865e297169dd9d39ab7ca629533f79e6cae8f53442686be73cfa35c0d244f6d95ffd8bd08eed8e8ec89794f875a4301f3cccc642c7e1f0d643899561bcdfc1a9a5df830a6845ad4d25dd1bf11dfa69f24a0f0f1133da115b001248efcc39d68b3c282b5128a7681224e0e53a1a45577a548e0b4989c4d3b8017e282ecada2ad1ac77876c878b6722de110965d92f9543e44fc6a16b572df7ad0bf6f07a09aa5b4f86210ddbdee1fc17ef989fbf2756c9ee4ff53a20cea7a556f12ecd996fc3e54dd281d555b277a9085aed50813c8b4abe6e1bbaa89dfefcdbda26061c0fc66f105cf9461bd0233b10888e22b206bf94b1d8012fe9d7a068d0d5cf25343572908cc6daff6f38bd8dfd03c074b4090bb3a0de5c2ba7f36705694d2ddad1ed5c88411a8054ed746c9cfbd828f4171beb11d2d03a5891786026f0402043473fe5c3b4ebeabc5ec020c443464faf1f96dc377c9f852fa2fee26d7ff7aa3a411d64467ded1b37bd49d390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T453 : Nat := 205209
private noncomputable def S453 : Nat := 453
private noncomputable def exps453 : List (Nat × Nat) := [(3, 2), (151, 2)]
private noncomputable def certs453 : List (Nat × Gap) := [(1,⟨rootShift (F453*1) 0x12cb7b5eb1b048c1b677bf6e537b 1666 4, 43, 391, 11, 100⟩), (151,⟨rootShift (F453*151) 0x30f1b0e8313268327beff67b07d3 1670 4, 138, 305, 119, 263⟩), (3,⟨rootShift (F453*3) 0x2b67a43a2533bc552aedcbc54f28 1667 4, 124, 445, 17, 61⟩), (453,⟨rootShift (F453*453) 0x38840a7e852abe5f986d2b9d288a 1671 4, 265, 279, 284, 299⟩)]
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
private noncomputable def F454 : Nat := 0x14791a6de2350a629f2b2c4839bf954c9811e5930bf3080cc2387e3fd975ed173eca55cdd9a91f640dc7393d4fb2c4f8728e17f77f347cbca3382777513c985126db4a96f6ba21a2013b705e5d266924a854fce07695962d97316e634850420b84e4f30da86ab40e671e2cf58e3b103c20f3f89025fc4cd5bf57092f5ebf0970a5b252f67d8d1beb2320965832681ee57ab36a9c333301dd87d6bf7764d424b18b39ab9a19970e8c2b3c90e15d88e6be34770678880cfba32c7e8cbe5d42bf6a480df9a087c1bfd887f1977d241d1787ca034ba43fc65945f711841f3cae80254311da59a3b66955a02be0b5cab23f472bba173ad9144f738d35b632139a22a89402493ecde3b94de2c4bda31db728082443f8c57902c512d01694869c8c7f67f16e8f530b4aea674658dfecb2e5b74406484191a81affbd1a562acad438bebfd3cb62953b714e3ae6f764c3d1800d90a433ab286cd9e264d240e01eaefa73851f10d9cd6c37ab0000bd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T454 : Nat := 206116
private noncomputable def S454 : Nat := 454
private noncomputable def exps454 : List (Nat × Nat) := [(2, 2), (227, 2)]
private noncomputable def certs454 : List (Nat × Gap) := [(1,⟨rootShift (F454*1) 0x3894005728a168fb7f9c51aa15d4 1671 4, 434, 449, 29, 30⟩), (227,⟨rootShift (F454*227) 0x3c156413a3c3863367dbd6265ba3 1675 4, 41, 304, 29, 215⟩), (2,⟨rootShift (F454*2) 0x2801bc4d9a1ea991e649cf21547a 1671 4, 348, 443, 11, 14⟩), (454,⟨rootShift (F454*454) 0x2a7c492bf3fe61c7f803f36948dd 1675 4, 199, 241, 308, 373⟩)]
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
private noncomputable def F455 : Nat := 0xb77e48f49f11b208b2050266923505c8236c2bae0eb44ab7733107042794cf88f2d893725bad7fc5fb1c5db0dc85ea25fb98a52ff38b13e712a4d435944864db3d6f4254524da1dac009eeb06715635e803b4d65d043e5c75a841dffff47f51aefc81f09a1033dd847ee4b6227a6ef3a31ca7e94b59117ab5bb9765eb732cdaa201d0ef91a25e5ea78e80c733b044bd0251cea26c5308a60e9c31754aa9ce6fbabcdff23475637c792990003feb56b698b08db65104b71a607392b2b9dac6bdfb44dc4f399138d622b4b63e258bd3220fd5b57313322d4a0371aba4bf8b71191187c793f6c9b79e3e7a97b8cd18a3c02be3d604e07bbe8e6e24c8031637d9a36b5174bb79bd192e073436b1a9d03e7d4e98cebee6ea78ecbb06b8848fed6321d8e5214c27660327a4d1893a7a0f7bed16da65e29144798fa3216f79ec69c18dec4962d29b0469d5ba76efb611083eb43fc50022baa88f7d80e38ac5a0949a7bc330121f6e2be725ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T455 : Nat := 42859350625
private noncomputable def S455 : Nat := 207025
private noncomputable def exps455 : List (Nat × Nat) := [(5, 4), (7, 4), (13, 4)]
private noncomputable def certs455 : List (Nat × Gap) := [(1,⟨rootShift (F455*1) 0x12e60b4b2c60819a9564e1fa06af 1666 4, 1299, 81767, 2765, 174046⟩), (13,⟨rootShift (F455*13) 0x29eea7f4f59253a14d49fbdc629d 1668 4, 48613, 189287, 39361, 153262⟩), (7,⟨rootShift (F455*7) 0x3924decfb76ec860deb49b774f2d 1668 4, 1433, 85819, 2955, 176968⟩), (91,⟨rootShift (F455*91) 0x3f654646a03b30af63894c8a9786 1670 4, 65269, 113201, 117497, 203784⟩), (5,⟨rootShift (F455*5) 0x21ce8e7155eddcefbb7d9a431b11 1667 4, 10393, 42599, 50275, 206068⟩), (65,⟨rootShift (F455*65) 0x25815e47f2f196e00d64ec740140 1669 4, 126056, 146675, 80467, 93629⟩), (35,⟨rootShift (F455*35) 0x331c759c9bf1077d1fcda7fbd4df 1669 4, 10437, 11042, 194801, 206093⟩), (455,⟨rootShift (F455*455) 0x38b3e787d815ec98cf65f79fbf0a 1671 4, 18368, 40797, 80053, 177805⟩)]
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
private noncomputable def F456 : Nat := 0x202ef2b0850c6171f2e357e99ab814539a649c9740cdbe8f833fe388c05b68288c3a64c78ebb6518f400ae78167d52a9b77e3a23504f9a6ab83a363712d509a7a7967a4337672868bfa991078da161d9cd759b6854c109c4ff5dc2f513d5be3a97504c605fbaef18bfae50f47d37238fcfd447a014118aaca08e993ea9b5d90c5555f87a9774b32b1766c1bdb087742008e7b9b049fed3cadd6bbbe38593865ff1dd17a67a77f13bc75210f998b5c9efd88da58b13c960f782e72bc6d06d48db5668f8c524d01f192683a591b288f8402f5c88b9bfa735c456a78b88d5860f3b503638d17f145be33dfe5c02ffe9a736ea50c42d184dbb98754666c90d37353a029d1768887d235c4d4794782335578077b6b05defa260252b45f727996c57b6a0e2bdbc755340bd88c8bee889f9fd6a75db5c130bf09e10319765fb02a6c537be6db1920a450119e79e4af89c12700f02233a8cef33f7e52b9e232e9780b63cd9f0c16db500781d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T456 : Nat := 1869471037565976969216
private noncomputable def S456 : Nat := 43237380096
private noncomputable def exps456 : List (Nat × Nat) := [(2, 24), (3, 8), (19, 8)]
private noncomputable def certs456 : List (Nat × Gap) := [(1,⟨rootShift (F456*1) 0x1690175450624acf1bf1ddc60c02 1653 4, 17060689487, 38831870779, 6660784015, 15160624332⟩), (19,⟨rootShift (F456*19) 0x14b48136c956897b63c30acd3674 1655 4, 2873962148, 23506051419, 3410430207, 27893807809⟩), (3,⟨rootShift (F456*3) 0x1a0da7d1544c03457033fb90e129 1654 4, 15678984545, 34576693638, 7501187157, 16542286237⟩), (57,⟨rootShift (F456*57) 0x17e87ee4da87b9beaa6ef592bd83 1656 4, 29463487088, 31819167281, 13504861425, 14584609198⟩), (2,⟨rootShift (F456*2) 0x1fe8a05caa0c5e10365ebfb0df50 1654 4, 3390571425, 43112931749, 10367699, 131830846⟩), (38,⟨rootShift (F456*38) 0x1d480bb2980f43da64a959a4c38b 1656 4, 9072673977, 38042380595, 9397397627, 39403970432⟩), (6,⟨rootShift (F456*6) 0x126c289de0511b8507e2ee00e23e 1654 4, 19257093179, 30219628392, 24803222498, 38923017085⟩), (114,⟨rootShift (F456*114) 0x10e7d810552fcbe6e4a7005acb4b 1656 4, 33034723135, 41478330179, 25101736789, 31517688898⟩)]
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
private noncomputable def F457 : Nat := 0xcbd99d349049f09f5d58ea7265c53d934c8efd361ca88fb458e14243de661129ce35a3f1d2b2d0b72ccf3f741f0c52b317b17a29b18170b483e04f5ef2f236b44390ac45ce16dde5bebee04ceb842d24471fb595df817609b1b811b2019ce62446f67d03f90e6a2802364d2222c581446c29d60073af4117787267422ddce3d01fa219520d302d3ee533f853565d415736cec38e784460a6812b8535884afad9e6482ed4361515ea1796150707f53b55cc0fdcdc296b0163e11db6964b1527db776d01e4e5172ad5178a797eb4d9e7bc78aa7812569abb3862b37dc423752a33251cbf793fe56d46985af0e855bcde61f84c020f17dd6730e946c8bbd286923b73740909b533c1b4a831c6eed5604076d5c5f1af4ccf8bd6c2bab619b95b21a55b79fb2ffeff2a46db0a7aee8541181b7f06ff829dd6c0106f8f86c50b7d5a6d38db7b3ea1e462c3fea37522fea9ef605e8d9c7e550e9a0b8fb71abb22b564d4830219a84becca901c8479835dd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T457 : Nat := 457
private noncomputable def S457 : Nat := 21
private noncomputable def exps457 : List (Nat × Nat) := [(457, 1)]
private noncomputable def certs457 : List (Nat × Gap) := [(1,⟨rootShift (F457*1) 0x47b88004529da28d9c5df133bd31 1688 4, 6, 19, 1, 3⟩), (457,⟨rootShift (F457*457) 0x6b5bc663637657dc37fbbb5e0acd 1693 4, 10, 13, 7, 9⟩)]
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
private noncomputable def F458 : Nat := 0xcb67abf42b5cc8695b7776ca76511b584998bcf01ff317c66619c7b5bf2bb6935b2c947eb5bb5e3bce3fb422d1d85048802a61dc778bc718bb7bc493d79604476f040f63d6060c5d6b0b9843cf0df2e98237accdfffef14efbabede23f1815b5868747154aadaf3c0b268836be159013a4f0bb43866fb5c540d9002f96d87eb447cf052498e5bb1ee5d20a3a8fbf6d5aefb37b956cd351e818ec4385587c0102c945ca1d87923eab898f9b214956834f7618c575f3ab0d20073136303c62cdc76c8b830205026f7d6e2087c32e4ecf31ffab36f89622c71bc181e95e8a3a3814d9929fc116f404835de43ea28480a6007f94817ed9c4e27e7faf2751361e4ff4e4ab1e422409b8e602609ed020ed74dd6c393706ac394b410d3427baa5635115587b6447ed1cca9a8b310666bbbd992c3468cca58b9b97667a7f00e2cc4d9190c1ad2b0ba189e5583f7adb2b4d7a9cb016cd05cb311930a037a5608aa838e914e2dca556e18eede4c1e7adca11080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T458 : Nat := 209764
private noncomputable def S458 : Nat := 458
private noncomputable def exps458 : List (Nat × Nat) := [(2, 2), (229, 2)]
private noncomputable def certs458 : List (Nat × Gap) := [(1,⟨rootShift (F458*1) 0x47cc93c0f9f79602372bb72d21a4 1688 4, 139, 262, 165, 311⟩), (229,⟨rootShift (F458*229) 0x4be9f6b148429ee249466d223782 1692 4, 284, 387, 91, 124⟩), (2,⟨rootShift (F458*2) 0x658a0fbf07abd9eb2b127b484c1e 1689 4, 107, 451, 14, 59⟩), (458,⟨rootShift (F458*458) 0x6b5bc663637657dc37fbbb5e0acd 1693 4, 233, 301, 257, 332⟩)]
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

private noncomputable def F459 : Nat := 0x70f3beb38e916d9cc9637c50f75c31265e76e4326001d4eee38e539aba3ab57482b96cba373ec678ad10f9bb62a497f10e7e0aa05c438126dd373e9e698ffc81e8258f9ac5e1a5c44f8042c90586012a892c8e20e732d0d11468d204f2d3b8f599434e3246165b88f0b922fb3a0d2499e2357e4069c9c15f0d0c69f5f54758cb482fcdab1dfde869079b8ea3e15dc0f00846dfb339d56548aaf5b910668a5e07daeb09c66ffcfef59f0cbb67f4312e42055eb62fcf09748acf9789d25587e97260d67f791220d4c991d98e8485f51fb0acd70bd37b6d4082084b8524eebdf00b801206e390b4d9a5d0099c524af4c0fec5eada8f5aabeb0340ff83f40d97245d16a758ebbb8badd246d3ded1e5e03a87f672229f2ba688645059affa298644365f50ed5fb37f019f41d77f5d27134747c4379018e9b522c20d37a2a97811c12f17693c29cfe374d9a4fe22e6b8b95b7415950194d36639f53f1c24527b29bb767bef701529882861592cf59c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T459 : Nat := 44386483761
private noncomputable def S459 : Nat := 210681
private noncomputable def exps459 : List (Nat × Nat) := [(3, 12), (17, 4)]
private noncomputable def certs459 : List (Nat × Gap) := [(1,⟨rootShift (F459*1) 0x6059a88b0bae170cf6c5608348f0 1684 4, 25042, 64083, 69611, 178136⟩), (17,⟨rootShift (F459*17) 0x5d7934174af76a280e030f47350d 1686 4, 12967, 206634, 294, 4685⟩), (3,⟨rootShift (F459*3) 0x6f4172f1bed905225bde8fee0b32 1685 4, 31712, 55585, 90593, 158792⟩), (51,⟨rootShift (F459*51) 0x6bef106b994e75e7f11ec82f7174 1687 4, 23995, 41199, 108004, 185441⟩)]
private theorem check459 : (certs459.all fun (r,w) => w.check (F459*r) S459) = true := by decide +kernel
private theorem sBound459 : T459 < (S459+1)^2 := by decide +kernel
private theorem matches459 : (certs459.map Prod.fst) = cores (exps459.map Prod.fst) := by decide +kernel
private theorem T_eq_459 : divProd 459 = T459 := by decide +kernel
private theorem fact_459_checked : F459*T459 = factorial 459 := by
  change F459*T459 = factFrom 1 0 (400+59)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_459 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 459) : factorial 459/Q+1 ≠ y^2 := by
  rw [T_eq_459] at hd
  exact exclude exps459 certs459 fact_459_checked (by decide +kernel) (by decide +kernel)
    sBound459 matches459 check459 hQ hd
private noncomputable def F460 : Nat := 0x3e50c38655c7a666ea1903354ef6f93cf01cb715f4edb7ba3f541a11cb82bfe2accedf4d4669f495a1ced24e382e1ef5f533fba8e29f6a39a5bccdb19c03712eec291029a299a143b59c081dd8203bfbe4f3e7bfc073cb8ddcea6c61d287f31621670c24defd6b51a9d6f8b15d5bdeca172b855456dae5a3279acd566ab7a0767a55a0bcbbf3bc73050e701ee57c2a17f382a785ab411ec9bc6535752d24bc757ccfd0a188c6cb06eab650c09e27f51dd1952d2efc249dd90f102ad1e6b4f93fc5b82fbaa3ec466315836719654a40e55a70ed0f97d715820cc797183d5444ebc8440b57345e9bd568bf8a9406c17f201e55daeeb75289d1722bfd298e8b3f78dff5ef2eb290a7eff6f9d2334c2b80e3ea4e82897d3e006cfa25f389ca94a7d0114ce54a87fae5d107fb2b2e67eb432001bab8a1a8bb1ea03f35d4d5aabe03ee98862017e28b758ba8cd8c18964e475e28782a4dd0b77dcb0a4a0c4dcc001b97ebf58b1e5dae73028b72bcb38800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T460 : Nat := 9474296896000000
private noncomputable def S460 : Nat := 97336000
private noncomputable def exps460 : List (Nat × Nat) := [(2, 12), (5, 6), (23, 6)]
private noncomputable def certs460 : List (Nat × Gap) := [(1,⟨rootShift (F460*1) 0x206dfc2b482fb27d8245c79e8273 1679 4, 12942087, 84658432, 4614316, 30183753⟩), (23,⟨rootShift (F460*23) 0x3618ab19bb5c378dae38baa57b2d 1682 4, 37538668, 94504633, 1514953, 3813936⟩), (5,⟨rootShift (F460*5) 0x3a030ad4d2c8c5dc4f7f816a47d1 1681 4, 43844244, 91683901, 18049177, 37743129⟩), (115,⟨rootShift (F460*115) 0x60c54046fbe81a04d2c96295ccc4 1683 4, 272173, 835095, 31703041, 97272878⟩), (2,⟨rootShift (F460*2) 0x2ddcc7a30d48a4f160964261b9cd 1680 4, 12509633, 57718732, 15481087, 71428851⟩), (46,⟨rootShift (F460*46) 0x26407cc043ffa0bee883ef89b304 1682 4, 32066750, 92379661, 10267441, 29579010⟩), (10,⟨rootShift (F460*10) 0x290545d14eddc676011e3aee9692 1681 4, 11921496, 16958783, 63789791, 90743412⟩), (230,⟨rootShift (F460*230) 0x446d557612fa25d92e438c30dfc1 1683 4, 27264672, 31246903, 64878535, 74354582⟩)]
private theorem check460 : (certs460.all fun (r,w) => w.check (F460*r) S460) = true := by decide +kernel
private theorem sBound460 : T460 < (S460+1)^2 := by decide +kernel
private theorem matches460 : (certs460.map Prod.fst) = cores (exps460.map Prod.fst) := by decide +kernel
private theorem T_eq_460 : divProd 460 = T460 := by decide +kernel
private theorem fact_460_checked : F460*T460 = factorial 460 := by
  change F460*T460 = factFrom 1 0 (400+60)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_460 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 460) : factorial 460/Q+1 ≠ y^2 := by
  rw [T_eq_460] at hd
  exact exclude exps460 certs460 fact_460_checked (by decide +kernel) (by decide +kernel)
    sBound460 matches460 check460 hQ hd
private noncomputable def F461 : Nat := 0x831817b0a94b907e3c8e03ef83ba558ac057fbe4d43e55500e2baabeb07c9bfe2be9d33176e58a23212c5d5b36680fcd60b0890378cec633ca738203547a37cf02867b99eca1e9ba9653d539c35cf058f5ded10452ce95c8349c1a026d1790ca5c5cd94161dda8dac3dcf8aa69c3af93785e855603084bca0615f5963af317ece075fc8d96253184e4ef4a16bbcc700f090158c8124d38fa0bf11e80398eed7d57e375d5e5f82c38ea91de7b9d975ae13ab658d753ad4869df9e0e6add5abb0ee01b23fdd7d8490a39b4b903f4ddc73d892672e884c9f6b3911de53cd4dab6fcbd5e26bbddaba64d0648b3626244d5ab51e47824eb14330cb1dbde399411e13ed9a33f06aff78d28616fc6473163320fae8ea67dbae5db5a6f6f59b0e3112c4c2cc27a8a3cabba2bdb4cc4fb09501a386ff95686b9cc9c6b3acde8e366b801acdc9f8dd05e219b924bb4e95e92d219962e64dd5c14c23c40bb8c03e452dfa86aa98a812453b7920f2adce889ecd58214b54800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T461 : Nat := 461
private noncomputable def S461 : Nat := 21
private noncomputable def exps461 : List (Nat × Nat) := [(461, 1)]
private noncomputable def certs461 : List (Nat × Gap) := [(1,⟨rootShift (F461*1) 0xb2decf58f1660a42ca060c925896 1706 4, 3, 5, 11, 18⟩), (461,⟨rootShift (F461*461) 0x854b0cdb99de1e238f1879a27516 1710 4, 0, 1, 1, 21⟩)]
private theorem check461 : (certs461.all fun (r,w) => w.check (F461*r) S461) = true := by decide +kernel
private theorem sBound461 : T461 < (S461+1)^2 := by decide +kernel
private theorem matches461 : (certs461.map Prod.fst) = cores (exps461.map Prod.fst) := by decide +kernel
private theorem T_eq_461 : divProd 461 = T461 := by decide +kernel
private theorem fact_461_checked : F461*T461 = factorial 461 := by
  change F461*T461 = factFrom 1 0 (400+61)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_461 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 461) : factorial 461/Q+1 ≠ y^2 := by
  rw [T_eq_461] at hd
  exact exclude exps461 certs461 fact_461_checked (by decide +kernel) (by decide +kernel)
    sBound461 matches461 check461 hQ hd
private noncomputable def F462 : Nat := 0x3c9538e81ff808792c87d2eca691da42809d9595d624fc7ca3e8ded205cdc08e4149cbaf19e0045bf012b1db904ed87763faa667d5d90f34583e5b252f23e00512991648e0900c969833a74ecbfcdd741ffce05de2d27d5be5be95774959c431c43aa2a4ff6b395db225f515d59cca19d4846868a9337a63efca41d9806db47a8f6e4fcc52ff8dbb2c59e1972cc06afde4cadb06093a710502eaf588ab7d3b3000dc563599dd30d8d37d2c13f0552bd31c79ec17725a1190416825c7ba4ac619e99f9fda7c61d025164a18813c14913ba0c1515721c843b261d14ada88d4c94436b0867152b394dba6aea4327405ccb6ae0a37eb64c6fa41ac51bb6314b0fc623c1f0a9dc36c9022c2ee29d7a1c205016d515501043dd56d923764458c926e846e12467739a9c720796191a61471aca24fbf9034a5f987ef0adac921c9cfb9eb911b017c165559cdb1b01c0f21ecb3d15e0fed21988585d5eca1f1df4913d632430bfe1d240bc2e17f9393730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T462 : Nat := 2075562447064149770496
private noncomputable def S462 : Nat := 45558341136
private noncomputable def exps462 : List (Nat × Nat) := [(2, 8), (3, 8), (7, 8), (11, 8)]
private noncomputable def certs462 : List (Nat × Gap) := [(1,⟨rootShift (F462*1) 0x20e3dc524ad9e40f14a14f9c9f2a 1679 4, 14454410582, 28014281121, 13198321975, 25579839457⟩), (11,⟨rootShift (F462*11) 0x27aabbe766cbfce5b022a92d1b3d 1681 4, 7067137225, 45180785519, 6676751529, 42685017878⟩), (7,⟨rootShift (F462*7) 0x31b9a1fb88982c25ed693299613a 1681 4, 2661515316, 43597116547, 440826151, 7220980081⟩), (77,⟨rootShift (F462*77) 0x77f1078bdc0263954556619e1ec9 1683 4, 8320293193, 22596047040, 13878014520, 37689569543⟩), (3,⟨rootShift (F462*3) 0x25fa6ae80d380fe2e85f45d92df2 1680 4, 2681068211, 4587820155, 25401960868, 43467610249⟩), (33,⟨rootShift (F462*33) 0x2dcdad43d8a7cb8aeeefb8b4a450 1682 4, 17185277951, 43523314173, 16084418916, 40735286317⟩), (21,⟨rootShift (F462*21) 0x396ae9edb345a86a97318ed0a961 1682 4, 37531379857, 42724766103, 2916150460, 3319671347⟩), (231,⟨rootShift (F462*231) 0x453f8e99d02f9ef8c598e1fb0be4 1683 4, 16263175400, 29832686819, 14353513579, 26329659788⟩), (2,⟨rootShift (F462*2) 0x2e837b292facddce27da1ec7158a 1680 4, 34806045200, 39996797823, 7389700287, 8491753276⟩), (22,⟨rootShift (F462*22) 0x3818f66952c6e2235b8a9cf69b88 1682 4, 16113549521, 41818395355, 2397848581, 6222972774⟩), (14,⟨rootShift (F462*14) 0x232935aaacc7826a82080bfd2d37 1681 4, 27609555143, 38567648630, 7606821974, 10625931333⟩), (154,⟨rootShift (F462*154) 0x54cfbc0c24fd0598eecaefbd6d6d 1683 4, 372104839, 454926109, 37184757621, 45461158592⟩), (6,⟨rootShift (F462*6) 0x35b593284ccff1e0caabf8ce2759 1681 4, 16122013257, 41854749826, 2592936004, 6731584079⟩), (66,⟨rootShift (F462*66) 0x20634e3b3563c8931d0d8c3905f7 1682 4, 15533523613, 24699122987, 22552592259, 35859812864⟩), (42,⟨rootShift (F462*42) 0x2899b39cdbdb277a566224b99f4b 1682 4, 6941063005, 43276340728, 2148643237, 13396423107⟩), (462,⟨rootShift (F462*462) 0x61ee8d34bc6a9ecfe5150565e5ab 1684 4, 4384206137, 11632825684, 16265897914, 43159091775⟩)]
private theorem check462 : (certs462.all fun (r,w) => w.check (F462*r) S462) = true := by decide +kernel
private theorem sBound462 : T462 < (S462+1)^2 := by decide +kernel
private theorem matches462 : (certs462.map Prod.fst) = cores (exps462.map Prod.fst) := by decide +kernel
private theorem T_eq_462 : divProd 462 = T462 := by decide +kernel
private theorem fact_462_checked : F462*T462 = factorial 462 := by
  change F462*T462 = factFrom 1 0 (400+62)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_462 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 462) : factorial 462/Q+1 ≠ y^2 := by
  rw [T_eq_462] at hd
  exact exclude exps462 certs462 fact_462_checked (by decide +kernel) (by decide +kernel)
    sBound462 matches462 check462 hQ hd
private noncomputable def F463 : Nat := 0x1aa092e0d394ef8a69fdf2f3e44c270bb99b26f37dada4ad4d8ed5d371222161bf6ca373e827b5bfac670e3accb42134adc37f665ee7d4c1493f17e07be6be89a9a1ef8736d0af94b474695b566ac6b7fbb9a8c99e2f42ab8d129466ede7453a6044626740182921e640281882113d8fa6b707da6547ed7fd9de3214ca7b7c042ea3eb0304a71037bf8d8bf70fd7516347cae067cc3aa42286d0b2bb58a0e444216bdd014910b94074020e95f0f57bf727204559c5789e693429ef2aebf3a3a6509c373e995947eee6125183da1a936de355599f3327b31e3f49d7ddabf66822a419298350d1733c5d56a0828bd87dfbc7175538b4a90771f438b9fa472fa535976de0c7545a1ab17b9177609a1ba74d302b2cb861e81bbeb58a18925610ef14bd67e4ea87bc7be594302ef302c75f81665b5f9787a95ba5e62ece8d7f4f40241bc45eea9a7c98c4b625501623f7916f316e9ff7a9dde743c06ffb92de66ba69e12d7844d04a9558596b6471f2c52a66c385aeb3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T463 : Nat := 463
private noncomputable def S463 : Nat := 21
private noncomputable def exps463 : List (Nat × Nat) := [(463, 1)]
private noncomputable def certs463 : List (Nat × Gap) := [(1,⟨rootShift (F463*1) 0x18ce311fa5d4a95e1201b492f34c7 1715 4, 15, 17, 8, 9⟩), (463,⟨rootShift (F463*463) 0x1271e52640103a64bf55af9cece19 1719 4, 5, 19, 4, 15⟩)]
private theorem check463 : (certs463.all fun (r,w) => w.check (F463*r) S463) = true := by decide +kernel
private theorem sBound463 : T463 < (S463+1)^2 := by decide +kernel
private theorem matches463 : (certs463.map Prod.fst) = cores (exps463.map Prod.fst) := by decide +kernel
private theorem T_eq_463 : divProd 463 = T463 := by decide +kernel
private theorem fact_463_checked : F463*T463 = factorial 463 := by
  change F463*T463 = factFrom 1 0 (400+63)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_463 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 463) : factorial 463/Q+1 ≠ y^2 := by
  rw [T_eq_463] at hd
  exact exclude exps463 certs463 fact_463_checked (by decide +kernel) (by decide +kernel)
    sBound463 matches463 check463 hQ hd
private noncomputable def F464 : Nat := 0x47656d999f41b26d9e761bcec695bd0c0b819b00c90d97ef7e68188672ef1d2cd673bb8b65235d025fd58b11e2e5b391386bb7367a9c51194dd92ef520008f38c9a0d92ac573157ed9c0af382bbb9c1b94a61bde6843263a65a41df98422ce07b2a5e9353d9181ce22417d3388519ec0a15f2963d38a42ce0e4ddddbfe075113d1b35d5b078979fb3d13629065137c98066e3fed99042bdd15d91b0be31485a033d7dd28bfae628efb93036f246d46131298b729bac96649c3214a37a76e2b4103348aba518298ed7d1be4d9688a2ac4c5383e25d374e4d2ff5d7604f01204b31feac812c76686f1f858e348dcfdfd9dea6e00366232863a637f904638f77e7cfdc5170b558526a01a9af1e901b192910d4bf529bf5037175388b555b1bbc68b50608ffb49eff48a5c9da1a2dd8fe4ad662d34061062023aa8f84354adde92f1417cc1e176f3e545582a855b2fc420034aaebc604c750df6bf23a22f53850d69d7a6882fa6b2fe1a9d8d892eef4d4f9b21f2d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T464 : Nat := 21507498573824
private noncomputable def S464 : Nat := 4637617
private noncomputable def exps464 : List (Nat × Nat) := [(2, 20), (29, 5)]
private noncomputable def certs464 : List (Nat × Gap) := [(1,⟨rootShift (F464*1) 0xf260a72aa1d53f53e241f7aa18c4 1702 4, 2077614, 4405993, 2102809, 4459424⟩), (29,⟨rootShift (F464*29) 0xb40895187b2b74ab28cbdc9e395b 1704 4, 3728617, 4408701, 1258664, 1488239⟩), (2,⟨rootShift (F464*2) 0xab6305f6b597a3cb731e7b052813 1702 4, 1887484, 2425043, 2184659, 2806854⟩), (58,⟨rootShift (F464*58) 0xfe9b192aacd8ac38511a8b826662 1705 4, 980960, 3699871, 415551, 1567327⟩)]
private theorem check464 : (certs464.all fun (r,w) => w.check (F464*r) S464) = true := by decide +kernel
private theorem sBound464 : T464 < (S464+1)^2 := by decide +kernel
private theorem matches464 : (certs464.map Prod.fst) = cores (exps464.map Prod.fst) := by decide +kernel
private theorem T_eq_464 : divProd 464 = T464 := by decide +kernel
private theorem fact_464_checked : F464*T464 = factorial 464 := by
  change F464*T464 = factFrom 1 0 (400+64)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_464 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 464) : factorial 464/Q+1 ≠ y^2 := by
  rw [T_eq_464] at hd
  exact exclude exps464 certs464 fact_464_checked (by decide +kernel) (by decide +kernel)
    sBound464 matches464 check464 hQ hd
private noncomputable def F465 : Nat := 0xe909a861a67e89c36cc40d007e5cfe1d958ec54914043f01a7ac766e150018f5aa37d9027bd8302027671175862451df63161d6521575bbe1249bd7bfbc4a8fa75e942779065b9c961c8d6f4ec6cca3e63442d96b4c827210c766a487d0d9a3c3888c404b81f2416c6f841dade4294bbee57247035bbe715ee756b36d3d93d4c982b651c91876acd75acef6d4e0c1407311becf8b74f062d5e3e24100419d590d8b2b22111166b668c2a474b7a12bba8f917e9cbf09bbd99cb2b211bb2584919449441d45b7a217877c648a748402aa8ec4ce11b29a6f423353f2a29d76bcdda91da6fa48e78ae7aaccf43ab08fcf0897a5cfb62f5fb6f1b32ea16ddaae3a460e19059169276bbc41fc66fa5e96131ff5cdd2de80c68a93cae7b14ce19944281d0afda2e75b19bb5826f69a2ab5372a2a4c9e4518e65a1b415a7f510be93c6cfd461f32e0ca36e3429622b30888ece946593a1d1a5fd7ef94b7fb37f0520b4e09e1c8c28c6cb068b8429447464a45ebc81790000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T465 : Nat := 46753250625
private noncomputable def S465 : Nat := 216225
private noncomputable def exps465 : List (Nat × Nat) := [(3, 4), (5, 4), (31, 4)]
private noncomputable def certs465 : List (Nat × Gap) := [(1,⟨rootShift (F465*1) 0x862877f695624d6e8cc172efaf85 1710 4, 145860, 205559, 141059, 198793⟩), (31,⟨rootShift (F465*31) 0xc0c396d97960c6125be10817361c 1713 4, 44475, 101692, 68353, 156289⟩), (5,⟨rootShift (F465*5) 0xeffd40cf58d53aaaab63c5092b27 1712 4, 71874, 186833, 53267, 138465⟩), (155,⟨rootShift (F465*155) 0xac69d35d317416ba9fd129be9579 1714 4, 82707, 87992, 147605, 157037⟩), (3,⟨rootShift (F465*3) 0x9ae9938e4c942313630a5eba38c4 1711 4, 62611, 93462, 84239, 125747⟩), (93,⟨rootShift (F465*93) 0xde95b01900734979ba1a8b4f3738 1714 4, 115561, 159892, 91941, 127211⟩), (15,⟨rootShift (F465*15) 0x8a8ed08d0fc0a17a93b147bdb793 1712 4, 92681, 93189, 132636, 133363⟩), (465,⟨rootShift (F465*465) 0x18e2bf12ae187fc3f2fea7184e659 1715 4, 84667, 190942, 20771, 46843⟩)]
private theorem check465 : (certs465.all fun (r,w) => w.check (F465*r) S465) = true := by decide +kernel
private theorem sBound465 : T465 < (S465+1)^2 := by decide +kernel
private theorem matches465 : (certs465.map Prod.fst) = cores (exps465.map Prod.fst) := by decide +kernel
private theorem T_eq_465 : divProd 465 = T465 := by decide +kernel
private theorem fact_465_checked : F465*T465 = factorial 465 := by
  change F465*T465 = factFrom 1 0 (400+65)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_465 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 465) : factorial 465/Q+1 ≠ y^2 := by
  rw [T_eq_465] at hd
  exact exclude exps465 certs465 fact_465_checked (by decide +kernel) (by decide +kernel)
    sBound465 matches465 check465 hQ hd
private noncomputable def F466 : Nat := 0x57194bfa1c5ac88d22194a7ad02d6554966e15f315cb14395e27cbceed54371f0661736414e1b62ac86975cd4b6089db770d89a77f7c47f588b2146180cf609815b506173b913e2431b76ada76ae349789445db58f419074b483b626274122b778c79fb1b2ccc18220468f9c18e1b55abbc3349d94d98bf58ab3b37823c741da8dd599adc3f2025faa8040f964fc22a83654bb6f2747d925a807aac8737b05c9c84051bebe83e1074b40a5788e37723e2629f5065f8c1e1d35ff97d0e4d8a417f8fda5ae06c6d88c010e40d16a7f1ced5da5e38584db9e36fb5db1af62bc5895822f670a7edab6ed2df4b72c1de12d2544f8bbc153e9fc898723f86e8d22334bfaefafcc354ed1f3b260160fc8a5bc9657b32f788386234b6bb1898e0772865c029579ebe6f7fac143c53d81a7c449844b15a5f64ba5e19509e8dd6bb523c4974566515a4b3cde25e1bd421470008087838766e241344e1f891fda8feb120c7e8eae3a426069ae102ca221c1f8beac81752386cf9a88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T466 : Nat := 217156
private noncomputable def S466 : Nat := 466
private noncomputable def exps466 : List (Nat × Nat) := [(2, 2), (233, 2)]
private noncomputable def certs466 : List (Nat × Gap) := [(1,⟨rootShift (F466*1) 0x1b6e35bb3902503f20ec6cbd664ac 1724 4, 17, 260, 24, 367⟩), (233,⟨rootShift (F466*233) 0x1cc0a4ed8a9a8d2e9df570e8a6e0b 1728 4, 69, 134, 224, 435⟩), (2,⟨rootShift (F466*2) 0x136573c564f6f8ca5f1be08469874 1724 4, 77, 310, 39, 157⟩), (466,⟨rootShift (F466*466) 0x1454c2ef39b420e3aad3cdbaade8d 1728 4, 155, 441, 71, 202⟩)]
private theorem check466 : (certs466.all fun (r,w) => w.check (F466*r) S466) = true := by decide +kernel
private theorem sBound466 : T466 < (S466+1)^2 := by decide +kernel
private theorem matches466 : (certs466.map Prod.fst) = cores (exps466.map Prod.fst) := by decide +kernel
private theorem T_eq_466 : divProd 466 = T466 := by decide +kernel
private theorem fact_466_checked : F466*T466 = factorial 466 := by
  change F466*T466 = factFrom 1 0 (400+66)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_466 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 466) : factorial 466/Q+1 ≠ y^2 := by
  rw [T_eq_466] at hd
  exact exclude exps466 certs466 fact_466_checked (by decide +kernel) (by decide +kernel)
    sBound466 matches466 check466 hQ hd
private noncomputable def F467 : Nat := 0x1209aee64ac5c4070c670d56e9a35abb71cc49df30cc27cef6720d5af951e00f56960801e2bc137621b3a923b5437ce4b98a8779366c98b60720632d06495270d704d6842937cf06c664cc6ac0b28947beef2ec924ec33becf4f43e5ac42a304cf8d156030b79bf62717a4e7337e244b0ba107e23f6ec296688ac1a39a26d8b1173e139cc6b39b4258632214b60c205c668a71b61fba46e626a9a07c15bc62fd9f0ee3fdd8dbf746fef36214b4b1d712836ed1eca323184f8c2a0fec8498a691aff26583078ac7a2148af7e7ee8655995f54261bab78ec66c2741217829a61f76c6f399ea22fe300a3f3ad3c2cab1d55b725e400245515eaea42f0c7c30dec7014f689dff22d340670399aa9a24d64cb81a70d8d7cfaf448b34c4b2cf0265577c78ffd391cfbec87ecbd35c21d22ac3a9bfdba77ff001934d9c69ff4f98a298b54e115ca8b5359c087dd2e129406f69e307af74c4cc1694ad3699f072c8e63a2e8a3f074358ffaca7d024eae37f7dae12a668cbff7f078c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T467 : Nat := 467
private noncomputable def S467 : Nat := 21
private noncomputable def exps467 : List (Nat × Nat) := [(467, 1)]
private noncomputable def certs467 : List (Nat × Gap) := [(1,⟨rootShift (F467*1) 0x3c46c76013cbf35b79c9ff6da68c2 1733 4, 8, 17, 9, 19⟩), (467,⟨rootShift (F467*467) 0x2ca0d211570749e113b012cf432ed 1737 4, 11, 13, 17, 20⟩)]
private theorem check467 : (certs467.all fun (r,w) => w.check (F467*r) S467) = true := by decide +kernel
private theorem sBound467 : T467 < (S467+1)^2 := by decide +kernel
private theorem matches467 : (certs467.map Prod.fst) = cores (exps467.map Prod.fst) := by decide +kernel
private theorem T_eq_467 : divProd 467 = T467 := by decide +kernel
private theorem fact_467_checked : F467*T467 = factorial 467 := by
  change F467*T467 = factFrom 1 0 (400+67)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_467 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 467) : factorial 467/Q+1 ≠ y^2 := by
  rw [T_eq_467] at hd
  exact exclude exps467 certs467 fact_467_checked (by decide +kernel) (by decide +kernel)
    sBound467 matches467 check467 hQ hd
private noncomputable def F468 : Nat := 0x4385f9ee6948adc7f13e7e00dbb0019a32ac84c95869ed4dd239bf70155bd81d97224e05b9185ba8adf68627994668beb0523e7a90d48307c7492b7586bf7c4db43e05c72bafbccdcca0acab3aaeda81c30a8fa9d392722f6231225e73dc64d8d58bbc11ca378b7e002a0e83a809315adf8acfe0009f0f7844a364b28add155b5eb7aac1d15b421c60b520929bd920a0b89aa32217483f8253a99845fbda668e93b466da4f41951bc821ea8a87a27c9afad23c0f3a75f201e5bc0d6a8c660ae3ad45eb02ad7ac89ee79526b9715cbe4ff12b03cf66a210a8d2a2fc5f61a9485bb5f5ad4416f42ff810aaccdd808aaa60df95058e6d1e3f44001c50f182d73bf3303b6f79d71adf9b426f18b7352a80afc4423fc4fb738f02eacd3ae6fb4c8f42f1f1db2009d7898e93ec72d7e92a77ce44cb756a8138a57f94b6a2971cb14d430eaa341b1bf04cb5939d8e034d845750a28ff6e2d542ee81b245fd4dfb6cc059126acf7b2cd5531edc97414edac75ee871a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T468 : Nat := 1076992496812124640903168
private noncomputable def S468 : Nat := 1037782490126
private noncomputable def exps468 : List (Nat × Nat) := [(2, 18), (3, 18), (13, 9)]
private noncomputable def certs468 : List (Nat × Gap) := [(1,⟨rootShift (F468*1) 0xf93b455b4561778cfffe6c75c00c 1702 4, 244367499842, 442391004351, 535845294883, 970068189646⟩), (13,⟨rootShift (F468*13) 0x8a3fafd8c3c9c51fe820dd881871 1703 4, 661232900737, 798814523452, 590696735218, 713602016055⟩), (3,⟨rootShift (F468*3) 0x8fe4d5ecb4ffd5ab799778c17d73 1702 4, 135372523837, 282080068551, 456856688754, 951966931169⟩), (39,⟨rootShift (F468*39) 0x9fa2ccc77f8f4426434c83838219 1704 4, 187139326555, 194818787342, 935927008323, 974333765963⟩), (2,⟨rootShift (F468*2) 0xb03bb9bc7a629cced281bfd324ec 1702 4, 148568737491, 816818929573, 49204782106, 270523921307⟩), (26,⟨rootShift (F468*26) 0xc38367530eb71a35b2657ac82f3a 1704 4, 73970406609, 206252721304, 343581571018, 958013309119⟩), (6,⟨rootShift (F468*6) 0xcb7f270e4389321a033a088a3b94 1703 4, 104822323305, 365864105681, 271341472901, 947070263156⟩), (78,⟨rootShift (F468*78) 0xe1c261f863dcf4928a72d2e8ff23 1705 4, 339444798688, 650901519783, 310722628759, 595825395092⟩)]
private theorem check468 : (certs468.all fun (r,w) => w.check (F468*r) S468) = true := by decide +kernel
private theorem sBound468 : T468 < (S468+1)^2 := by decide +kernel
private theorem matches468 : (certs468.map Prod.fst) = cores (exps468.map Prod.fst) := by decide +kernel
private theorem T_eq_468 : divProd 468 = T468 := by decide +kernel
private theorem fact_468_checked : F468*T468 = factorial 468 := by
  change F468*T468 = factFrom 1 0 (400+68)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_468 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 468) : factorial 468/Q+1 ≠ y^2 := by
  rw [T_eq_468] at hd
  exact exclude exps468 certs468 fact_468_checked (by decide +kernel) (by decide +kernel)
    sBound468 matches468 check468 hQ hd
theorem band_459_469 {n Q y : Nat} (lo : 459 ≤ n) (hi : n < 469) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn459 : n=459
  · subst n; exact exclude_459 hQ hd
  by_cases hn460 : n=460
  · subst n; exact exclude_460 hQ hd
  by_cases hn461 : n=461
  · subst n; exact exclude_461 hQ hd
  by_cases hn462 : n=462
  · subst n; exact exclude_462 hQ hd
  by_cases hn463 : n=463
  · subst n; exact exclude_463 hQ hd
  by_cases hn464 : n=464
  · subst n; exact exclude_464 hQ hd
  by_cases hn465 : n=465
  · subst n; exact exclude_465 hQ hd
  by_cases hn466 : n=466
  · subst n; exact exclude_466 hQ hd
  by_cases hn467 : n=467
  · subst n; exact exclude_467 hQ hd
  by_cases hn468 : n=468
  · subst n; exact exclude_468 hQ hd
  omega

private noncomputable def F469 : Nat := 0x20d5b41041a55218ce0e74555d82efc7e3866c2b1503de77ff898e9afbef06eee37dd06f70eb5bae9eddd26e5d729eae9493d60b1ec34f77e7aaee1e7d010d6544f2e9cca2e076e2db71d724796f064bcdb8980a23e29af3dfbbf6f6cbf331bcb9184c53a075aa945158261d2fafd41867166f17d410b96dc00610fb44a87862e8cca443914f5a3014528b62d17e246cf9bca526665380d67b46314b7eef722ed130440481e92d902fd69e9735a614ddf4d435f5fb4874b041bf17716a2bac8cb214adb6ef45d8354edc97ca6e501d67a84471f52ec353c96b3284ecb08be8f7778b51b26daa1edd8625d9572ef5100d2e81c66e3620da9e34fddcc3a6474e9ffbb86c533641c186a3063291a2515e42a746df29277cfb3a34d8a2f13b0db1e875da845c642c0d2c8b8a4445786e38679574cd979e2e2ccad74e7774a9f682f122772b9dafc0291585c8308caf259d1f39277afb8c29ee76cce672dfa054b23fdb51edc3d898e117f27ba0f2822518be7f8747aa4eaa7cfa980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T469 : Nat := 219961
private noncomputable def S469 : Nat := 469
private noncomputable def exps469 : List (Nat × Nat) := [(7, 2), (67, 2)]
private noncomputable def certs469 : List (Nat × Gap) := [(1,⟨rootShift (F469*1) 0x2cad052337c57ba8b24bac6e74c40 1737 4, 20, 467, 3, 70⟩), (67,⟨rootShift (F469*67) 0x2baa08fbfc9e78c78cdbf46eaff5e 1740 4, 319, 416, 148, 193⟩), (7,⟨rootShift (F469*7) 0x21c59314240552f980f692714f629 1738 4, 196, 277, 317, 448⟩), (469,⟨rootShift (F469*469) 0x2101ccdfab79ce09940647fef58f4 1741 4, 293, 347, 331, 392⟩)]
private theorem check469 : (certs469.all fun (r,w) => w.check (F469*r) S469) = true := by decide +kernel
private theorem sBound469 : T469 < (S469+1)^2 := by decide +kernel
private theorem matches469 : (certs469.map Prod.fst) = cores (exps469.map Prod.fst) := by decide +kernel
private theorem T_eq_469 : divProd 469 = T469 := by decide +kernel
private theorem fact_469_checked : F469*T469 = factorial 469 := by
  change F469*T469 = factFrom 1 0 (400+69)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_469 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 469) : factorial 469/Q+1 ≠ y^2 := by
  rw [T_eq_469] at hd
  exact exclude exps469 certs469 fact_469_checked (by decide +kernel) (by decide +kernel)
    sBound469 matches469 check469 hQ hd
private noncomputable def F470 : Nat := 0x11cef6b7109cca8fa062251d213a7be7cc338e81ef5e106290e998895c7f0aca6947fd0b82ea404e7f1087af794d5aee39b9c7dda84963d6349ed82185a156459facff3d46e340241394bc296ba8497159514d96d3855d09b28b7dea23183ee20c226b528268e5d215870c7c0e88b53af1577c9bb5fd0257e45643a5668239125109c87ee66f4c9adaf2f80dbe05ed210204c796932c5e3f8a06a5eda1f446bfed8d7d442cf46d04d267862b238b02318586776183f539f49e5bd45568a20132992114f20316ff1611ad3d517ecee8a8502b854eb9d146544503097ad3f81a21097e761d8f3f1bcfa72227277f9443f18693e1b78704fc110903d0d46af13ae13d8ab117368d528e25a80a62948b5cbca8eeef02fd45a6959dde78f0d3c22c2c7285ce26e0a950f4549c9f49a689d35ea910b38c9034921474c7588d417089cdf6272a420b9b3174f9cd795820100509e32d283fdc6feafd87452480d6f002611f8dce2064116ee85c239fbc136c3b76736691d92c0944b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T470 : Nat := 48796810000
private noncomputable def S470 : Nat := 220900
private noncomputable def exps470 : List (Nat × Nat) := [(2, 4), (5, 4), (47, 4)]
private noncomputable def certs470 : List (Nat × Gap) := [(1,⟨rootShift (F470*1) 0x3ca9d5ca102c6210e760ec2f65f9f 1733 4, 25449, 187852, 26563, 196075⟩), (47,⟨rootShift (F470*47) 0x2365097d45ba9c31ab884d9752db2 1735 4, 67, 1165, 12645, 219872⟩), (5,⟨rootShift (F470*5) 0x36424e8a52bd92a74cf50c220ce87 1734 4, 5263, 220066, 145, 6063⟩), (235,⟨rootShift (F470*235) 0x3f50e038a17651d59bc5328c7ce10 1737 4, 14739, 15731, 194534, 207627⟩), (2,⟨rootShift (F470*2) 0x2ae54070bb91eaad7907e0c3827cc 1733 4, 192, 689, 61457, 220541⟩), (94,⟨rootShift (F470*94) 0x320e3dd39fe1b47ada4133eade817 1736 4, 112993, 131691, 116081, 135290⟩), (10,⟨rootShift (F470*10) 0x265dee1cfb61e6f19c43cf55c685b 1734 4, 4661, 17190, 57865, 213409⟩), (470,⟨rootShift (F470*470) 0x2cc567f22aca4556a24ced3560d18 1737 4, 28344, 102397, 43093, 155680⟩)]
private theorem check470 : (certs470.all fun (r,w) => w.check (F470*r) S470) = true := by decide +kernel
private theorem sBound470 : T470 < (S470+1)^2 := by decide +kernel
private theorem matches470 : (certs470.map Prod.fst) = cores (exps470.map Prod.fst) := by decide +kernel
private theorem T_eq_470 : divProd 470 = T470 := by decide +kernel
private theorem fact_470_checked : F470*T470 = factorial 470 := by
  change F470*T470 = factFrom 1 0 (400+70)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_470 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 470) : factorial 470/Q+1 ≠ y^2 := by
  rw [T_eq_470] at hd
  exact exclude exps470 certs470 fact_470_checked (by decide +kernel) (by decide +kernel)
    sBound470 matches470 check470 hQ hd
private noncomputable def F471 : Nat := 0x6df87ca8c76aa7734bc3d8657693924665d1dc16e2b82348254844e0f4bd2609b9311bf9282600a16cdf9ae9b55fc158430bcc0149b35ee119f87384257e0095f58038ea0041cb3f6ba050e8a5bdef6370c5792e893a7bcfac433542ca4168a5c12ba0393981a6d164c3194c27e288051e001497cb242a4277d0320331d77b99c4e877c70ac995cd3dbc3fad36e32d4ce32d86e5ae53bbf47832ab3cea3242bf5d7a7efe1606a7f875eb02d9878b8682f2add906da0a1b5587b3c92a404978fbcab42b2d2ad1bf7df100051083c609287f32065fb08a562cc37d7ff5361ae4f7f217307858e5df8fd73634a78138462d865937a36711be7e22906656730f6bb266a6bd5f0354b9b495f64f735c73c97a71c7c1777a9a9557afa8bba80748400171ac4c0cfff6c4449e5c7815d1643bd4c25f1282d48285fb02bc5543a7faabec41d72d8f2ec9823dd59d07bb4a2b27e4114ea4661055fe49312b178ca2e82baf2473056592a1f515b2e04a408c09ac062aa025d8dccb5d05dfd3f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T471 : Nat := 221841
private noncomputable def S471 : Nat := 471
private noncomputable def exps471 : List (Nat × Nat) := [(3, 2), (157, 2)]
private noncomputable def certs471 : List (Nat × Gap) := [(1,⟨rootShift (F471*1) 0x30d2e46e14c8eedb02a0f5b7ce086 1746 4, 396, 457, 13, 15⟩), (157,⟨rootShift (F471*157) 0x7cb0a57e678854665e4aebb06dbb8 1750 4, 260, 317, 333, 406⟩), (3,⟨rootShift (F471*3) 0x70c0f4919b369cc5c3a8dc8e8a525 1747 4, 413, 419, 69, 70⟩), (471,⟨rootShift (F471*471) 0x47fd64d1cea6c05f1e8792b56fc25 1750 4, 17, 127, 49, 366⟩)]
private theorem check471 : (certs471.all fun (r,w) => w.check (F471*r) S471) = true := by decide +kernel
private theorem sBound471 : T471 < (S471+1)^2 := by decide +kernel
private theorem matches471 : (certs471.map Prod.fst) = cores (exps471.map Prod.fst) := by decide +kernel
private theorem T_eq_471 : divProd 471 = T471 := by decide +kernel
private theorem fact_471_checked : F471*T471 = factorial 471 := by
  change F471*T471 = factFrom 1 0 (400+71)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_471 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 471) : factorial 471/Q+1 ≠ y^2 := by
  rw [T_eq_471] at hd
  exact exclude exps471 certs471 fact_471_checked (by decide +kernel) (by decide +kernel)
    sBound471 matches471 check471 hQ hd
private noncomputable def F472 : Nat := 0x3b6483a4cfc99291e62e97df02d9ad14f88d530ef05fae3709c36d96c3bc551aa2cc6b00e84b1ff93f6767830e9379a16c6acb5084223635480dcc7dfde1c4f9b28c810e165989e307afebcc31b9d567a002bc110441a6661280ad260f7f50d2c84d1c4e49694b45f91c5ad9eb17471025044a9b77aabc2e5461ac34d3c0b0e30c06cdc5d1817ee8039d3051d4e653d8e052e009c09754e9a82ed5c70c0f0f61da3ca9d9c88706e956e6830c1c4ff36ca5b428e8f7c8c6b7fcd6c65ecef77b1b44a302ad9f0d037990979a4cec2fb57e979d0869298d997f066952a4a9ee6463e4b9459afe5da8733cfec6efc5fbff6b946bc3b99683edde562ec109cb2ec2a548e71b76ca5bdcbef77afde8c0adff0db27265f0e6acc9c9083eb7f2a8d304c932c25729b95c5d43bf0f668cca88678b65d5ede23db20d66768d05a1de9df0a946b181edabb9a91a6712b6500addbc38977a576733e0e097270c7a572652edc8e5e16c1d896ec2d89d871deca5bb41fa0e7dd094683a7c0cde492800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T472 : Nat := 49632710656
private noncomputable def S472 : Nat := 222784
private noncomputable def exps472 : List (Nat × Nat) := [(2, 12), (59, 4)]
private noncomputable def certs472 : List (Nat × Gap) := [(1,⟨rootShift (F472*1) 0x2137cfd00e4a7272cdd73070df6fb 1741 4, 12908, 213809, 757, 12539⟩), (59,⟨rootShift (F472*59) 0x2298d0e1df6316a412927e0bd384b 1744 4, 24634, 174111, 21321, 150695⟩), (2,⟨rootShift (F472*2) 0x2efa34b8244fc9560d601df44cef4 1742 4, 5429, 23705, 48528, 211891⟩), (118,⟨rootShift (F472*118) 0x30ed6de215ea83beab207c7d7e927 1745 4, 21263, 42602, 108833, 218055⟩)]
private theorem check472 : (certs472.all fun (r,w) => w.check (F472*r) S472) = true := by decide +kernel
private theorem sBound472 : T472 < (S472+1)^2 := by decide +kernel
private theorem matches472 : (certs472.map Prod.fst) = cores (exps472.map Prod.fst) := by decide +kernel
private theorem T_eq_472 : divProd 472 = T472 := by decide +kernel
private theorem fact_472_checked : F472*T472 = factorial 472 := by
  change F472*T472 = factFrom 1 0 (400+72)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_472 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 472) : factorial 472/Q+1 ≠ y^2 := by
  rw [T_eq_472] at hd
  exact exclude exps472 certs472 fact_472_checked (by decide +kernel) (by decide +kernel)
    sBound472 matches472 check472 hQ hd
private noncomputable def F473 : Nat := 0x1737766471985b2187a8c05fa3c314c589e847598732007de84475edf40cfddadfbeae12ba2f308ed5979326a99f0f089e0b5cd4a34f32464c848a9f6e1c2380fd196559145df0572963dfa7f799ce83bcd5b2bd40063a058416c81a8ae2ddce349a987bbd0b507a5fb9b26684105abf4b7489e7d909f372326b3c49ace73afad8652356bc00f9caa86840e97f7c8b3e8a2552e7a5188bdc1d6e006cc50d3eb38bbbd0327790cf6f386ad85ac0b10e0f39c4d48adc0916a00003a7f22454e623b32e53e9581de9747c97866895343d5d4ea7704581b46cf7664956d6335ebc077bf9f84584b4ea6c2a5dee0a26359db5df56fae8355c376eda8fe0f07f3114cab81bc1078e401f79ec0d07720ab33b006f007c242bfed9422c492b462a8afc9a450bda0f03cd75299d8c1d20ddc872a740ba64498473d66669f60f705ff426b5ab473174950b58fd667a7b8c1c14cbbbc327bbdf2ea564ee08e206ac6d0f58c3c3de158e0ac8920443a70bdb779ebe0401be62f7c3c8225c068392d6e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T473 : Nat := 223729
private noncomputable def S473 : Nat := 473
private noncomputable def exps473 : List (Nat × Nat) := [(11, 2), (43, 2)]
private noncomputable def certs473 : List (Nat × Gap) := [(1,⟨rootShift (F473*1) 0x6a429549c459da3a011ee25663d29 1755 4, 237, 377, 215, 342⟩), (43,⟨rootShift (F473*43) 0x40d16b8fceed45a1508dbca382c6f 1757 4, 56, 81, 289, 418⟩), (11,⟨rootShift (F473*11) 0x4013c65c6322be638680c3b26f8c8 1756 4, 167, 189, 372, 421⟩), (473,⟨rootShift (F473*473) 0x4e2c6aee42b9a48a17997c83c840a 1759 4, 315, 377, 188, 225⟩)]
private theorem check473 : (certs473.all fun (r,w) => w.check (F473*r) S473) = true := by decide +kernel
private theorem sBound473 : T473 < (S473+1)^2 := by decide +kernel
private theorem matches473 : (certs473.map Prod.fst) = cores (exps473.map Prod.fst) := by decide +kernel
private theorem T_eq_473 : divProd 473 = T473 := by decide +kernel
private theorem fact_473_checked : F473*T473 = factorial 473 := by
  change F473*T473 = factFrom 1 0 (400+73)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_473 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 473) : factorial 473/Q+1 ≠ y^2 := by
  rw [T_eq_473] at hd
  exact exclude exps473 certs473 fact_473_checked (by decide +kernel) (by decide +kernel)
    sBound473 matches473 check473 hQ hd
private noncomputable def F474 : Nat := 0xc7c70ff59c347c375428d6b211ffa958a32234dbc13b2d854f95ae10a83c1104052632f4e56eff909d44880ac9f6d0844eba6d9e91dc23ab9ce05a2420c44b6bda24c290511940776c9d6177b55f83e6d9e583ec29cff1dff1203ff388e0cf6fa55a5b77aac739eb673dec28089ff0ca334b3122526505959395ef571112388338d795ba5109ff53e17ed3328e9c962ccb5c052dc2a84b5efbcf77bb8de3fa962f328000ef7392c9930c649c98311776d149b66cadc892c0eba22265ee240867c431983a3aaeb144fbe85e5510dacb170041edf373c499086acfaf9f7ac91c077a36d25329ae740e7784fffc0e21a1fdac0d82cd8db34184929760d44a0b606e269f46758497aa3f37ed5d662694485118f01b02f76e44d8d578dd732c2a755c736b873233a0e973ee693c7b2695478a63f49e7786fbfadec3210b6b7bdb930f3c5dc11b5b987828a691204e5813846bf1aa190c0c2e785e5fe53978f7bd28d0220cc2d95b65ef6b28f5211fde3aa99fd58d3c03105e7a45fa7de7900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T474 : Nat := 50479304976
private noncomputable def S474 : Nat := 224676
private noncomputable def exps474 : List (Nat × Nat) := [(2, 4), (3, 4), (79, 4)]
private noncomputable def certs474 : List (Nat × Gap) := [(1,⟨rootShift (F474*1) 0x4872b207740e344d2df5d1b506663 1750 4, 148239, 181787, 144461, 177154⟩), (79,⟨rootShift (F474*79) 0x413554817f3ec2be2ffa9ca605a36 1753 4, 24572, 200749, 5853, 47818⟩), (3,⟨rootShift (F474*3) 0x53a7e112d8aae1bb9e452adceff46 1751 4, 34616, 40843, 160411, 189267⟩), (237,⟨rootShift (F474*237) 0x4b4bcc18e62d3a2d06d84b6113b27 1754 4, 43397, 99459, 69771, 159904⟩), (2,⟨rootShift (F474*2) 0x6674fcfb4371c9d5c30f88b084d76 1751 4, 6549, 212183, 854, 27669⟩), (158,⟨rootShift (F474*158) 0x5c37ef0f7af346986f3ca9d59a2c7 1754 4, 68677, 144730, 62597, 131917⟩), (6,⟨rootShift (F474*6) 0x764ea0765c73ca13c5eaaea16c63a 1752 4, 103711, 158543, 116272, 177745⟩), (474,⟨rootShift (F474*474) 0x6a7c180a0eea02328cc266557d78a 1755 4, 9040, 53999, 32559, 194486⟩)]
private theorem check474 : (certs474.all fun (r,w) => w.check (F474*r) S474) = true := by decide +kernel
private theorem sBound474 : T474 < (S474+1)^2 := by decide +kernel
private theorem matches474 : (certs474.map Prod.fst) = cores (exps474.map Prod.fst) := by decide +kernel
private theorem T_eq_474 : divProd 474 = T474 := by decide +kernel
private theorem fact_474_checked : F474*T474 = factorial 474 := by
  change F474*T474 = factFrom 1 0 (400+74)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_474 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 474) : factorial 474/Q+1 ≠ y^2 := by
  rw [T_eq_474] at hd
  exact exclude exps474 certs474 fact_474_checked (by decide +kernel) (by decide +kernel)
    sBound474 matches474 check474 hQ hd
private noncomputable def F475 : Nat := 0x2aa0375b2442c92aee176a4cf293958513726064925ad25f526c0db02001760cc3193ebcdcae04a3235387243cf9b69fec40e4e68e762e81000aa08ac21bce0a9e200d9349ec5a69db0ee7691c4529efc6082da048a4c0a1169ef332beceac4bf804e21ad2c747c32969c160148caa0656ecf56726c09d08d9d048968edb87a0f18e0fa19df67dc440eb891a1de3fbf9cb4a17599a614544bae5c57ea16a5c1f40f5d1eb1948cf9ae05b9f409380da0bd6523b7300bea0660449301ebacae0c4a183d8df2b8826e20fae1578428ae8e75ab5a85dedd08b1f6f4316b50fa7559fed9e2cd6cce93eba19e2e1bef365904610ab74a3031cae50142c0e0e3393825b9e6933482c22d50459f56ab74bab70aaf9c535418eb06f769af1e7d8405ad688fb1759600f8363512c55c701fc7322a1f6620ae943c7502b0d757810c16f6229f8c362ac6d1b74f0b66a640656ee15a5d7fb5f7017e902b4ab43cd21560e951572d530df9580e37a5eaafabfac6c51b65be8e85ea9024a1893d7ea82531000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T475 : Nat := 107171875
private noncomputable def S475 : Nat := 10352
private noncomputable def exps475 : List (Nat × Nat) := [(5, 6), (19, 3)]
private noncomputable def certs475 : List (Nat × Gap) := [(1,⟨rootShift (F475*1) 0x4e6bd381f1d2672115b4c7c74f200 1759 4, 779, 5361, 906, 6235⟩), (19,⟨rootShift (F475*19) 0x47f6d77361db712fdaf028ccaa46b 1761 4, 1319, 9059, 1084, 7445⟩), (5,⟨rootShift (F475*5) 0x46245d65ebf87895807afd19da78f 1760 4, 198, 10183, 7, 360⟩), (95,⟨rootShift (F475*95) 0x405de3f59b4a3f7ac727def590a13 1762 4, 4435, 7009, 3079, 4866⟩)]
private theorem check475 : (certs475.all fun (r,w) => w.check (F475*r) S475) = true := by decide +kernel
private theorem sBound475 : T475 < (S475+1)^2 := by decide +kernel
private theorem matches475 : (certs475.map Prod.fst) = cores (exps475.map Prod.fst) := by decide +kernel
private theorem T_eq_475 : divProd 475 = T475 := by decide +kernel
private theorem fact_475_checked : F475*T475 = factorial 475 := by
  change F475*T475 = factFrom 1 0 (400+75)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_475 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 475) : factorial 475/Q+1 ≠ y^2 := by
  rw [T_eq_475] at hd
  exact exclude exps475 certs475 fact_475_checked (by decide +kernel) (by decide +kernel)
    sBound475 matches475 check475 hQ hd
private noncomputable def F476 : Nat := 0xc40744abbd3dbf23ccbae16f7677f8a63d57585b83e56ba4cd7e06d282deeaa2ac0eae4224d258deda137058f455e1307df1ef55f5d5a4c083cb32e69599eb5ac9751a3745c0ccc0b40a212fee44ae48fa4a48559185bdd7ef2a6dff12f061cfef18986253d1eb8bcb45a1f7be55d9b3f3aeda78a5a5ddb5c5a44060b0a71f3e8eb285cc4a8d58960a57e2942b1e83c049f0768103474ac5871ebd0d136f53b3f874092b9d1b470e9aa15fdfd345e2fbb6a6ddc04fbc55b041ee420592134ebd96dd52028e69729770f8c1a9859cbec1890cedfefe47f55c0fd4321c0c24618cfc233bcac4d2c7e1f95524796df45b6869d6f900ed6d7372f43a88eb47affefb76dede584608044319729762ef487c04f802081b752ee5641ab85668e596f8af977965a434e65cc624d839dbdff0cc2f996d2c38e73f9854a89c605672872cd3d114512cec814dd146bd60dcb402bb26524bf0d92855c520732af351a320a2c5bfab8f602c94ca263b5209837ebeb02c2469c7f3046a2554a387be614000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T476 : Nat := 11631660463230976
private noncomputable def S476 : Nat := 107850176
private noncomputable def exps476 : List (Nat × Nat) := [(2, 12), (7, 6), (17, 6)]
private noncomputable def certs476 : List (Nat × Gap) := [(1,⟨rootShift (F476*1) 0x492337249277c6efa175a310119a3 1750 4, 33841697, 75035895, 30481393, 67585222⟩), (17,⟨rootShift (F476*17) 0x46f42fdf4670a304fb56d41adf82a 1752 4, 58299829, 74977173, 47757328, 61418867⟩), (7,⟨rootShift (F476*7) 0x6e92d749c72bebceff4d50158ba45 1752 4, 8429960, 39328563, 15867587, 74027563⟩), (119,⟨rootShift (F476*119) 0x6b45ab625863ea03743f58bc055d4 1754 4, 2082666, 5423627, 39627275, 103196364⟩), (2,⟨rootShift (F476*2) 0x676ea009fdbeed76bc14448acb4ed 1751 4, 71956855, 97303899, 31954094, 43210031⟩), (34,⟨rootShift (F476*34) 0x64580a239b44b9158b05819f8201b 1753 4, 13719519, 21684274, 63670846, 100634437⟩), (14,⟨rootShift (F476*14) 0x4e2ff58e5c81f852637ea7b847e3b 1752 4, 7484095, 55794261, 12077556, 90038717⟩), (238,⟨rootShift (F476*238) 0x4bda552c1f4b78be7fe7f28edde72 1754 4, 33513035, 45756153, 48702812, 66495121⟩)]
private theorem check476 : (certs476.all fun (r,w) => w.check (F476*r) S476) = true := by decide +kernel
private theorem sBound476 : T476 < (S476+1)^2 := by decide +kernel
private theorem matches476 : (certs476.map Prod.fst) = cores (exps476.map Prod.fst) := by decide +kernel
private theorem T_eq_476 : divProd 476 = T476 := by decide +kernel
private theorem fact_476_checked : F476*T476 = factorial 476 := by
  change F476*T476 = factFrom 1 0 (400+76)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_476 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 476) : factorial 476/Q+1 ≠ y^2 := by
  rw [T_eq_476] at hd
  exact exclude exps476 certs476 fact_476_checked (by decide +kernel) (by decide +kernel)
    sBound476 matches476 check476 hQ hd
private noncomputable def F477 : Nat := 0x91d43d98582ed609b27836ae52f5ab8b7aebbf4addf2f700c5c40ee8447579366f01ee1a64404f4cae030d62eac7c5b07b064ed8ba2861c34a038800938075dcc82e1f053aac6a1f73b23ad191c3c13be4beb101bbf0267b717d6a6938d18688591f47a856b72525c3fb950d53e4c697919b75ba01a53b81f7ed341e2f79b7b77fcda42b41ee418ccadd731c53923b678ffc267e629cc1d10e45e0e9cedc90de0cc9e183459880e4fa4b5dcfa04952480d9d3a65395a4e072bdb82fdd30b6f5695c737eb1c7cd3609c1227e1f99cb9f4b49f862f90e1ca977ba49fe07002024646344abd135f7a5f314abc1998c3cd18fa8ca54af176b7c3c55e1b837a8dbca838177263b62aaca625d53cb1b4a7800f7eb86b924c87687e813336a25ca068953394feafb34613388ac2986179af89f881f0c8e539401d9d1da09381b5984925491ac52ddc931b273300d1d8915697aa2f1632ec646c0f449e6115fa6daaacaa2f89c29d7fc07898bcd4244a27d562947430d0445753cf77aa7cb8c3f601034000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T477 : Nat := 108531333
private noncomputable def S477 : Nat := 10417
private noncomputable def exps477 : List (Nat × Nat) := [(3, 6), (53, 3)]
private noncomputable def certs477 : List (Nat × Gap) := [(1,⟨rootShift (F477*1) 0xa997ce719b61fcc201baba9b0baf1 1768 4, 3634, 9791, 1485, 4001⟩), (53,⟨rootShift (F477*53) 0xba5cf50d4d1cf2a3ad2012ed7451d 1771 4, 40, 671, 591, 9914⟩), (3,⟨rootShift (F477*3) 0xc3d4414adbd562fa49fdd1f46055a 1769 4, 5361, 8756, 2975, 4859⟩), (159,⟨rootShift (F477*159) 0xd7318f00a98b4987ad7844dea3048 1772 4, 367, 6143, 302, 5055⟩)]
private theorem check477 : (certs477.all fun (r,w) => w.check (F477*r) S477) = true := by decide +kernel
private theorem sBound477 : T477 < (S477+1)^2 := by decide +kernel
private theorem matches477 : (certs477.map Prod.fst) = cores (exps477.map Prod.fst) := by decide +kernel
private theorem T_eq_477 : divProd 477 = T477 := by decide +kernel
private theorem fact_477_checked : F477*T477 = factorial 477 := by
  change F477*T477 = factFrom 1 0 (400+77)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_477 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 477) : factorial 477/Q+1 ≠ y^2 := by
  rw [T_eq_477] at hd
  exact exclude exps477 certs477 fact_477_checked (by decide +kernel) (by decide +kernel)
    sBound477 matches477 check477 hQ hd
private noncomputable def F478 : Nat := 0x1f93b8e5c2d65b9ce113f6d4300507c5ddf4640e5e21ee8a5e1d455a2e4d77803181de75e1f688a7b0e7a2953a6141655cd36bed23b75d2a6e22411e4af948925afc8d5ca2ad0fe9ab0579d19f4b7c5d8beda98c95aed9a9ebcfda7b892856e73cbf99a000f324cc8056c976f6f519f7562339878bbf8cf2c5c8b82a1ed2aa6f4e91530874dbc24957c457c51b7ac9293e41ccce840b37483f251a14853f62103b1e0ecf8b4c5e5e8b10be0667d4af14b58c5c18fe4155c5fa3269becca836ad6d4540371c5b965be50b381a4a08a1bee9c992295e8b6bf44b535c21c706849615761cd0364f29089addd81524ff8a1a2052cb59bcb7bc45fee45c34d114616ebb6a83d421d110a1157929e7da9b2ba983d1bd25b14da0929fbb2eb4b724fd4d767fcdd6dbc4e65ebc34faa8c4e0181c6d7bcf11efe8668def0ce2db6ebdf8dd5db02f767053e62297f0622cd9014240e8b9e4ec66a9260daf789d1d0a7e90d83c0034b981e96f4388fcb7fb4f6abeff6201a5f78696b57d636b7da4b426f4bfd29e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T478 : Nat := 228484
private noncomputable def S478 : Nat := 478
private noncomputable def exps478 : List (Nat × Nat) := [(2, 2), (239, 2)]
private noncomputable def certs478 : List (Nat × Gap) := [(1,⟨rootShift (F478*1) 0xb63a46874eb69248ed39b2fde4037 1777 4, 104, 237, 165, 376⟩), (239,⟨rootShift (F478*239) 0x17931c66bdc3c9f8bf4f235ff8e007 1781 4, 49, 396, 37, 299⟩), (2,⟨rootShift (F478*2) 0x80dab9e5152fc9a3924a8c476f40e 1777 4, 35, 239, 64, 437⟩), (478,⟨rootShift (F478*478) 0x10ab77c6830d24e8e4bac61ee6724c 1781 4, 70, 229, 129, 422⟩)]
private theorem check478 : (certs478.all fun (r,w) => w.check (F478*r) S478) = true := by decide +kernel
private theorem sBound478 : T478 < (S478+1)^2 := by decide +kernel
private theorem matches478 : (certs478.map Prod.fst) = cores (exps478.map Prod.fst) := by decide +kernel
private theorem T_eq_478 : divProd 478 = T478 := by decide +kernel
private theorem fact_478_checked : F478*T478 = factorial 478 := by
  change F478*T478 = factFrom 1 0 (400+78)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_478 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 478) : factorial 478/Q+1 ≠ y^2 := by
  rw [T_eq_478] at hd
  exact exclude exps478 certs478 fact_478_checked (by decide +kernel) (by decide +kernel)
    sBound478 matches478 check478 hQ hd
theorem band_469_479 {n Q y : Nat} (lo : 469 ≤ n) (hi : n < 479) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn469 : n=469
  · subst n; exact exclude_469 hQ hd
  by_cases hn470 : n=470
  · subst n; exact exclude_470 hQ hd
  by_cases hn471 : n=471
  · subst n; exact exclude_471 hQ hd
  by_cases hn472 : n=472
  · subst n; exact exclude_472 hQ hd
  by_cases hn473 : n=473
  · subst n; exact exclude_473 hQ hd
  by_cases hn474 : n=474
  · subst n; exact exclude_474 hQ hd
  by_cases hn475 : n=475
  · subst n; exact exclude_475 hQ hd
  by_cases hn476 : n=476
  · subst n; exact exclude_476 hQ hd
  by_cases hn477 : n=477
  · subst n; exact exclude_477 hQ hd
  by_cases hn478 : n=478
  · subst n; exact exclude_478 hQ hd
  omega

private noncomputable def F479 : Nat := 0x6e17006be95b5dbddd259e569cba49ad7365fea5a766c4a91f4684bdfbd5cc544a9a0a19741f8746c2de51efcc5cfa02e7b48911eeb9532be1a0248f20db4167607ee6c7aa96e4ae646343493721284213cc4151460a6c944d45d473199b479a86e6ee14b9cfb19788a092ba65d55cdb33ab269df4d37de296555d31b91dee7bb726e0404789fa47bba163100d62003b6e315f8d2e932a683d45d600f2dd8e5f1e5b371acc61ec32154e0ac04d169bb66f42ad4692cec08e0ddcaa73577ba5407a29a3752339bf21b9753144878440089d0ae53782c28c0ae06d4c0132e55557502a9d4c5897d3cb240cd74d17d178f63e19273d87d582c0f83b1f0793bed200121fc6431f35e5bdd9e1407d794164252ab6c734dd39e785b02a9341c35351ac84d66b1ec88b6438e0a1a4b54d02578f7c23d959452d792b6e2029198f030917a496343928764123333fee06e3404780545fb981bf9a4fcf4e76bda2338a69f4208fa7d190505c0cb023335e864ce48c552c47240c9686167b11cd36aca4a0e294c72178000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T479 : Nat := 479
private noncomputable def S479 : Nat := 21
private noncomputable def exps479 : List (Nat × Nat) := [(479, 1)]
private noncomputable def certs479 : List (Nat × Gap) := [(1,⟨rootShift (F479*1) 0x18660fdeb3c709f2330af055686fdd 1786 4, 3, 4, 16, 21⟩), (479,⟨rootShift (F479*479) 0x11d63cda7e32089a97336ba0273c28 1790 4, 1, 6, 3, 17⟩)]
private theorem check479 : (certs479.all fun (r,w) => w.check (F479*r) S479) = true := by decide +kernel
private theorem sBound479 : T479 < (S479+1)^2 := by decide +kernel
private theorem matches479 : (certs479.map Prod.fst) = cores (exps479.map Prod.fst) := by decide +kernel
private theorem T_eq_479 : divProd 479 = T479 := by decide +kernel
private theorem fact_479_checked : F479*T479 = factorial 479 := by
  change F479*T479 = factFrom 1 0 (400+79)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_479 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 479) : factorial 479/Q+1 ≠ y^2 := by
  rw [T_eq_479] at hd
  exact exclude exps479 certs479 fact_479_checked (by decide +kernel) (by decide +kernel)
    sBound479 matches479 check479 hQ hd
private noncomputable def F480 : Nat := 0x345e4b7b334110c625ad1331fc217b6008ed7dbef4c7c9befd5dd06f280b3259443daac88aae481776bbbbb6929f0549d1cb9b3717a8bd33f72381377716fa91dd62615ea551dcc114161621ec2f0cb8e3a1571e868dbe2f17e4d28dd4cac5cfe2f0015249fc125166eb59f6852ffea1a469e15610e80ad79b87b27b49d265ed41c07b7df0e404bbf3f33147df176dc175bf07468307827a8b40fad920bfcc604d2474e3a159f872afe78d25fb32a54708384e5ebe52ef98cf7a39c707a9454e67d5cdff86c25e05524f5a8162878897b7cc98c5d9fb65252fa50fe785b8d2e0ed9fb9b0a4ce011a24a7fa04e89534e01b40d10b5d3dc98be5a22f0e4a53280ab516ddf048b185e28585f4339d500aba9fdbb4275d9ca1c01b78ae9693e2865a1281f869811b38fa9388e7f6a5682f7565fd031cd90f1fe622c066350a0090bfc336cf8c0fcc93219ed480af290377c0da5abc17fa4b34bc9d025bedb46eddcb74b5161ea90fa7832274f9a70a6b20201465274353bbabb89ca537c9984545f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T480 : Nat := 149587343098087735296000000000000
private noncomputable def S480 : Nat := 12230590464000000
private noncomputable def exps480 : List (Nat × Nat) := [(2, 60), (3, 12), (5, 12)]
private noncomputable def certs480 : List (Nat × Gap) := [(1,⟨rootShift (F480*1) 0x236030a9e20b8f4d043090175fe9d 1741 4, 1966247590348859, 3997941393452520, 4862945100582151, 9887752492174741⟩), (5,⟨rootShift (F480*5) 0x3f4834908d04ba0c2f7f1879e8eb8 1743 4, 6215520763216397, 6227198904323496, 9754477452448629, 9772804824917539⟩), (3,⟨rootShift (F480*3) 0x28d93004ec9c33c0c2e3e42d63ba4 1742 4, 2416685183370173, 4686814484462151, 4383409827742677, 8500995004797562⟩), (15,⟨rootShift (F480*15) 0x24893162751599bd0cfd1634ea4c0 1743 4, 1998773946946326, 6686103097161973, 2047319716306789, 6848493656319996⟩), (2,⟨rootShift (F480*2) 0x32076308b8b7e517ff4d20581cf26 1742 4, 904813308155617, 3129700280749998, 2776778333663665, 9604726027032557⟩), (10,⟨rootShift (F480*10) 0x2cbf466969026edc34b6d30d5a3c5 1743 4, 7214339681872687, 11827589068388700, 1493982456059369, 2449317795508277⟩), (6,⟨rootShift (F480*6) 0x39c4b24d5e2c3963c8f795846d416 1743 4, 1619430336048133, 9159887464574418, 808590901515029, 4573584610518437⟩), (30,⟨rootShift (F480*30) 0x33ab698a0e612847eee09a73ef3fc 1744 4, 3464944770327140, 7107565121009403, 3029397239547447, 6214136035264051⟩)]
private theorem check480 : (certs480.all fun (r,w) => w.check (F480*r) S480) = true := by decide +kernel
private theorem sBound480 : T480 < (S480+1)^2 := by decide +kernel
private theorem matches480 : (certs480.map Prod.fst) = cores (exps480.map Prod.fst) := by decide +kernel
private theorem T_eq_480 : divProd 480 = T480 := by decide +kernel
private theorem fact_480_checked : F480*T480 = factorial 480 := by
  change F480*T480 = factFrom 1 0 (400+80)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_480 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 480) : factorial 480/Q+1 ≠ y^2 := by
  rw [T_eq_480] at hd
  exact exclude exps480 certs480 fact_480_checked (by decide +kernel) (by decide +kernel)
    sBound480 matches480 check480 hQ hd
private noncomputable def F481 : Nat := 0xcd8f67f8dc5f9f4482a5d79ddd30fe42deb9527f27dfc19135245675a1deb4ad17016b570b741589619d1efae54e126c46dc7904cf604affa3e44cc76422b56614f9b96cb38c4f5199c7fae8b53dd846b08ae423cbc2f70c20c870cfbaec402d3d7c7fbd2f923e3a697d40ce9a9e28a8767f1b993b5e7519503006298ccfa38cec44cc1a59ef7861597cd7e7e2b39840220b28a26d1e5d386409ea663a919514776ad984ff9ea013cd6f7556b3110005022c995cb91aee0f1937c52f510da8404f14667f607158b50ec732479be7f81899416225fc9ac28f84d8da5b62d3329365b86b07b386783c2b8ffe519c92c52fd7e01063639e093bbd66f0b0f135aa0ae8e4b5b8ce6f372736d37e565392a5c4dda8f9f2579e7b24aaab0a0b39af772bd74d91986a154db251785523f4b7003bbfcfb5f7a67db08d4d073a1d296f839aea55eef33dc78422ec6689d11e5849e5f88dbf6f67f4f46c219c1dd3a727e6f7cd4c19e23df6615d257dde40eddc14ecbfc45f50049c407d66fe4fdfc49f2b9b5d3fecff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T481 : Nat := 231361
private noncomputable def S481 : Nat := 481
private noncomputable def exps481 : List (Nat × Nat) := [(13, 2), (37, 2)]
private noncomputable def certs481 : List (Nat × Gap) := [(1,⟨rootShift (F481*1) 0x11dafde222636712a78b001a3542a8 1790 4, 319, 365, 215, 246⟩), (37,⟨rootShift (F481*37) 0x177bbb360ce9b2fbf262ad64f16b41 1793 4, 5, 18, 132, 475⟩), (13,⟨rootShift (F481*13) 0x13cf0f5d8b7baa4916d27b89aa027c 1792 4, 433, 457, 415, 438⟩), (481,⟨rootShift (F481*481) 0x341ad5886791a8a0e0748fbc87daf2 1795 4, 95, 326, 51, 175⟩)]
private theorem check481 : (certs481.all fun (r,w) => w.check (F481*r) S481) = true := by decide +kernel
private theorem sBound481 : T481 < (S481+1)^2 := by decide +kernel
private theorem matches481 : (certs481.map Prod.fst) = cores (exps481.map Prod.fst) := by decide +kernel
private theorem T_eq_481 : divProd 481 = T481 := by decide +kernel
private theorem fact_481_checked : F481*T481 = factorial 481 := by
  change F481*T481 = factFrom 1 0 (400+81)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_481 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 481) : factorial 481/Q+1 ≠ y^2 := by
  rw [T_eq_481] at hd
  exact exclude exps481 certs481 fact_481_checked (by decide +kernel) (by decide +kernel)
    sBound481 matches481 check481 hQ hd
private noncomputable def F482 : Nat := 0x1816d501ff999b94c56d53bcba10d9523e246f64924eb75a0777609396ba24eb71bf5904d85dae063c254e10d76f71c10e648d1d7363c0452ffe91536d07bb5a7bf2cf944a19bc4d08901c579a0cac660582d2701335f3e5b5e6c35a9d823b916494a1822531517c50561e81d02bc4124953c61d1f4d02b28aafc3404e3dba81133545700701e89a540d23bdaab45ca96d6cd8ebc5172eb221792cca1a03820312c6e6ee8b1e2ea5982f564df384b6672058c312c72a247b608250956ded8509c836977fe2e5299ae7d25971e8984a8e5dfaba4613026f2b2f2154813a2c7f3954589a9ba58b9b6f6e92c7c1590e5d7bd4d4c00eb406ec3d4cfbbf63b452a9099daac407d476e6f361f4fd9cd69180ce5a664fde5951ed815de5a47e6986632443de0187484d50b38116cd0384ec3fba38c8ce49fb9e1202464815ca589a2d5a9c6d67530684209d45844ffb2bd7259e1242cd0cb92f37901f56ac367119fbe8efbbca8b91edf7c612cdd13936e741e2164562c36c33bd1f0930855c2ab27aa6453f214449780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T482 : Nat := 232324
private noncomputable def S482 : Nat := 482
private noncomputable def exps482 : List (Nat × Nat) := [(2, 2), (241, 2)]
private noncomputable def certs482 : List (Nat × Gap) := [(1,⟨rootShift (F482*1) 0x3428b15133e2ff3848b1d1a540f3ef 1795 4, 113, 166, 258, 379⟩), (241,⟨rootShift (F482*241) 0x35c1f5f18300cc4a112091f76b35a0 1799 4, 351, 436, 223, 277⟩), (2,⟨rootShift (F482*2) 0x24e1c78e664899a9331fca05081e35 1795 4, 266, 337, 281, 356⟩), (482,⟨rootShift (F482*482) 0x26032cfd9ff636712912a0f3232620 1799 4, 144, 373, 61, 158⟩)]
private theorem check482 : (certs482.all fun (r,w) => w.check (F482*r) S482) = true := by decide +kernel
private theorem sBound482 : T482 < (S482+1)^2 := by decide +kernel
private theorem matches482 : (certs482.map Prod.fst) = cores (exps482.map Prod.fst) := by decide +kernel
private theorem T_eq_482 : divProd 482 = T482 := by decide +kernel
private theorem fact_482_checked : F482*T482 = factorial 482 := by
  change F482*T482 = factFrom 1 0 (400+82)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_482 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 482) : factorial 482/Q+1 ≠ y^2 := by
  rw [T_eq_482] at hd
  exact exclude exps482 certs482 fact_482_checked (by decide +kernel) (by decide +kernel)
    sBound482 matches482 check482 hQ hd
private noncomputable def F483 : Nat := 0xcb7073fdb0c0818fd733a8eaaca8b1294bca028623d54b67822def9f126381d1b0cd7efc9e8b0cdbb3446382a901950d91d241a765b438a7c7aaaf74893f86988d84162106ce60ff66a6a07b076c1d4964876154b45ba881e84f194414da5d041dc23dc300f53f97465994ae66f95bb81b1152131319f988324c0002c632f3046e03702bf7072256a188f82cb4168d1fde7ee2be5107e118ab77fa82a89900832f420b0c29696b9dfb01138a2156fb461ee0de8d99152d64b369acb251ccb4968ba942377b097b9c1269aa0c54d420ff79fa2bbf2aac21f2e4faeaf82ee327d81c3db0c49f631e1f83c672c44345b52351a73a2c45221e3a5c56bbe674bf5a804b7c5884c5aef0ed7099822994a84bf24699f97ee33b9760e0918b4c17e82dc4afdd515e7b630269ede029a9a45d0dbe1e23fcce322f80deb7e7d3949a5cd9e0ad1b699acbc1edf6bc9d2bc6025d22c1cb8b2b1a539692c874e5f431480720b06c56aa7d23c7c00feeef3ec353d3d8918cacf849b9fa3bae0e6eb3f61cb03b6b2b4c6afa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T483 : Nat := 54423757521
private noncomputable def S483 : Nat := 233289
private noncomputable def exps483 : List (Nat × Nat) := [(3, 4), (7, 4), (23, 4)]
private noncomputable def certs483 : List (Nat × Gap) := [(1,⟨rootShift (F483*1) 0x11f2c1c2a040aeeea23098796911e6 1790 4, 5373, 15593, 76601, 222304⟩), (23,⟨rootShift (F483*23) 0x1df09594cee3903857352f87908515 1793 4, 7564, 97553, 16701, 215393⟩), (7,⟨rootShift (F483*7) 0x1b229e93f242bf060ee0bf88e9ed52 1792 4, 73836, 182407, 87991, 217376⟩), (161,⟨rootShift (F483*161) 0x16a1e191ee85e5dcf544230602415b 1794 4, 493, 36313, 2993, 220456⟩), (3,⟨rootShift (F483*3) 0x14b991781329d34e33920da0f3b871 1791 4, 32723, 150545, 30337, 139568⟩), (69,⟨rootShift (F483*69) 0x11492659f15be1316ec6f21ba0815a 1793 4, 65190, 204023, 12347, 38642⟩), (21,⟨rootShift (F483*21) 0x1f5543e500657fd5392a253bf76faf 1793 4, 29818, 91843, 46905, 144473⟩), (483,⟨rootShift (F483*483) 0x3444653428d7408bc960653367dc02 1795 4, 48728, 110959, 87727, 199764⟩)]
private theorem check483 : (certs483.all fun (r,w) => w.check (F483*r) S483) = true := by decide +kernel
private theorem sBound483 : T483 < (S483+1)^2 := by decide +kernel
private theorem matches483 : (certs483.map Prod.fst) = cores (exps483.map Prod.fst) := by decide +kernel
private theorem T_eq_483 : divProd 483 = T483 := by decide +kernel
private theorem fact_483_checked : F483*T483 = factorial 483 := by
  change F483*T483 = factFrom 1 0 (400+83)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_483 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 483) : factorial 483/Q+1 ≠ y^2 := by
  rw [T_eq_483] at hd
  exact exclude exps483 certs483 fact_483_checked (by decide +kernel) (by decide +kernel)
    sBound483 matches483 check483 hQ hd
private noncomputable def F484 : Nat := 0x1156ca19d44bc9c793ad3ebc8d9b3df94857a191417f3dd4094ff91ce83eb01cdac150847b2993806c26ca62fea94df002adc32f65e55200cd1d37e0ae0e56c2ef559cb5801f30d0efba1c7569f4bfda2b8be2c720c06b40c48cea68203775f1fbf8e8978320cb2913b70946743415c199ee86e1edc7e8145129fbc424c4195e785c77e32d96073e8af9ce0976580504c23ac4e48cbb1be22c548d7ec5b6c75bc981cf033effbc5a32b9f99b52041142d878ed549329b6bdb983fd58a5529168d92d76a14edb8af3b2155a4cff097a5824ccd8aaa223761c9b3ede6267288a278b5474953e801f6cb1954aa8eaa9f2343a3de760de7ab05db2e793a40064d4c56a8b4bacfaff4c0c5086c8e50887122f7131651b1d152a57474927494e4e0342acc242030710577fb8625f9327657c142fb214e0eecb11e5a72c92d19effadf0a988537c6d4c5d4c565340b3cc7196b16434dbf8c192f8bce5e52b94696bc85df37303c2aa4f6afe511fbd34cc4b9b30a2144fd8da60a1d62e45d5e1047918d876a21dc2a3bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T484 : Nat := 1207269217792
private noncomputable def S484 : Nat := 1098758
private noncomputable def exps484 : List (Nat × Nat) := [(2, 9), (11, 9)]
private noncomputable def certs484 : List (Nat × Gap) := [(1,⟨rootShift (F484*1) 0x1ebd53f49553344d594287b039a8aa 1793 4, 476851, 677927, 373883, 531540⟩), (11,⟨rootShift (F484*11) 0x1289622020c7f30a07c9886a1ec3bd 1794 4, 58295, 449046, 91301, 703291⟩), (2,⟨rootShift (F484*2) 0x15bc748531cfe7a8c80b6bbfa188b1 1793 4, 4490, 14297, 342353, 1090116⟩), (22,⟨rootShift (F484*22) 0x346df889ad22a1573a59d5408a0547 1795 4, 710303, 915080, 630378, 812113⟩)]
private theorem check484 : (certs484.all fun (r,w) => w.check (F484*r) S484) = true := by decide +kernel
private theorem sBound484 : T484 < (S484+1)^2 := by decide +kernel
private theorem matches484 : (certs484.map Prod.fst) = cores (exps484.map Prod.fst) := by decide +kernel
private theorem T_eq_484 : divProd 484 = T484 := by decide +kernel
private theorem fact_484_checked : F484*T484 = factorial 484 := by
  change F484*T484 = factFrom 1 0 (400+84)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_484 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 484) : factorial 484/Q+1 ≠ y^2 := by
  rw [T_eq_484] at hd
  exact exclude exps484 certs484 fact_484_checked (by decide +kernel) (by decide +kernel)
    sBound484 matches484 check484 hQ hd
private noncomputable def F485 : Nat := 0xa0c91ba093d661d2b90f074e9f831c5ca8f4f4b15da2308a9e0d0379e0a10fc6a6d1e122e7e3299d23fc10ac7365fa6ba39d0038547ffb0872b3eb284e363d8ff8e598dfc897994ec045547708201bcf3ef62dfb414fef82bf5d71d46de403535048440df9c766fa65e651462b39b2c3739a69fa0264dc0d944ca1bf32dee001d68697275079016e11dfffda081e0df778717d766ad422408d046e4a95618029ce50c0adddc55c0bab6efe191e569bbd7945aa06c7c23502fcdbc83526e04e440e7089881b26533aa39810a2db9ea706f8d06016f59b490bdae63ed6d5bc5f4a0c7656d8f15c773203bc6bd4a5550c75c3eb438bd27978ea1f4b4ef1d0e3bfc4af0815d508dbc93ac96618c230be2d9378541372de470849c3199d43bcb3518636a113dff335b91aee83cd9b4b0ee00404feff6b0d9752eda5cd47381139a8174026aec5caa13f9f5aa0abb484640bfa4896769e619b2f88f72ec57a3669b1782f8dda15f47b3d44a433437af0334049c0c8c457b98b707bc28d901426c163607bcdeed0e62cc420800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T485 : Nat := 235225
private noncomputable def S485 : Nat := 485
private noncomputable def exps485 : List (Nat × Nat) := [(5, 2), (97, 2)]
private noncomputable def certs485 : List (Nat × Gap) := [(1,⟨rootShift (F485*1) 0x2860ce6e032a253d77188ae1d47185 1808 4, 21, 163, 46, 357⟩), (97,⟨rootShift (F485*97) 0x4198b2dfb1204c1c54c8880acf3aeb 1811 4, 201, 350, 143, 249⟩), (5,⟨rootShift (F485*5) 0x241d854b6a38921861a21a1bcd201e 1809 4, 116, 363, 147, 460⟩), (485,⟨rootShift (F485*485) 0x7557b154dd86599f41fccb2e9d9659 1813 4, 22, 243, 23, 254⟩)]
private theorem check485 : (certs485.all fun (r,w) => w.check (F485*r) S485) = true := by decide +kernel
private theorem sBound485 : T485 < (S485+1)^2 := by decide +kernel
private theorem matches485 : (certs485.map Prod.fst) = cores (exps485.map Prod.fst) := by decide +kernel
private theorem T_eq_485 : divProd 485 = T485 := by decide +kernel
private theorem fact_485_checked : F485*T485 = factorial 485 := by
  change F485*T485 = factFrom 1 0 (400+85)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_485 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 485) : factorial 485/Q+1 ≠ y^2 := by
  rw [T_eq_485] at hd
  exact exclude exps485 certs485 fact_485_checked (by decide +kernel) (by decide +kernel)
    sBound485 matches485 check485 hQ hd
private noncomputable def F486 : Nat := 0x1767227a9a9ed024e2101114a7c0bfd1072066f4de5a0b554d0804f9748c43bb5bbcd252974f6d698f2a9b2c70d33d7387944bbe8f4638b3e83286e4410ea01b8924a8bb306cfd74f1a455d84c4787007294b219aec46d2db127d27b8c8a02b45a00b843c25d2eb795064ad7081f573679d3aea9f229fbbc3b5ade5065ff97c731f4e462f99716665350c982d5200e6dcc44b0995f3ee11a3ae51537c1b758966e959a06392bf89cfd440a4231053934a8dfe1ec47233b7eba742917cc7e28767bbb4fb7626d1c59ef00144be0deaf3744d6aee25cfcfb46c6c50d68a019bc2aeba709f99f172f1af4092e79066197ac98e7944efca750922d73cb40323f9e5c3e4bfb138038a475ed4b04589f5f4d24efbbfa87e3e31ff3a99fe32a228da8d70983fdc9bf4b5985b219a9e839403b4e53474e06181768161c2d528563d1076dd8592ff8f92a9c2360590b885ea8afb9cb4e6ddbd3513b36723671268d86f20749bc65b53049b7d142087928d53bef7157fd78b8dff335e03ac8a0be5420fe68ce30d6fe644c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T486 : Nat := 13177032454057536
private noncomputable def S486 : Nat := 114791256
private noncomputable def exps486 : List (Nat × Nat) := [(2, 6), (3, 30)]
private noncomputable def certs486 : List (Nat × Gap) := [(1,⟨rootShift (F486*1) 0x34eb11e559ff6c1b6a92fa105f5c5c 1795 4, 15759863, 56952256, 24064189, 86962041⟩), (3,⟨rootShift (F486*3) 0x3d1acf14f92ba9a22bbc4f433a855b 1796 4, 17147279, 36952441, 43744273, 94269048⟩), (2,⟨rootShift (F486*2) 0x256b399950aee1943c681e413127dc 1795 4, 12581389, 111164758, 652908, 5768867⟩), (6,⟨rootShift (F486*6) 0x2b3522e1eb0c15f96fcb5ac3318eaa 1796 4, 98765907, 100023611, 25100690, 25420327⟩)]
private theorem check486 : (certs486.all fun (r,w) => w.check (F486*r) S486) = true := by decide +kernel
private theorem sBound486 : T486 < (S486+1)^2 := by decide +kernel
private theorem matches486 : (certs486.map Prod.fst) = cores (exps486.map Prod.fst) := by decide +kernel
private theorem T_eq_486 : divProd 486 = T486 := by decide +kernel
private theorem fact_486_checked : F486*T486 = factorial 486 := by
  change F486*T486 = factFrom 1 0 (400+86)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_486 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 486) : factorial 486/Q+1 ≠ y^2 := by
  rw [T_eq_486] at hd
  exact exclude exps486 certs486 fact_486_checked (by decide +kernel) (by decide +kernel)
    sBound486 matches486 check486 hQ hd
private noncomputable def F487 : Nat := 0x4479651587047a509dbe98c2fc5dff026c2a8803a7ed519da32ce826315dab518f05699ee0607239f40728cb53a2b43b93732b7fbb2c55adab0c660ffbcbf44adc731d7d4e27b3f6c0f6355e7deb1232d098e9d1b4d5d3d1769593f0835d83fddea092995e8338c8eaa117811819c89c64bdba95ae5ec3cd716c922d833eff1a3d16545d3410efdf9a8fe664a89114619f4c6a691554698b84f8c8b83495153d70e31dcd9907ce2684eabf7f8122c6a45cf22a9b13ac1ae2aa5a5f87496f495c838d56a92669ff44f3138fff7c494d0c9ef2297084e0d164416d82be2222f0b72d4f1f789de3bf543cf8d111bb9db1651a05f9abaada6ff0f8e43a0d408a86daaecab08ed2b624af35c36c31637ea47e64d4221528c94c66ad674c7596ec7b941e54e95aad21271acc9c04ccde3896ac0cecae3771ec1cf2a296759aea5970e112d2eaca37bc2c3fb28ac5473e2e629f1a3e479ad93b39e36d76ff932cccdaa853019810bcf3e640dc7f62084d1d46bcc8c7d235769401555d9688505c7f3340301b79352a3131fe93486bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T487 : Nat := 487
private noncomputable def S487 : Nat := 22
private noncomputable def exps487 : List (Nat × Nat) := [(487, 1)]
private noncomputable def certs487 : List (Nat × Gap) := [(1,⟨rootShift (F487*1) 0x7bbf5cf8c1bdea846ace425b5eaa54 1822 4, 1, 3, 7, 20⟩), (487,⟨rootShift (F487*487) 0x59b876abe9f24ed9186826a8c3a873 1826 4, 6, 7, 19, 22⟩)]
private theorem check487 : (certs487.all fun (r,w) => w.check (F487*r) S487) = true := by decide +kernel
private theorem sBound487 : T487 < (S487+1)^2 := by decide +kernel
private theorem matches487 : (certs487.map Prod.fst) = cores (exps487.map Prod.fst) := by decide +kernel
private theorem T_eq_487 : divProd 487 = T487 := by decide +kernel
private theorem fact_487_checked : F487*T487 = factorial 487 := by
  change F487*T487 = factFrom 1 0 (400+87)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_487 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 487) : factorial 487/Q+1 ≠ y^2 := by
  rw [T_eq_487] at hd
  exact exclude exps487 certs487 fact_487_checked (by decide +kernel) (by decide +kernel)
    sBound487 matches487 check487 hQ hd
private noncomputable def F488 : Nat := 0x12ce1d2021944264ce9c7ef8615c1268ddfd82043dafcfb19324cdc059daa289ea3a460a40173d28f19e129d028ee98e324de7a1b8241cf507031cea344ff8de6d0621fa72d44c8608b6325f091b3993228d0db8aae6ee1fdb864b5088f83f4a4f461b85d1cfea79a32f665f705f16d589970d781c029ff13695d71ac514a10a4ddbc12fb6f9fbad5af3eff0b6a9f8df7acb22c175a05abce2e2a4f0149822921ac9525fa10fa2d1ae99a4bad458553d5ebabcb9bfb5597b10f70ce5613ada3fce4db72413022fef01c7a53653feb962d27d4de9d72a3b37ad2ccc90784d0f1c2b77d5df2bba596443b80f6136fbf8704394d6fc04ca2a86275fd7ad3f0de78772b23cb19e9c5263441741ffd6766326cf2353facc77878ccc9f74dc9cdaae1d3af25aa7f729d168063ba1d7ff2d7755bcf9bc9aa226982c1f8e17c6136daad0e63741817af5f450efdd70f3b59e1150aa08470378e35f10a0e92ab5714ffbca347a90ccbd79e4d2fc75701fad0e1a347e4ec7d99565450e366c86d9b8d2052ad3d646b2b5954fb1c739c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T488 : Nat := 56712564736
private noncomputable def S488 : Nat := 238144
private noncomputable def exps488 : List (Nat × Nat) := [(2, 12), (61, 4)]
private noncomputable def certs488 : List (Nat × Gap) := [(1,⟨rootShift (F488*1) 0x761160a5ac3c19495896f6bd7ae92b 1813 4, 83170, 172131, 79321, 164165⟩), (61,⟨rootShift (F488*61) 0x78efb44ae4f4e70c8ee023c4191f1f 1816 4, 9985, 237402, 58, 1379⟩), (2,⟨rootShift (F488*2) 0x537c91c51cce2abe64f015862d86c9 1813 4, 138944, 163399, 133751, 157292⟩), (122,⟨rootShift (F488*122) 0x5583d11bdafaf326eb4344d8da7c8e 1816 4, 26299, 193195, 7417, 54486⟩)]
private theorem check488 : (certs488.all fun (r,w) => w.check (F488*r) S488) = true := by decide +kernel
private theorem sBound488 : T488 < (S488+1)^2 := by decide +kernel
private theorem matches488 : (certs488.map Prod.fst) = cores (exps488.map Prod.fst) := by decide +kernel
private theorem T_eq_488 : divProd 488 = T488 := by decide +kernel
private theorem fact_488_checked : F488*T488 = factorial 488 := by
  change F488*T488 = factFrom 1 0 (400+88)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_488 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 488) : factorial 488/Q+1 ≠ y^2 := by
  rw [T_eq_488] at hd
  exact exclude exps488 certs488 fact_488_checked (by decide +kernel) (by decide +kernel)
    sBound488 matches488 check488 hQ hd
theorem band_479_489 {n Q y : Nat} (lo : 479 ≤ n) (hi : n < 489) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn479 : n=479
  · subst n; exact exclude_479 hQ hd
  by_cases hn480 : n=480
  · subst n; exact exclude_480 hQ hd
  by_cases hn481 : n=481
  · subst n; exact exclude_481 hQ hd
  by_cases hn482 : n=482
  · subst n; exact exclude_482 hQ hd
  by_cases hn483 : n=483
  · subst n; exact exclude_483 hQ hd
  by_cases hn484 : n=484
  · subst n; exact exclude_484 hQ hd
  by_cases hn485 : n=485
  · subst n; exact exclude_485 hQ hd
  by_cases hn486 : n=486
  · subst n; exact exclude_486 hQ hd
  by_cases hn487 : n=487
  · subst n; exact exclude_487 hQ hd
  by_cases hn488 : n=488
  · subst n; exact exclude_488 hQ hd
  omega

theorem band_369_489 {n Q y : Nat} (lo : 369 ≤ n) (hi : n < 489) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop379 : n<379
  · exact band_369_379 (by omega) stop379 hQ hd
  by_cases stop389 : n<389
  · exact band_379_389 (by omega) stop389 hQ hd
  by_cases stop399 : n<399
  · exact band_389_399 (by omega) stop399 hQ hd
  by_cases stop409 : n<409
  · exact band_399_409 (by omega) stop409 hQ hd
  by_cases stop419 : n<419
  · exact band_409_419 (by omega) stop419 hQ hd
  by_cases stop429 : n<429
  · exact band_419_429 (by omega) stop429 hQ hd
  by_cases stop439 : n<439
  · exact band_429_439 (by omega) stop439 hQ hd
  by_cases stop449 : n<449
  · exact band_439_449 (by omega) stop449 hQ hd
  by_cases stop459 : n<459
  · exact band_449_459 (by omega) stop459 hQ hd
  by_cases stop469 : n<469
  · exact band_459_469 (by omega) stop469 hQ hd
  by_cases stop479 : n<479
  · exact band_469_479 (by omega) stop479 hQ hd
  exact band_479_489 (by omega) hi hQ hd
end KihelFarey
