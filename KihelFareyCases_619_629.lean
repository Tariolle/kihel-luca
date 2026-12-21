module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F619 : Nat := 0x11a24f9cc9b3ac68eff68cf0018720b7ec1fe88b46d78d3d1dd1205060f880cd2033d7f5bc03a102020486660ead1f729448ed3a8707bb3d33afffb54fb9e1f80ec5fe443726a53dc8226b963dd3566ac767f98835ec87bf8b3269484fa4b382ea16896916eae73e0a044ab8a2ba3621b4c0bb2b94a1f6468a671bee960ba1d1fe49cafdc9d98cbee606f5d940baa55bc62acfdc17f7863baa72735b708d8fa6187d9125e8c60b8e435b69158d01a3e1a1cec08cec7c1cd9c40782a7c83d516105bf7e182175d08133011740d836ef966f09b257fee5914dda42258109794ac3d3964ebfc8687d516da41de27a715558d7599b3db155e5ec1be1350291ec0b68d87ba95cc24c3eacca0555cc438d0c0833b6b5063b1569a62246914728f36cec334136ff5e62fb6fe3913a7e5c5c3eb1032ea7f77f759e6fb0d2282e484806e4b90dea7fcd01c24ed828278c7a0bfa6af6369f7168ae189aa074562267ce7fdb82a76404a40330d6d4aa302709ba892f2adead19d75caba58fbf6383414521b98dd971f851b8a7ad71a8ae7223f6a6861599cc4d9667d994ad90557c6d8ddb944b052c952543dba1c7194657431e0b84124b5fb7ba6ce848f22302d75e64c17d76743ebfbcc2fb7bd548428a762fa3cc37da22325f7dc74001c6119c055aa5dca5e55d9914af4a8999808c8e9472ce57397512b32efec4a51c8d3b52fd2a978ef3f45cfa53dfd295512e71dbf93c829d22e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T619 : Nat := 619
private def S619 : Nat := 24
private def exps619 : List (Nat × Nat) := [(619, 1)]
private def certs619 : List (Nat × Gap) := [(1,⟨rootFrom (F619*1) (2254476064 <<< 2391) 16, 11, 19, 7, 12⟩), (619,⟨rootFrom (F619*619) (3505669502 <<< 2395) 16, 4, 13, 5, 16⟩)]
private theorem check619 : (certs619.all fun (r,w) => w.check (F619*r) S619) = true := by decide +kernel
private theorem sBound619 : T619 < (S619+1)^2 := by decide +kernel
private theorem matches619 : (certs619.map Prod.fst) = cores (exps619.map Prod.fst) := by decide +kernel
private theorem T_eq_619 : divProd 619 = T619 := by decide +kernel
private theorem fact_619_checked : F619*T619 = factorial 619 := by
  change F619*T619 = factFrom 1 0 (600+19)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_619 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 619) : factorial 619/Q+1 ≠ y^2 := by
  rw [T_eq_619] at hd
  exact exclude exps619 certs619 fact_619_checked (by decide +kernel) (by decide +kernel)
    sBound619 matches619 check619 hQ hd
#print axioms exclude_619
private def F620 : Nat := 0x8300f1fc4a0714b98d39bedfa1769dbeb2d030f1fbbff8680d2094595764807f6acac8a0fc89c751383102bacbe14edefafaf2cb18251c1dc5ee8e12ba6602c3fae142e8e110c402eae5fd8215fbd3f3f60560e24358884b969e72795e433cc955a4f9dbafb26e54aedf590e0d125188f02a1bd3c3220eac222303d195053a0b5cba21576907eaef9806de4ac4db0bd0b8d6fa641ecfd233c7dcd180aa8100105885cf74e01d7e2bdfc7c7d8f25fe1d461c79bed7bfd9baaab38452f989043348be7477d5832df6e5314259ea3296d033548d44b45509f387d7cc5364f03ee4b6cd78acc4b835a999625bea3ed3f82ba85c9c8a1da7df919037444b7fe1517d9e35576f408a37c826f7ed193a7f4b891f2ebe13df51a04da7bf8dd763ec993022bc5c7fdd2c2159bf01a17302d00b34d0b6b3faac97ca079fe58b094620576fbcdf04397828e4a9a4cd05f5a0f71cc29bacc7db9b8443ebd7ec70e17b08b85ce8390d37421f4e916380fe15fe2f505406e348fb6deab3a1466c3e3c56c98ea91ea3a922d6192b6a7a6f35dfc3427c194fa71ea049bf7803f2442ac4c612aa1e0cf7e6014520f8f10d07540f99e367b90a031193f26c23b42c82af72ff74445e313f334a6b9b5b2a7984019736c3c9be07f52b77ff1b01ee140aacddc21cc1de738a5c42ac2064e4376146784ac2dc899cb1ee72111ffbecfe7a27b680f999f764558fdf37c33ba5dce46557da4b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T620 : Nat := 56800235584000000
private def S620 : Nat := 238328000
private def exps620 : List (Nat × Nat) := [(2, 12), (5, 6), (31, 6)]
private def certs620 : List (Nat × Gap) := [(1,⟨rootFrom (F620*1) (3072427524 <<< 2372) 16, 218113261, 218190863, 90039668, 90071703⟩), (31,⟨rootFrom (F620*31) (4276638118 <<< 2374) 16, 28497064, 207855951, 12204431, 89018420⟩), (5,⟨rootFrom (F620*5) (3435078399 <<< 2373) 16, 112061337, 197350000, 76392913, 134534727⟩), (155,⟨rootFrom (F620*155) (2390713387 <<< 2376) 16, 42043301, 235134888, 1044940, 5844019⟩), (2,⟨rootFrom (F620*2) (2172534337 <<< 2373) 16, 85783826, 213166325, 90658501, 225279524⟩), (62,⟨rootFrom (F620*62) (3024039814 <<< 2375) 16, 40659996, 204286003, 15141619, 76075286⟩), (10,⟨rootFrom (F620*10) (2428967230 <<< 2374) 16, 11760833, 14238319, 193623222, 234411049⟩), (310,⟨rootFrom (F620*310) (3380979296 <<< 2376) 16, 182184292, 230756825, 31525297, 39930322⟩)]
private theorem check620 : (certs620.all fun (r,w) => w.check (F620*r) S620) = true := by decide +kernel
private theorem sBound620 : T620 < (S620+1)^2 := by decide +kernel
private theorem matches620 : (certs620.map Prod.fst) = cores (exps620.map Prod.fst) := by decide +kernel
private theorem T_eq_620 : divProd 620 = T620 := by decide +kernel
private theorem fact_620_checked : F620*T620 = factorial 620 := by
  change F620*T620 = factFrom 1 0 (600+20)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_620 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 620) : factorial 620/Q+1 ≠ y^2 := by
  rw [T_eq_620] at hd
  exact exclude exps620 certs620 fact_620_checked (by decide +kernel) (by decide +kernel)
    sBound620 matches620 check620 hQ hd
#print axioms exclude_620
private def F621 : Nat := 0x73bfdcf9c7614c33c24efe8a3d04c6124ba501bac1e0c8b9c91a386685380fd0e125ce40afe2e957918b42a5c08aa901b57b731e18e5683832ceb399e399c26d70c88f601d020f10d47a059c1ddc30eeb039102d5093f04a5eeb509a850255317047da771d01b77fce59d38cfd066e48b8467175a9e78a68cdcdffe181d184b354eadc15d00a4b314e345035b38a7e82b35f157a61381f84b8a83485f28e5c8c37e990eaba40b16b73fef707942839c8b0fda803a3882a7118da1e392f9c6737f59a5987b04791971f660644dd75fe024d1548cf3214b730e7693ab34e0f5820f83bfff4ae271b558dd0598dc4c55e8e948f38253e383bbfc0515a1ebe61e65bd585be92ff95f706747a4765dd136733dbda95f7a44e65db55d2fd985003a254e9cb0819619ab9c151274827e5d67d95d7fc14c61a5b6278873b6b851c6f3547290841841e784ad8f105c29ec6333a55930b1fe659d91762ab52acc958e0a02d9f8c58bc795f271b0b44b001a82dae0c2422beeec6868ad996eaa736409c6273bb111dd511650c016201728035417c04ec7fac74e8436cd2f9c72e593cb57c3e7a2842a5ed2f162bb03083c3ecb0972808ee96f4473f80fa948ca0ccefb70a4882b85ac50928d4ed03a6b2d5ac8d680b1ab3f0aec1f251b2911ecbbdf7aa9b17eec2e4db9a7258068383d07d03fb00146e65ef65828fb1823c5a59a03aa0eb00e44faa5fdac867a03318fa1f37bd6998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T621 : Nat := 148718980881
private def S621 : Nat := 385641
private def exps621 : List (Nat × Nat) := [(3, 12), (23, 4)]
private def certs621 : List (Nat × Gap) := [(1,⟨rootFrom (F621*1) (2888014543 <<< 2386) 16, 35587, 102345, 104013, 299132⟩), (23,⟨rootFrom (F621*23) (3462607797 <<< 2388) 16, 303404, 371417, 19945, 24416⟩), (3,⟨rootFrom (F621*3) (2501093961 <<< 2387) 16, 210451, 243678, 257802, 298505⟩), (69,⟨rootFrom (F621*69) (2998706315 <<< 2389) 16, 45531, 218617, 60619, 291062⟩)]
private theorem check621 : (certs621.all fun (r,w) => w.check (F621*r) S621) = true := by decide +kernel
private theorem sBound621 : T621 < (S621+1)^2 := by decide +kernel
private theorem matches621 : (certs621.map Prod.fst) = cores (exps621.map Prod.fst) := by decide +kernel
private theorem T_eq_621 : divProd 621 = T621 := by decide +kernel
private theorem fact_621_checked : F621*T621 = factorial 621 := by
  change F621*T621 = factFrom 1 0 (600+21)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_621 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 621) : factorial 621/Q+1 ≠ y^2 := by
  rw [T_eq_621] at hd
  exact exclude exps621 certs621 fact_621_checked (by decide +kernel) (by decide +kernel)
    sBound621 matches621 check621 hQ hd
#print axioms exclude_621
private def F622 : Nat := 0x671962a0d657e4ed3d07bf5d254727ab20308698a650240b54a3b6714242255faa52871969df3696a83241ee9e302497b68f56bfe0b6cb6856316e471b5ecb8a885d1652a76513a019e91f3dd4f840d3c94e76bc111cb60ddbb39d72f1397b946bfe70a33174ffcdac3e393d91ac55563ee00af6e67b5f4d1b1ec0054bc2d8a797639904d5483428d4d7c7c4bc38ddece862e5cf6021b3360b7a3d7f897ae199cde91296ea940a1a7a945b7246b99d93084b789d50153c2057c9413586abbec08b9a56d9e8704d24296109bb4213d952be15762f88cfc3e0cf1fa85ab6eef7cc88d675b4038dc2a170cdc282153a56c0369e0e060190f20fccde6ff440cd575a3f58bf5e5da86a6fe6f32d4749c8d022801a57b8993289a9cba91b298ed090824113ab48b5336d8b83cc73787205a83d60ebac0d91e28d2ed4b8082b914140f56727274dd84f734613c78cd430de2420dd5cad6e58b741c6442b411bb3c6cfdbf2f061c208a77cda84b1ecd3c36fe883810b3bb9d58198a5a5dcf669174b6673326a5a014009e510948fc4a764ccdabe86ff9d9c76d56f57c56a61d3d81065fad3bd5e3173c69cfea4e93fe044eeffaa921c3bf2f74f2a0b7b7f35a3026405d55bf451943db646ceac2ee2f2894aa02864b43c0633739f4812f6a1a529ab23a76fed9ba9b459bc9181c446ce741a7e36eaf6922110b6428a415ae44e1e64a26b7c76c4a72395ec153cc1883c331caa8a606acd4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T622 : Nat := 386884
private def S622 : Nat := 622
private def exps622 : List (Nat × Nat) := [(2, 2), (311, 2)]
private def certs622 : List (Nat × Gap) := [(1,⟨rootFrom (F622*1) (2725633414 <<< 2400) 16, 158, 191, 407, 492⟩), (311,⟨rootFrom (F622*311) (3004191801 <<< 2404) 16, 2, 129, 9, 580⟩), (2,⟨rootFrom (F622*2) (3854627740 <<< 2400) 16, 202, 287, 385, 547⟩), (622,⟨rootFrom (F622*622) (4248568788 <<< 2404) 16, 83, 146, 278, 489⟩)]
private theorem check622 : (certs622.all fun (r,w) => w.check (F622*r) S622) = true := by decide +kernel
private theorem sBound622 : T622 < (S622+1)^2 := by decide +kernel
private theorem matches622 : (certs622.map Prod.fst) = cores (exps622.map Prod.fst) := by decide +kernel
private theorem T_eq_622 : divProd 622 = T622 := by decide +kernel
private theorem fact_622_checked : F622*T622 = factorial 622 := by
  change F622*T622 = factFrom 1 0 (600+22)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_622 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 622) : factorial 622/Q+1 ≠ y^2 := by
  rw [T_eq_622] at hd
  exact exclude exps622 certs622 fact_622_checked (by decide +kernel) (by decide +kernel)
    sBound622 matches622 check622 hQ hd
#print axioms exclude_622
private def F623 : Nat := 0xfa18be9d9790efca330d1fde24e33017a91210faf69fed1c89e53243c82ed9da05a2746c06045b6cc805789ae19e462c0b06616d89c85d5569cad9629d8f51ff7ab9976a564857ce5b00594cf1ccfbb75f82ea145ee7593d4a24c7b75f0db514e6754ea74cf2baeeb3450a6df69e2595751e70af221796eace18883c1a1fb640672ac3da4445c88b3daf854f00e86e87b570c72a57b981526d5829b0532414a2337335447fa67517d2330abf663c237cca9641512d641a1aa7f492d699b848873f557d2c79f7330342175109cc88b6da3cc82ef4e34aa3adc9da8dcdedd9cf8a8033d79a68b29bea0c33212a1a3c64e448e854f56360208ed0e91ec4954fcd829e8eda3c53c59e992bea14e4626362f5486ebef9c7cf816bf8ad15e0910b7ca5ad48e351a02f1f533c65649d356a4b685bc86dc319c0481c515a4998fde94a44e9d297c94f7a34cc52bddecf0822926344542933844a764d8ae5dea02cfabe86f4a1a1d6ffd8165c6dd1bd78bae0f2e4721115fc99160a06ae38665b1d579e16a8f48aadef47ab34e3585c01bf3fa638fa6b149df199d18429b83b09304e25eadc68c41d22b7487b8fd2314cb5ce4399f603e2f6f50135e88dc0fb38dd3da38b3f0ae159052fc4f876d43a5709c3fab60491b12b5ea5a4b6bd763ca654fb8ef535e06e7dbdaa5982a35ee7c7db1158589f327169989f8460daccfa86aaff9c4eb7578ddf6f20316b45f4abf938fb631d31a80f8b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T623 : Nat := 388129
private def S623 : Nat := 623
private def exps623 : List (Nat × Nat) := [(7, 2), (89, 2)]
private def certs623 : List (Nat × Gap) := [(1,⟨rootFrom (F623*1) (4245157653 <<< 2404) 16, 267, 383, 389, 558⟩), (89,⟨rootFrom (F623*89) (2503046075 <<< 2408) 16, 333, 374, 398, 447⟩), (7,⟨rootFrom (F623*7) (2807907857 <<< 2406) 16, 154, 163, 445, 471⟩), (623,⟨rootFrom (F623*623) (3311218717 <<< 2409) 16, 261, 487, 82, 153⟩)]
private theorem check623 : (certs623.all fun (r,w) => w.check (F623*r) S623) = true := by decide +kernel
private theorem sBound623 : T623 < (S623+1)^2 := by decide +kernel
private theorem matches623 : (certs623.map Prod.fst) = cores (exps623.map Prod.fst) := by decide +kernel
private theorem T_eq_623 : divProd 623 = T623 := by decide +kernel
private theorem fact_623_checked : F623*T623 = factorial 623 := by
  change F623*T623 = factFrom 1 0 (600+23)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_623 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 623) : factorial 623/Q+1 ≠ y^2 := by
  rw [T_eq_623] at hd
  exact exclude exps623 certs623 fact_623_checked (by decide +kernel) (by decide +kernel)
    sBound623 matches623 check623 hQ hd
#print axioms exclude_623
private def F624 : Nat := 0x7cd63432d9f2f417bb53ca46965a3b4291bdfafb845b28bb7ad30e8e8c487149f33e8b3aee8e0d982fb1e42bab6fcf03b24a4df998b54ef84b68f229356e37f13ff4806b6a8d8b0ad6affdc8a771b8e647039ab431b99af85a7fabf5b7d0c9583dc757745852af979f7f6875a4d2ac4fe7b3271a3a7bff2acaf9939464625acbbecd24dcfbe2742bade31fde155b0380ba3e255bdacaae081e32be8154b539767f73e9c895f8f8e352891086807481c6bc678c4bc8acbb487421d00e1f112b1015b4961a04bb14db209a83452349ca7eb165573ad9c3d0d8c72ab213663c4c22cefe7f353a8d8a65adebfb02e0465813d657227502a56b157bd7b350f90f211cfd4d57436623867867db25abb5b598c3bbb403c40b0d9f57f252890895e88b9a9601281b4dd69bc88e92a35f97aa98a505baec9f3f1b0cb0322819fe618346fd83869a4de7688f5be5a47f43af62f91051ffc45b20357f6f502fe827de935040f4bfe31b80870d2f29862189b882e0cddac91a70866499a37f06086a2753b0b7b32f2edc2ad586f686a7bd51254367641eae41a603b0455183deaa20df59ba0e3f1a999838cdd6e3359d820d06f99f70538e180d927b34ae7fc4a5455275d260e56b7d3e7f52c54b7a1cc7cbba4dea3d07bf2de688f17fe61740001628773ee06ba5cbb6d4ac733cea22fffbe5ea76f9ad149dbbc1ce3a560c5b4431eb1864343d473322cdf7a21dc7c25921f3a57bcdd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T624 : Nat := 8950471145486672944353509376
private def S624 : Nat := 94606929690624
private def exps624 : List (Nat × Nat) := [(2, 40), (3, 10), (13, 10)]
private def certs624 : List (Nat × Gap) := [(1,⟨rootFrom (F624*1) (2999239020 <<< 2372) 16, 8378707289133, 37177427153986, 15433360644772, 68479852716227⟩), (13,⟨rootFrom (F624*13) (2703477519 <<< 2374) 16, 33281218479017, 66128587210644, 39748908836024, 78979655932615⟩), (3,⟨rootFrom (F624*3) (2597417184 <<< 2373) 16, 26497587018365, 50330255423299, 42856783450779, 81403369152208⟩), (39,⟨rootFrom (F624*39) (2341280210 <<< 2375) 16, 17204798403275, 82222265763543, 2889370358607, 13808390656264⟩), (2,⟨rootFrom (F624*2) (4241564499 <<< 2372) 16, 26080365479248, 64348731270225, 13592921161441, 33538150824263⟩), (26,⟨rootFrom (F624*26) (3823294573 <<< 2374) 16, 12445517200633, 34544279873813, 22521253109170, 62510899143073⟩), (6,⟨rootFrom (F624*6) (3673302608 <<< 2373) 16, 70333582801341, 71068121824940, 25676545700321, 25944702447879⟩), (78,⟨rootFrom (F624*78) (3311070226 <<< 2375) 16, 5867426008866, 18597706505279, 28438572127037, 90140415413617⟩)]
private theorem check624 : (certs624.all fun (r,w) => w.check (F624*r) S624) = true := by decide +kernel
private theorem sBound624 : T624 < (S624+1)^2 := by decide +kernel
private theorem matches624 : (certs624.map Prod.fst) = cores (exps624.map Prod.fst) := by decide +kernel
private theorem T_eq_624 : divProd 624 = T624 := by decide +kernel
private theorem fact_624_checked : F624*T624 = factorial 624 := by
  change F624*T624 = factFrom 1 0 (600+24)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_624 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 624) : factorial 624/Q+1 ≠ y^2 := by
  rw [T_eq_624] at hd
  exact exclude exps624 certs624 fact_624_checked (by decide +kernel) (by decide +kernel)
    sBound624 matches624 check624 hQ hd
#print axioms exclude_624
private def F625 : Nat := 0x3b26e22cb4db98ed128e0afd0d0bfe8b08a94ca5de1f5700b5703357ea26ce260edd62f261653aa63d3f35ececb07538731fb6591f709d2849b58383d50d9af1d96e5f2ad8ea2e2250efb8f96df5aabdf0948355b012cce8e634cfe04868ab7965c85be61e501dec16705767c7b88e8ffdcdcb17bfa87b32e8ed9cea34f5f7daa4cea47f034a8c960797aab7fa2e76a0cd8794ceb9bf633e2ffddadc22c1fb394db94007ff058b24591f2b26f5dfd7acd7a47ff523d6987c252b41dad35932bcbc66114b19b5a23692aff33b65458703992467e3dcb95b6ffc8e86a4c4c53dde4888b95f1a6678eccc3dfc1071e21082846e01af58908092b29debdfcceef53a183f580ee8caf251914885789ca8af934cb8c987d33920609dce0d16ed3b0abb5ff5663ffa5ed47690a0334b05e38674d22e6b44c54daddac4141ff5a5b5a6236e37be3a4bf3e727ab982a5e2f6bcaf2745838aff0d1b5de067114aa851520a1da8c915f88d4b1ffe37922a608af8cf4075be8dd10a69eed1abc23154e1c8a7e1053cc0c5865069f06038fb0b2019b2ad70b1d2f990b20938466e1b4a837d29f5b812b66a82b7212b79146054e82621888df79a165711248afc63a6f6f8ba40955d9573773345a42fa0128c532634ec2bd3c4b4d9e01e2866d137313eaa5916493bc7f37163a16b879948d3c1af29d50aa4ccc5b7064928aad7b4a40a82826122f4cbb24291a3ac0dc14b8d9f0731b1d2e818e241a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T625 : Nat := 9765625
private def S625 : Nat := 3125
private def exps625 : List (Nat × Nat) := [(5, 10)]
private def certs625 : List (Nat × Gap) := [(1,⟨rootFrom (F625*1) (4129088413 <<< 2411) 16, 1222, 2027, 1559, 2586⟩), (5,⟨rootFrom (F625*5) (2308230594 <<< 2413) 16, 309, 1834, 448, 2659⟩)]
private theorem check625 : (certs625.all fun (r,w) => w.check (F625*r) S625) = true := by decide +kernel
private theorem sBound625 : T625 < (S625+1)^2 := by decide +kernel
private theorem matches625 : (certs625.map Prod.fst) = cores (exps625.map Prod.fst) := by decide +kernel
private theorem T_eq_625 : divProd 625 = T625 := by decide +kernel
private theorem fact_625_checked : F625*T625 = factorial 625 := by
  change F625*T625 = factFrom 1 0 (600+25)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_625 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 625) : factorial 625/Q+1 ≠ y^2 := by
  rw [T_eq_625] at hd
  exact exclude exps625 certs625 fact_625_checked (by decide +kernel) (by decide +kernel)
    sBound625 matches625 check625 hQ hd
#print axioms exclude_625
private def F626 : Nat := 0xe1493d343b92233d7ad26aabf155a59cb8956d7d862ae978b8b9e5be427a32f3c4db1ccf47a0ae6ebf55a272d6b24bb765fcd0702998ca61e4b0116358d6af22e45979ca40c8ae782256eedeb7f5e28d3a9bd2df20d5b78007493c20ec219c8b6611eb14ac42b277df57254cc17afb6f9aa746af857c89023e7b925e44e4359bcd03ed65ed644f3b412826d29584f3b9699bb88bbe56286981b3dc50261db6abb50389016663c25793fdfb61d99cde01ad7bcbb2aa0268ecb367a9c329e053bb55bca10686ecf44fcf7435209cf58ff7fc9f8ed88b5ab7e7061ad725560c1d0da0575938acd067c7fbb4b980ef5f70ff086236f42e2b2c0968f213a5bc9c23816872ec16c115b371c94b9e41a26536095809501601c38bc8b7d315e00674411d1477f15f881ca65c9eb6d8196dc9a7c0d815804811ba99768a9b9726c259a4b15463e4e5e56cd035305ed16256fefad9ddb3a6a97fecd2da5c7155673473c5c6cdd38242d4e0575dc3a8cd3b9463b3d4b5d33b1d7e36d2ff90b960a16642b44ca81d8dcf282a854996dec2b8607d8ee4bd3c258a2b178310c3a3bafd6a2f94f9e69771d5504aebe960f35c02dbccb70d0437a23ae759b7a732ecd81afb21c3df878bdbc42610b7329a44da964d08fcbe1707449c714c904067d1b1505fe990184fc3191bf6dd3f491b581e39c0615f291e59e567f8cd25c4aab591de81e16188254f1e71cb85608adb2dbefd3330ef2fa23a3fa549743280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T626 : Nat := 391876
private def S626 : Nat := 626
private def exps626 : List (Nat × Nat) := [(2, 2), (313, 2)]
private def certs626 : List (Nat × Gap) := [(1,⟨rootFrom (F626*1) (4029090919 <<< 2418) 16, 144, 467, 107, 347⟩), (313,⟨rootFrom (F626*313) (2227559217 <<< 2423) 16, 615, 622, 88, 89⟩), (2,⟨rootFrom (F626*2) (2848997511 <<< 2419) 16, 363, 607, 61, 102⟩), (626,⟨rootFrom (F626*626) (3150244456 <<< 2423) 16, 423, 449, 179, 190⟩)]
private theorem check626 : (certs626.all fun (r,w) => w.check (F626*r) S626) = true := by decide +kernel
private theorem sBound626 : T626 < (S626+1)^2 := by decide +kernel
private theorem matches626 : (certs626.map Prod.fst) = cores (exps626.map Prod.fst) := by decide +kernel
private theorem T_eq_626 : divProd 626 = T626 := by decide +kernel
private theorem fact_626_checked : F626*T626 = factorial 626 := by
  change F626*T626 = factFrom 1 0 (600+26)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_626 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 626) : factorial 626/Q+1 ≠ y^2 := by
  rw [T_eq_626] at hd
  exact exclude exps626 certs626 fact_626_checked (by decide +kernel) (by decide +kernel)
    sBound626 matches626 check626 hQ hd
#print axioms exclude_626
private def F627 : Nat := 0x5bb08de6b9ae2a930ffd69878bbbd11ef3c194cff05c7e903496ef7c0744c28b41aa7bedd44d1ee6dab446637e00452d9186749352a752b72869f41acd4225f7e0af5a59978b53348c9295f52a23c39ac1bff864893175b4d9bc60b315bc0ca0dc96ee323a2908e33414e094bee5bec9d70e9b098c93f46b6fb55bf6f0aee59f7ab2f126887bc78df30526b8114bb5683e1c7f0bbd6e2fd18b956820913401add8e0b9ff7c84c666a138bd54f4c08faac1deb987830cfa73eacc78be1a4063584e03f50269fc623621591ce0c2b779e180054f77d780bfdac215559bf5166330ee35c2828971d739c776a518461890b65039823feef8ae531d637273e287dd2f248572bb47f8a2a0781bb4c7de2d0357b1a51740a0cdecec839333c266c27f24d75a5991cec08a072ededa26765f54846e7517a7e46ca60d45ab7cff8dc0bf02275f60175779ec038416ed24d49b627a79ff85de0a9e831450dd4cc17a44c6a10991c03454e85e0ee01a275485b7c73f0028368a8fc3cba6c02cba7bac7fe80fb3f5574f713a5bef2220fe9bf06196645886e3af5d044e909f2830e30ece4c65435e3fd86350bfbcabbe44b4483b6244b355eab9d068b9bdecfd3a636c79a2e1d054b00c3f4e710a1553a52fa1521f8142fb0f4fbe4cd7650b77f0b088ab2dd75c90851f5e5f4ba59288b73f6b922a4eb7fe5ed5a90adec59566b62277199c7b368bc445e60e3ab6c4547c96f02fa03537267cc4f87e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T627 : Nat := 154550410641
private def S627 : Nat := 393129
private def exps627 : List (Nat × Nat) := [(3, 4), (11, 4), (19, 4)]
private def certs627 : List (Nat × Gap) := [(1,⟨rootFrom (F627*1) (2570396210 <<< 2414) 16, 40695, 175091, 66581, 286466⟩), (19,⟨rootFrom (F627*19) (2801024331 <<< 2416) 16, 32584, 345673, 17249, 182989⟩), (11,⟨rootFrom (F627*11) (4262519896 <<< 2415) 16, 54990, 238579, 70339, 305172⟩), (209,⟨rootFrom (F627*209) (2322486684 <<< 2418) 16, 134677, 191737, 254312, 362059⟩), (3,⟨rootFrom (F627*3) (2226028416 <<< 2415) 16, 27347, 95321, 103863, 362026⟩), (57,⟨rootFrom (F627*57) (2425758228 <<< 2417) 16, 35489, 220135, 60180, 373291⟩), (33,⟨rootFrom (F627*33) (3691450514 <<< 2416) 16, 86214, 385937, 28277, 126582⟩), (627,⟨rootFrom (F627*627) (4022664936 <<< 2418) 16, 347299, 389527, 49190, 55171⟩)]
private theorem check627 : (certs627.all fun (r,w) => w.check (F627*r) S627) = true := by decide +kernel
private theorem sBound627 : T627 < (S627+1)^2 := by decide +kernel
private theorem matches627 : (certs627.map Prod.fst) = cores (exps627.map Prod.fst) := by decide +kernel
private theorem T_eq_627 : divProd 627 = T627 := by decide +kernel
private theorem fact_627_checked : F627*T627 = factorial 627 := by
  change F627*T627 = factFrom 1 0 (600+27)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_627 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 627) : factorial 627/Q+1 ≠ y^2 := by
  rw [T_eq_627] at hd
  exact exclude exps627 certs627 fact_627_checked (by decide +kernel) (by decide +kernel)
    sBound627 matches627 check627 hQ hd
#print axioms exclude_627
private def F628 : Nat := 0x224441a0d3fb2f0c8fd8eec9aec61b2e0a0091bbae6767d145dd2dc3fba9ed36f0441b24b3fdee14dcb860326c3961c027df2f00c1bf94650630e5c9425754713347ceb90b3c34e815071501038347d03044148aae05e13d4bcf2c98e7621899a386ba4c13054b189c680e18ec9ea85e2e9bab7ed4d009bb6fa80ad6c3ad069bcc171ad8a74df084ff61f17d302c2b1a3a349b00d9dabda5b5b695c2ddd9c1bd5a1c38cb7b5d2f83448c331bab13c8c8d6c8204def05dec68745cebb22e0e736ce4e38b5074ed316c620f67644fe0e7c8c0a77292eeaaf753d9a9518cef7ba93f06901d374d23a078a79247e9d0c38b545207eac832dc5219dbf126fb319f4e56668da71c6e830efab5fa454ad6298e172acb3b655a2fc23b6b96f7d9caafe609144483495607aa24393e8eec9dfcb5583868e52bfafd2e6f92e17a601ef1b93349bd52debd6f5ee16cb24db0205223c9b70ccc540f86365779a1ef97a6a13dd2e1834edcb46feb2ee339f9c122353f143488e3709f9876afef41312096914e09ae01736230d920230008c571c8b22ca0f41e2054696b6d6aa8437faafd08e247b66f1adb50fb061fc7cc71a8df33b4503ceeaeaa3e93f2be8a03f5f07e3d50ed01ab657a17fd8fcaf3272c548e44bbd21d199e8bb8d7c3861a7a73ec23fe08c5cec8b0a4b527de33ed1affc310b02ee07dd8f2b746f8032d7fe98cb50b2416df6bace9a645748b1968388d6737b2c2ba3bcdecc43eab4766e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T628 : Nat := 247673152
private def S628 : Nat := 15737
private def exps628 : List (Nat × Nat) := [(2, 6), (157, 3)]
private def certs628 : List (Nat × Gap) := [(1,⟨rootFrom (F628*1) (3142718986 <<< 2423) 16, 14063, 14699, 9309, 9730⟩), (157,⟨rootFrom (F628*157) (2461134751 <<< 2427) 16, 3267, 12340, 1270, 4797⟩), (2,⟨rootFrom (F628*2) (2222237906 <<< 2424) 16, 1292, 1315, 15167, 15437⟩), (314,⟨rootFrom (F628*314) (3480570144 <<< 2427) 16, 296, 3387, 1123, 12850⟩)]
private theorem check628 : (certs628.all fun (r,w) => w.check (F628*r) S628) = true := by decide +kernel
private theorem sBound628 : T628 < (S628+1)^2 := by decide +kernel
private theorem matches628 : (certs628.map Prod.fst) = cores (exps628.map Prod.fst) := by decide +kernel
private theorem T_eq_628 : divProd 628 = T628 := by decide +kernel
private theorem fact_628_checked : F628*T628 = factorial 628 := by
  change F628*T628 = factFrom 1 0 (600+28)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_628 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 628) : factorial 628/Q+1 ≠ y^2 := by
  rw [T_eq_628] at hd
  exact exclude exps628 certs628 fact_628_checked (by decide +kernel) (by decide +kernel)
    sBound628 matches628 check628 hQ hd
#print axioms exclude_628
theorem band_619_629 {n Q y : Nat} (lo : 619 ≤ n) (hi : n < 629) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn619 : n=619
  · subst n; exact exclude_619 hQ hd
  by_cases hn620 : n=620
  · subst n; exact exclude_620 hQ hd
  by_cases hn621 : n=621
  · subst n; exact exclude_621 hQ hd
  by_cases hn622 : n=622
  · subst n; exact exclude_622 hQ hd
  by_cases hn623 : n=623
  · subst n; exact exclude_623 hQ hd
  by_cases hn624 : n=624
  · subst n; exact exclude_624 hQ hd
  by_cases hn625 : n=625
  · subst n; exact exclude_625 hQ hd
  by_cases hn626 : n=626
  · subst n; exact exclude_626 hQ hd
  by_cases hn627 : n=627
  · subst n; exact exclude_627 hQ hd
  by_cases hn628 : n=628
  · subst n; exact exclude_628 hQ hd
  omega
end KihelFarey
