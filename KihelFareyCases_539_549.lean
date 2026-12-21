module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F539 : Nat := 0xfe4615e04c11aef93c9a7493ef869f3feec27eabd0cb03c6d16c18b56f0afe0049e1e84a648f30c6f814a731a2f2d4bf47937816a5dee28ffe440eb602092f87984ed3586d0bfd8d92a1426bc5e9985a07634988b9429c696ad7991d4105308204fe7990f6961a440f8496afb4905bb4e452e8ee8f535146a12c59f26f7930cbc8e7e0d73295af2dd76dd7b42f7eca39179a0e769599a9804afdb832be5e307845a79352973ed95813bb9a815cfa3fbccb980b38747c591dbff59e6ab2fe53505d511e97a3c2610664368fd20ce20e964a35d3a4747fddf2d3029490ac91a1fe028125bb18219817b87f727008a331375c72f2574cb2a8255caeaa62d073a45246b215d64d4996188cbd77c4cd55a48f4057d9d85fb42075d344ebd7477a349fb495aef2b54d946e91f26ed9c93c868004e5fd8cdda3eb82aa5f6e412d3b4251535bfb9ca4753477fefbc2959431c155934a79e5c26055331ec58a011a350e15ea334ff290998093fa879a311426bf2589c8ac74706f643dfb51d385a1b563788dad9cabe2904f42a574292ff0516af4c4c0c21c43e7c4ec4014e8624322925b9c4bc26ffd7d70738e807af341302aa06f8703630b483c817064d7e4240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T539 : Nat := 156590819
private def S539 : Nat := 12513
private def exps539 : List (Nat × Nat) := [(7, 6), (11, 3)]
private def certs539 : List (Nat × Gap) := [(1,⟨rootFrom (F539*1) (4280462147 <<< 2014) 16, 881, 9864, 275, 3079⟩), (11,⟨rootFrom (F539*11) (3549171718 <<< 2016) 16, 9623, 11571, 1645, 1978⟩), (7,⟨rootFrom (F539*7) (2831259584 <<< 2016) 16, 8300, 11411, 8991, 12361⟩), (77,⟨rootFrom (F539*77) (2347556432 <<< 2018) 16, 851, 7540, 615, 5449⟩)]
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
#print axioms exclude_539
private def F540 : Nat := 0xa5281d518f4790c059c8d0fba0bcef8ff2a6e021a4affdb15305d2298ae4584150f77f4bddb60d2a77d850142438a33a23a13290a6c9966a51144281b028879e747e625eafe32d68a2e5e2f1d2f5a43ef23d243a71266e7c3a26ef5cb4613422651df1f63b40d621d0d2f6cbb18f507991c56dd58fd7652baa30518badf073bd36308715a0813f8f771e083309150210c5f3cd55a2369c524fc45286a0bfa8362a178301dd15c38ae3d7a7ac750a8b63c2c1eb9553d8d76026b9eb2a6b67b3646e43bf992837bd4c8603c1640d5b0eca92ad5694bb02a5e655e63cbf28849d1753039dc048e3ef6b0db788bfb0914cae936652ebcad91e34e971b09ba8ff2f99d188e7e6b5408c745d14dd35fd472872031a11f9d891eb71995e4a7e7904e5e0c3e2e63ec3d542cd6a8e3024fe68195b8e1e90bc2acdda3d9bcbc9535354420204783a5a9ec10611f9e8e21daa9669027c13d40627a24e2e2badb6b0bdfd4b32168af7bf0bb6f80bfbbe434476a3172f677176d260676a5620aac921fd2dd6caa74b65d860e4ee110686e184c1c8e413d0f616c5c6f14a0397420e0952ffcf0632a2270dd27654b7eff5e8ad6bc6d95cde43d358cfebd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T540 : Nat := 614787626176508399616000000000000
private def S540 : Nat := 24794911296000000
private def exps540 : List (Nat × Nat) := [(2, 24), (3, 36), (5, 12)]
private def certs540 : List (Nat × Gap) := [(1,⟨rootFrom (F540*1) (3449752782 <<< 1978) 16, 20585313114873284, 24052165875660753, 8714164187364289, 10181750519538724⟩), (5,⟨rootFrom (F540*5) (3856940863 <<< 1979) 16, 1325464238556515, 1590338907977536, 20552708399112356, 24659866996503221⟩), (3,⟨rootFrom (F540*3) (2987573546 <<< 1979) 16, 4194561529708536, 9581054791296245, 8322808214036165, 19010635784301359⟩), (15,⟨rootFrom (F540*15) (3340208768 <<< 1980) 16, 9660349971157921, 18250044567784822, 5784591694608626, 10928077817908651⟩), (2,⟨rootFrom (F540*2) (2439343586 <<< 1979) 16, 9023434439792271, 16681939904229868, 10787520694073458, 19943268068816633⟩), (10,⟨rootFrom (F540*10) (2727269039 <<< 1980) 16, 9584055061435791, 12364118290216568, 11163654988647503, 14401915467514633⟩), (6,⟨rootFrom (F540*6) (4225067027 <<< 1979) 16, 5597227976725726, 6000157684472133, 22034372383860619, 23620568847882101⟩), (30,⟨rootFrom (F540*30) (2361884271 <<< 1981) 16, 19683355574648120, 20370381824965081, 11482837144198681, 11883633162756618⟩)]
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
#print axioms exclude_540
private def F541 : Nat := 0x138e203429e100010b578e67edec0fcacf545e91f428b1432e8114ada171ff5329dc8625759116047db702b8050c8c199a4fd362b6b28ae8c59aefaf4b54f7e4a9cad9590451a4d24246c1c274f6a6b42fe00271721592ac6af5cb91eb7d8b37e3f342dfc4807dba0ef8a5aa9838298a917431327fc8f4aac4eb717c9c3e94ac02ac92e4638930bb0f42e004dfc21f942dbe647cb406470bb83afcd855ed75721dfee15f27fdc646d9dd8532d80088b1cf817d092c5ff93714c5a5d8ced9d4514c896554638fb2eef7f3773d720e1015678d33f889da27c00c46c1f5e2c675d212c69bd8c54a9ae5134dd524ada4e634a2142051ad20b98926273e00d3232e7fb22ade12f4594ed5d0dc64397735210c6c7bc4d0c47239e606086fea0572052f8ec0c3ccbab46a45f6aea491f8b36102db335eddcfd7f9ed0fd43f051c3b411a9687f699dc587f9be106ea2d30ca708c69c9a29b2c55036211291aecee06865161c76854f440ac39c514f241d206bd79e354d01ef8f1885c019b9dc5e013f43d9678f87e4e2cd85550f29bb3b760d5651d4c70709d9557b176c0c4228945f1fde9717b7db7e57ff2e0bde9dfd3d06fc21f721b93a7c4be39bc9e2f986f4bb66605d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T541 : Nat := 541
private def S541 : Nat := 23
private def exps541 : List (Nat × Nat) := [(541, 1)]
private def certs541 : List (Nat × Gap) := [(1,⟨rootFrom (F541*1) (2374109637 <<< 2033) 16, 1, 5, 4, 19⟩), (541,⟨rootFrom (F541*541) (3451273850 <<< 2037) 16, 14, 23, 11, 18⟩)]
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
#print axioms exclude_541
private def F542 : Nat := 0x1384e3afd1012cdffaca2b6d67d0b421d0d61a6181e0d2f158748feab666ec6ee092e824720b26821f049b4652803e6159519157ab064978dfb0d983fd4264120e8e7d50d2b783ed440b1d0879788ec7b13424722e54d31c8352dcaba0e6a3fea2d238d4f6ad98e3c089aa157f60adb72ef124d377fdf52909840ac86cb9450c0c1d9d03240f8cbe7e3ab8e006137a34f7d0764003fcd1c736004f81f93181fb5a65d96610c60b57b958636af4e33fb451032389280ac729483795f446709245d02c9111a2ab4d0db37a92e31e3e36c8d930d6d3b5ff110158c535cb6530d6e6f0bbd9e7f51ac33a9da8d9003ddae98f38ec69f12bdd1f372f0e9be1a6596f1f1b2ac9d3a0c4d54d64502d3ff8e07c256f1e05292de26dbf5742fd67b340373e1ca8cafee3ecc2dfcff800d79b31a18a687e601bbfdf9b78e7a6fbd56563c3d15420bee2509a75ed4db806157db08f83a6fea2c7490fe59ed0e48ad1190a4a8ea24e98c9ef1427a82fef981185983427019cec139459f16fac96223481ac017cc402aa92dac8a124fb4ebc7a3bc35eeb8a59fedfe05cdc41320bfb81e1d126eb05d30b52813d66adf154b503c88f57ef948635080c106ca27c818df8fae605e287380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T542 : Nat := 293764
private def S542 : Nat := 542
private def exps542 : List (Nat × Nat) := [(2, 2), (271, 2)]
private def certs542 : List (Nat × Gap) := [(1,⟨rootFrom (F542*1) (2371918488 <<< 2033) 16, 115, 157, 293, 400⟩), (271,⟨rootFrom (F542*271) (2440419143 <<< 2037) 16, 317, 341, 251, 270⟩), (2,⟨rootFrom (F542*2) (3354399294 <<< 2033) 16, 257, 434, 106, 179⟩), (542,⟨rootFrom (F542*542) (3451273850 <<< 2037) 16, 231, 379, 295, 484⟩)]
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
#print axioms exclude_542
private def F543 : Nat := 0x293fde5e5b81aa8270464ea5c115faaad9de826701089ee71063e2426504ceafb5363881a55e2ddd8482e438a4053f776f71dd3c38cc4e770573d757781db99007cb2976369657163303b6d6031e8b7efac6f35b2b1e9e3a464a7a4f8ffc63ce3cba9fd64461962bf8f8f70f911caf76f50d082c89810bf72c3858d20f4fbfd4e64dc1a761ae176473e0f936b7457e27c28a0919d509cf17ea282f548cbd32df908fc46422c8d498b3778e62c268e03966480e10e69a22d65981c9168792019c2777c238043574b6faea2fc539ce2fdf10d22e10a896b46e3a30bb80ba58a233a3718581f32b82d62d8c67673c788ff3554869e0077d196677e31bcb61e8a75cb839db6320bcf5b74578aba5ee96eca9994c47f1eef0fddd879b2cbf8bd52a40f46b0b1a424df17ba59348e91c877e0d6709014eadf67a0d9d1d0bfda07055b5718ee530c2294ebd122fe4b97ba12eb29dfbc11e172715379ddb142e6831fbece94174f6d35b4373fb0c5b67ae40097f9a53687f08da82a6d232c19c78b90f40f4792bab1adc82ce65623af67faabef3667620b36262e2a3e9c54cded133a42af092e562c4e0c3849d730493b369eabd6b04316952999abba730df6cca0788b58103200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T543 : Nat := 294849
private def S543 : Nat := 543
private def exps543 : List (Nat × Nat) := [(3, 2), (181, 2)]
private def certs543 : List (Nat × Gap) := [(1,⟨rootFrom (F543*1) (3448094417 <<< 2037) 16, 381, 440, 155, 179⟩), (181,⟨rootFrom (F543*181) (2899335373 <<< 2041) 16, 33, 49, 361, 536⟩), (3,⟨rootFrom (F543*3) (2986137360 <<< 2038) 16, 72, 445, 61, 377⟩), (543,⟨rootFrom (F543*543) (2510898087 <<< 2042) 16, 5, 367, 3, 220⟩)]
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
#print axioms exclude_543
private def F544 : Nat := 0x4486fcce79a2e97f8096965a3ad1200fc94078e4735008458e217e04fad9143e5e70c80baa4011e294e44f1e67fa9abbf33b88a732bdd091a585af8a96b75781637a0bc5ab6234db06b78967366f9430def959d657b3e94a04f43da2c16ca139022d7a3ebe15fce97d6515a6bc20eed22f3a265e37544329e2b0ea558a3a88d5e03f6abd0e2d4e266da9528ad923a52e6c72ef73c7d1a1c6a005962829cb6ae2e3c37b87fe33f9856f49e09e2f8e6f977a6c83d6f71be9ca6905ab79c3beeee11c2a73e41963fc4ceec0a1bae52960cfeca41e7e7295e3a117e797c44583465b817e3f3b0dc87013a261f908d293464449475a7169d3cb916058172768444288c9743f9e89796d522ef377dd0b0f5fae7fb49238354236690fb6f215d4fa49c67a62c3b3b941899072c7681f699eeee9f8313265399835565c5cecf09504c195ecb9c7cffce85b624190bcee2680ec3291da25f81bd29b566084bb769c8863e0ab01b69ed1af8baeba422d639ee5bc4ae3e162a88ab90e28620a1489275ab441caa7d28170af1374c382647d5f5245a80a4e15821b71fd79a6e43f5cb0869250cb4fc6f7b27d04d3e742ad4b06e5122b7d45c68dbba80e35492490515f9a2ed8f50900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T544 : Nat := 25917517364985856
private def S544 : Nat := 160989184
private def exps544 : List (Nat × Nat) := [(2, 30), (17, 6)]
private def certs544 : List (Nat × Gap) := [(1,⟨rootFrom (F544*1) (2222141311 <<< 2024) 16, 12345504, 104922631, 12982711, 110338160⟩), (17,⟨rootFrom (F544*17) (2290530835 <<< 2026) 16, 47619018, 118358033, 46107011, 114599909⟩), (2,⟨rootFrom (F544*2) (3142582380 <<< 2024) 16, 29641463, 157498416, 22134218, 117609049⟩), (34,⟨rootFrom (F544*34) (3239299772 <<< 2026) 16, 90066856, 127597585, 77187097, 109350849⟩)]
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
#print axioms exclude_544
private def F545 : Nat := 0xb93e15aa743a2a4e1a9dc1aad04cf416380713228a39ab099b500facd5f832fd00cc9c3c90ecd9ef1a4491cf659d14816d06c62c4bbfdf581fc69414c167f3bd3db075035691891c69bb3a271b15b40f856a30fe414e42e55882e7c2fc02d83459d50fa9d959cb2615de22710afa07fcd6a5ea61581de0164aac2f9ee234112c58b15f4ee2b77281b059d0f2cc59ebc0850b52b6f6825b0b834921bda7723246dca2141b95429574f954453ed98d221405a8f13d2f7686f0d9fbc7b508ccd175422c2dc8162c23febfbbdd0bdb20704bfe27e4173b439e16c132e1d355044760477acf7749bcd86c854f2b364f7324a0eccec9998f118abb0ac8f072ef3764748b0fb252d0d647cb2c33e25cfcc3e8789d39f63bd37c50781216d0627879b984c58896a2d6fbbacbb9e82323e003b027fb4f50a2e847431b4aef31d608e530c745d1d0929f9c2b052399a50d98863ce428e4c597c7886524ed3a5ee76183a201ce3459e374441392a1c295d4625eef21ee36d87c3da44951558142c12de5b2110aa79ea1cf812849a1f5b198ec58a86b85fd5d52ad554311eb50b3e9fa1d33a8398e63e6ff59ff57c8dea8bee1e47729a7798b5b8199f665c2e122345a9af57932261124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T545 : Nat := 297025
private def S545 : Nat := 545
private def exps545 : List (Nat × Nat) := [(5, 2), (109, 2)]
private def certs545 : List (Nat × Gap) := [(1,⟨rootFrom (F545*1) (3653509295 <<< 2046) 16, 367, 385, 469, 492⟩), (109,⟨rootFrom (F545*109) (2383984805 <<< 2050) 16, 13, 389, 12, 359⟩), (5,⟨rootFrom (F545*5) (4084747570 <<< 2047) 16, 87, 527, 35, 212⟩), (545,⟨rootFrom (F545*545) (2665376041 <<< 2051) 16, 137, 171, 407, 508⟩)]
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
#print axioms exclude_545
private def F546 : Nat := 0x42e982b93f843e49610c1d135ce64ffd1a9103b770843ab44d4ffcbca3299ee965ea9d9ea9c941b6bc3433bc27225b844b4ae8f7a157d4550de611621d71815a1bfb08f7454d0f7617c24094d744e9d27a0d79a8225e090f058fef0c4a989b2bfe89919a722a42bea361cd45f655f25f46c5b973f66043638f4d83f180a58aca760f2e9a5bfab42ac3ff9d4aab5d12a49f6a66a0c8cb5136d0a2a74e8a9a6ca768f5c2981b902e3379bdae960abc2d6a648626d9d6c388dcdcc7a9f1e8661117a04fbfdb4d0a8b9b48076ec64dcc80d2d4d9d1ad7db9a64e3c029e28ee33f40a913b466aa1bb4312a87c6a9e44fd150127a6a7152655e1d6b456e811661098947f1f402e7dff074642a5f715a6f6b59098a36a35891b5010a92e5fd5f79fd00ebfcd430296385682e0961e7c2af2f59a489aaed6dcbeffff3aa3bff3f8efc334889d3a849236e9d34a63ef0d7fcf88363ce3bdf4572c4732eff0e2245221f5c2cf1c2554c1478ca631478e0bf94c96b133376a0f86c33bb0ebcaec7e2eddfbf2dd332d04bea348d602bc0be5388391cf3dbf1086149bc1855019d678e916595957a64439ad293b1b566ac4f7549746b551fac246c3bdbd3907b42b66d7bfcc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T546 : Nat := 7898436694228513095936
private def S546 : Nat := 88873149456
private def exps546 : List (Nat × Nat) := [(2, 8), (3, 8), (7, 8), (13, 8)]
private def certs546 : List (Nat × Gap) := [(1,⟨rootFrom (F546*1) (2195797944 <<< 2024) 16, 5169592361, 15619032665, 27649362221, 83537784324⟩), (13,⟨rootFrom (F546*13) (3958531038 <<< 2025) 16, 13875934387, 34555455640, 34479109461, 85863863597⟩), (7,⟨rootFrom (F546*7) (2904767644 <<< 2025) 16, 618039947, 31665860215, 1656291565, 84861662142⟩), (91,⟨rootFrom (F546*91) (2618322171 <<< 2027) 16, 8104685097, 23530289834, 24378591530, 70778237227⟩), (3,⟨rootFrom (F546*3) (3803233602 <<< 2024) 16, 16794349738, 74917121203, 10224615657, 45610504865⟩), (39,⟨rootFrom (F546*39) (3428188441 <<< 2026) 16, 25169563357, 42642673929, 51031761776, 86458821179⟩), (21,⟨rootFrom (F546*21) (2515602572 <<< 2026) 16, 7559300117, 19346590509, 27265266586, 69780262669⟩), (273,⟨rootFrom (F546*273) (2267533516 <<< 2028) 16, 14703264647, 47923435052, 14381351631, 46874200213⟩), (2,⟨rootFrom (F546*2) (3105327232 <<< 2024) 16, 34660518421, 80029995705, 8223026684, 18986697839⟩), (26,⟨rootFrom (F546*26) (2799104141 <<< 2026) 16, 24564407965, 83493219883, 2654983217, 9024157954⟩), (14,⟨rootFrom (F546*14) (4107961798 <<< 2025) 16, 8744965945, 32012119628, 21260215867, 77825868955⟩), (182,⟨rootFrom (F546*182) (3702866725 <<< 2027) 16, 42081783989, 77595730123, 14632317361, 26980922418⟩), (6,⟨rootFrom (F546*6) (2689292270 <<< 2025) 16, 12059136871, 48325447299, 15712136331, 62964375008⟩), (78,⟨rootFrom (F546*78) (2424095294 <<< 2027) 16, 15022118129, 31731653269, 30783869976, 65025656167⟩), (42,⟨rootFrom (F546*42) (3557599275 <<< 2026) 16, 37015621595, 71129562234, 31474274689, 60481258555⟩), (546,⟨rootFrom (F546*546) (3206776651 <<< 2028) 16, 3422213965, 10021968261, 29890722426, 87535108709⟩)]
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
#print axioms exclude_546
private def F547 : Nat := 0x6fea1e1f39979e5610efa015b165714fa414822a1c8b4511438f739ee63b4b376c62ff378c7de7451af99c4fd670866f68478f4399419ddc5696df4a15348146f3e40280250a8a76129a6f5876212c8500c9c51c7cf1280e42dad748499687a99c8743463ae9400cd16cbfa4fbde0748c79868ab4ba71535322db0b0b11c1cc6dd8ad8de3eec5266c4abe24eaf32593bb3ebf4a5d16afd646854b032567a6588952a7e77139c6b6de7c7a67aa5e0e8fe74e4ebe8f5426b969c8e2c362fe533afece94f4e3259c88717ef4128c6eaacf6c7af47d1cf70bcff5cad059425fa43a2817dec61353a6dbcc728bf596f3d2e9861682b2862292c3ca2488bd6a8919f381c39318c58ae0dae042d492c5a3ec2a6b711d0dfaf79e764571f757036b632453be3ed8ecbee51aae7d6024e2bcb51a5cb032fc050bc78061390df0edca41b4e6297bc40f38ac04b25e5b8009e8a1a3ba86fbd90c70a435c804ce2c641ba1308a34611cab554fc5ade9da9561c33d0659d5dacddd9b71606215a616fcda01a61129e7149b3f0f68598efa6c9a2c71be8488252d1577e491257952d02877b8bb0f4a1d258a93e98760e99c2dd31ca695facef3b7db11b5c5d51477554efec12ad2f8e2be484e80c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T547 : Nat := 547
private def S547 : Nat := 23
private def exps547 : List (Nat × Nat) := [(547, 1)]
private def certs547 : List (Nat × Gap) := [(1,⟨rootFrom (F547*1) (2839769569 <<< 2060) 16, 2, 7, 5, 17⟩), (547,⟨rootFrom (F547*547) (4151038692 <<< 2064) 16, 1, 2, 12, 23⟩)]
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
#print axioms exclude_547
private def F548 : Nat := 0x342f92bea575c510b6b3869ede329a8187db30532466dc05b44504f639bc94d3b9262ee8d0582b926d72409178b635a86ac8d590b732cc160d73c8f964fc7b2ffe481601d731fe69b6eb63207abc6408479ece136bfa0184fe2738dcd7805d602729cf2478d1b27815d1bb8e089349a0639e520180aaa8d815fad143f97e3fa3ab92369d7474e860b220c417fa82b61faf919c9efe968591d44f5f44a906f9c865bed7409885ef3bc60f1b3b391f35723871d6be2a60163c1c19c234bcca4c8f31994c5b83229f9a727764c70058ea65d7e8df75ecfc16b6ef8abe5ce572e26468d8d3cfa6e735e9851e47cb89448faa256d9c57a0e75212dcc51ee04bfc28e8b894fd110979d91184001caa39a85fe4fce9cbc5c6ba9c359bc8abd7d97601c11b7a105c566b1e4b2348b0dc6bc4ca58bd44be084db1663800112458b66e4468cd9c579e830cb8373a62b056ed4d187e91910ed6306df93f4e63d23cc6bde89ab79634840122d06e3e26a0b78823665f4ff0c216ad04e2eb777fd077c931a7ab16ef7032f40fd91982c4d53da809ceae3f4cb6ec8c5ddbd47333d7d41d4b8b9f9e630dce5e01104d872b7397fc7be68e14df042f6d013ba443be6847240dc93b07674c75169fd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T548 : Nat := 164566592
private def S548 : Nat := 12828
private def exps548 : List (Nat × Nat) := [(2, 6), (137, 3)]
private def certs548 : List (Nat × Gap) := [(1,⟨rootFrom (F548*1) (3878342719 <<< 2055) 16, 4991, 9927, 4628, 9205⟩), (137,⟨rootFrom (F548*137) (2837177355 <<< 2059) 16, 2581, 8020, 1789, 5559⟩), (2,⟨rootFrom (F548*2) (2742402437 <<< 2056) 16, 801, 10847, 275, 3724⟩), (274,⟨rootFrom (F548*274) (4012374694 <<< 2059) 16, 3649, 4443, 7514, 9149⟩)]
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
#print axioms exclude_548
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
end KihelFarey
