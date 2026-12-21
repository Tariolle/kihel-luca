module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F649 : Nat := 0x40743d30a103bf5b4d412593359e98d3f5b1b6647db90d1db13986625eb19d3203a546d2ac65384f00626c08675b7289dd1a57aeb3a3a8058de528aff068e88252fc4452785c92000dcdcd1c993d301d2334ac25385f1c422803c4d3dc48e9073e2145f2dd148eb4c59afb3f2d96598f068ebf82a6c4ec60fecb66116444d9aeb4e577f46ee4cf582413bf855d84310b0856db1f9d999fac4422317bd3fe57f3b8b94800d45cdeec275791a6cf69317bff728c74449fa3c8ca1ece701a2e135608eeda2e7e6a072f78c57f8bf5fbcaf2796062eec7514e0397820a3151f16cc1a158cc4a08db29b9a3d5fadf8a08f7b5dbe5e6cfa2584f6f03e31cd904a134a26c9a132d2a6ad04c5b7ab62b109105adc95aeb4077bb1da626d999a9f0b39d96716de0ff259d3f9d946dfc5b5e0fa66a4e513be4cd87069ead0d80744c6ecd4ed5ee866270b7c87346559be6d8880290961a968cc54e9401799408ba09a88fa02ae1e3cb3a039777ead31a6e4b53394f05f95b21dc57a9fbc2c93e46a13dae6e948f7642cdf815aa1d25c92c7f8dceedfbc6e402450b20231326fb9a886c7a386bca471a9bf92a6a844a24e3c2dc75b0fc6b87181dd0662a526d2bb8066e6b46eed6cb8f931b18996a35c9b6adea243d2533799354355574b810c73149a4397422ce62afb19f9b22cdca3468fa5732dc67ecd0d78372176dd08975072f36aef42cd75e4001fe6cca3d17aae85aa870cb0a6787d4336e64d428fad62c68de5d40ecc51dcdffc1d5f7c41ac1cf444c7e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T649 : Nat := 421201
private def S649 : Nat := 649
private def exps649 : List (Nat × Nat) := [(11, 2), (59, 2)]
private def certs649 : List (Nat × Gap) := [(1,⟨rootFrom (F649*1) (2155088025 <<< 2526) 16, 96, 613, 13, 83⟩), (59,⟨rootFrom (F649*59) (4138386305 <<< 2528) 16, 161, 380, 186, 439⟩), (11,⟨rootFrom (F649*11) (3573809185 <<< 2527) 16, 41, 433, 25, 264⟩), (649,⟨rootFrom (F649*649) (3431368653 <<< 2530) 16, 205, 642, 38, 119⟩)]
private theorem check649 : (certs649.all fun (r,w) => w.check (F649*r) S649) = true := by decide +kernel
private theorem sBound649 : T649 < (S649+1)^2 := by decide +kernel
private theorem matches649 : (certs649.map Prod.fst) = cores (exps649.map Prod.fst) := by decide +kernel
private theorem T_eq_649 : divProd 649 = T649 := by decide +kernel
private theorem fact_649_checked : F649*T649 = factorial 649 := by
  change F649*T649 = factFrom 1 0 (600+49)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_649 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 649) : factorial 649/Q+1 ≠ y^2 := by
  rw [T_eq_649] at hd
  exact exclude exps649 certs649 fact_649_checked (by decide +kernel) (by decide +kernel)
    sBound649 matches649 check649 hQ hd
#print axioms exclude_649
private def F650 : Nat := 0x3ecec42ff44c3ac7e492bdcca34f4d763505d2e4979847c6ddd4b303271a5b8d458fa95a5bdd8cf6e65d3ba155d6db85647ceeba9fba07e2e63cb3bb96d5cedb79561ac052e6dfdcda1cac37e1271496c5f1f736b5df5d0e728a1b2b4e09f1dfc72520fd1145981b7b3e78127b6dde36316d3e9016d8c689af4c0a64328aaface0f444a1f858f8391a9743adc6ecb8625221be4538119866b5cc636c179b8332d37b2aa0660ec28da519e6f46183fbf9862e56dd7a8d50385361172168bcd7926241ff0271a4e947b602335a8b27a2964c3a94571b1d3f95227a41fb84f5482ade5a8dbcc2bd831aa3a2d72a3034bbee5814c0d71190cc1db849320d8e6e620ed4e2c963aea5232bae488e2633c2934a9156aa0af7fd4b28614cfc4ef20b6ac5b2d04cf64e45831a1ffca5b3a72d4fbadfae8b9427c9f7a4eb6bc31531e13bd887187cc721aca7ec03492dad403003430543904ccbe174ae42c5d6fcfdac0c85178290a46056c5f79d79961433170dcbf5383ccc639fa9ff4cbc49dbecc41c1b9a1a78d5368b1e1a2917410abedadc8ff9386f0a782ad6be4bb4ef13ef4d5ac5ba11d8f9fc21ab38f4bb9815a9938e72ec1e917be2e3142d62d09bf37deb1273a17962d9f2a3d73ba3d765b09cfe6544fa5ee83245fad982ffc2723da58d2996eb66125933086db4ee38851cb58b971722ffb3996edca4bf3c80e8f008ae52d74808550e44b47d09ee1c4b6602557e6b19483879f9bb39450c745a85806a9ff2c48704e2ab6c15c5d0b709530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T650 : Nat := 75418890625000000
private def S650 : Nat := 274625000
private def exps650 : List (Nat × Nat) := [(2, 6), (5, 12), (13, 6)]
private def certs650 : List (Nat × Gap) := [(1,⟨rootFrom (F650*1) (4254771621 <<< 2511) 16, 56689237, 213298614, 47441703, 178503893⟩), (13,⟨rootFrom (F650*13) (3835199311 <<< 2513) 16, 65835891, 160952788, 110986840, 271335909⟩), (5,⟨rootFrom (F650*5) (2378489644 <<< 2513) 16, 33500330, 39073739, 210466959, 245482090⟩), (65,⟨rootFrom (F650*65) (4287883184 <<< 2514) 16, 18741741, 246808703, 11479619, 151174316⟩), (2,⟨rootFrom (F650*2) (3008577866 <<< 2512) 16, 9409871, 14670199, 168794619, 263154580⟩), (26,⟨rootFrom (F650*26) (2711895440 <<< 2514) 16, 2465837, 11706098, 55819012, 264990275⟩), (10,⟨rootFrom (F650*10) (3363692312 <<< 2513) 16, 30033587, 30294970, 254086883, 256298207⟩), (130,⟨rootFrom (F650*130) (3031991276 <<< 2515) 16, 32236384, 225253727, 12588447, 87962552⟩)]
private theorem check650 : (certs650.all fun (r,w) => w.check (F650*r) S650) = true := by decide +kernel
private theorem sBound650 : T650 < (S650+1)^2 := by decide +kernel
private theorem matches650 : (certs650.map Prod.fst) = cores (exps650.map Prod.fst) := by decide +kernel
private theorem T_eq_650 : divProd 650 = T650 := by decide +kernel
private theorem fact_650_checked : F650*T650 = factorial 650 := by
  change F650*T650 = factFrom 1 0 (600+50)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_650 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 650) : factorial 650/Q+1 ≠ y^2 := by
  rw [T_eq_650] at hd
  exact exclude exps650 certs650 fact_650_checked (by decide +kernel) (by decide +kernel)
    sBound650 matches650 check650 hQ hd
#print axioms exclude_650
private def F651 : Nat := 0x3ff5d1ffc69a8f2a1224b61e1435c416e1782663293fb5c07817da1dc45e06098f0ae41c3579028efe1a964558763da6fac3527c19b090ed33ee9a0ed0cfe12a9da907ad46423ee20b7853253bdaea8bb9d1c2c43e5bab7db73aefc5af7940d5cec35b0ab878d7969c5d1b62b2ea3d02ee234a9bc796492a43d0ca8bb9e5118fcfbe5cab4a6c39c19d8589799663b77fa09e58661547e3712f320c98455db6c95c46e19502c40864725e7be21ba8ede4c4ef762e5ae7bba706fcbdcbcfbddbffdbcea9db5c2cc72ab0419706d773019928f031ed8e76a47168c80153419ccf7e950460e7bf7ef6360296faa8cd9877ddea769be54a21df7382879def70c2bfe269cd7802d893c510774c2f27eb415335dfb8874e13dfe2ed33171eb85a630eb433dda1f04220913fb30c1c40eb5f5d73178821ab670c1f530cc9adae728a2c886919b97b67d9470a1c6ad5a4e6f2e47eb75f504db6def779370ffba409acd6539a0bf222300195b06078281577eca53860f89778fafa2fbf7bf0bb4f2667349b43ac49a9162d8e868745342131f33735b2c4d2e909f0485514c8d08084d7fa775b11ec33af382faa10b4741a019271a975e66fedd501dce39c216aaa64d3aef99463a2598dcbec8f0f979399b4eb47b402b9c313031c9a48740473226c132182bc23cf37dcf0c3cd57201c72f1c1b06899d5614f50ca4b5314f0ec410bfbfede3ba20db7b7dda3c90bcf00d911f99b8a3d3f86d07fdcbc421d5cc7dbc8a3a533d8f07ee88ca23e1bac53b56db819a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T651 : Nat := 179607287601
private def S651 : Nat := 423801
private def exps651 : List (Nat × Nat) := [(3, 4), (7, 4), (31, 4)]
private def certs651 : List (Nat × Gap) := [(1,⟨rootFrom (F651*1) (4293632817 <<< 2525) 16, 211159, 213179, 227989, 230170⟩), (31,⟨rootFrom (F651*31) (2988241973 <<< 2528) 16, 96472, 168933, 240053, 420359⟩), (7,⟨rootFrom (F651*7) (2839971164 <<< 2527) 16, 186916, 320085, 115877, 198434⟩), (217,⟨rootFrom (F651*217) (3953072559 <<< 2529) 16, 67450, 172281, 132271, 337847⟩), (3,⟨rootFrom (F651*3) (3718395094 <<< 2526) 16, 42278, 400709, 23203, 219917⟩), (93,⟨rootFrom (F651*93) (2587893461 <<< 2529) 16, 102013, 380759, 27801, 103766⟩), (21,⟨rootFrom (F651*21) (2459487174 <<< 2528) 16, 15015, 342572, 6698, 152817⟩), (651,⟨rootFrom (F651*651) (3423461259 <<< 2530) 16, 229949, 326050, 149762, 212351⟩)]
private theorem check651 : (certs651.all fun (r,w) => w.check (F651*r) S651) = true := by decide +kernel
private theorem sBound651 : T651 < (S651+1)^2 := by decide +kernel
private theorem matches651 : (certs651.map Prod.fst) = cores (exps651.map Prod.fst) := by decide +kernel
private theorem T_eq_651 : divProd 651 = T651 := by decide +kernel
private theorem fact_651_checked : F651*T651 = factorial 651 := by
  change F651*T651 = factFrom 1 0 (600+51)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_651 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 651) : factorial 651/Q+1 ≠ y^2 := by
  rw [T_eq_651] at hd
  exact exclude exps651 certs651 fact_651_checked (by decide +kernel) (by decide +kernel)
    sBound651 matches651 check651 hQ hd
#print axioms exclude_651
private def F652 : Nat := 0x19c57df0fcfe548d967842e63769eed41685d0ee5412b5ffc2ce3e1634bfab2f9bd71c63dbe877faddef6c94cd3bc7ffc0567912bb9095d0b7c3a72f38137fe1d3b1a031e1bdc06b04cda582b55b98931e2971d327675c9e0d5787754c472dc23bbc582c0bb00405d30cff409e2ebd9777f9f2c6fc3c9b347e98c6ec29fcd87da61c15ec045a30df54df2b1c48c9d2441586af0bcbf55813eda7bc30c51c12bb68b009ee66a2654b7cfcaac09c855d047a206824724738a1940dcc49fe79dfbd8eb09eb136460ef2b06d5add904bac27a7fe6750dfd435b59c442d0e6f31d7cb6c182c2834ba8c164da59aa35ff83913594254d334e2a87c21094e997071c166f4b2f641f4b22b91a20b43946146adb7684d9f3d812f123f249974f4ec481fae25716ead4a89191e49c54ac220e413568f9ae4e4bf59511ae84438732028d2461ae026868e34299d5b3796e75b4fe0653a51edf6478f0f3bb70edb1685f40d518f081cad98a7d01cce01a420c07af68b071fccf14b3c51b6e1ae38036511e5b082921f4fbe097eb30d6f7aaf20b237ccfea024c817833b688434d1b9de9dba42cbea6bf85733dc14eecc81a0502161057f7d80470b1121bf114e0b4f4619c8b31b621762e6f1f5b68cacfce3bc7d2b5f0cb7bd63abd4070f107efb42eccc43c48b9f0b3e45704e12d9a141e9fa063bbd48b8dee2269f943f4e9766d83bd2ee00475d954491e273df74aeb0a39d278cbda13f1f39bca6571bcc7ce5dfc1abe1ec062af118bdf49e6f8133e8d83a0f8a0c7b440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T652 : Nat := 277167808
private def S652 : Nat := 16648
private def exps652 : List (Nat × Nat) := [(2, 6), (163, 3)]
private def certs652 : List (Nat × Gap) := [(1,⟨rootFrom (F652*1) (2725456950 <<< 2535) 16, 120, 323, 6107, 16438⟩), (163,⟨rootFrom (F652*163) (2174769061 <<< 2539) 16, 1527, 1891, 12388, 15341⟩), (2,⟨rootFrom (F652*2) (3854378182 <<< 2535) 16, 1024, 9897, 1433, 13850⟩), (326,⟨rootFrom (F652*326) (3075587901 <<< 2539) 16, 2211, 5425, 6331, 15534⟩)]
private theorem check652 : (certs652.all fun (r,w) => w.check (F652*r) S652) = true := by decide +kernel
private theorem sBound652 : T652 < (S652+1)^2 := by decide +kernel
private theorem matches652 : (certs652.map Prod.fst) = cores (exps652.map Prod.fst) := by decide +kernel
private theorem T_eq_652 : divProd 652 = T652 := by decide +kernel
private theorem fact_652_checked : F652*T652 = factorial 652 := by
  change F652*T652 = factFrom 1 0 (600+52)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_652 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 652) : factorial 652/Q+1 ≠ y^2 := by
  rw [T_eq_652] at hd
  exact exclude exps652 certs652 fact_652_checked (by decide +kernel) (by decide +kernel)
    sBound652 matches652 check652 hQ hd
#print axioms exclude_652
private def F653 : Nat := 0x1a9c1caa6a2276e1e30654b1f77570b8ce28d19be09443420298a07b28d53b4e4af53faf7d5416d3e9d021325ffd5dd4b2a44e344a1d2f491a49c2404442d1e5526afef220a5db0ead0949c908fbc13a9f75249fdd0706594e624b5e92914495c1c2a80fa39de8fd933e330160630e7ec29d4b015671b83c53a6fd60e14012f0db9da6d86437ffa74cfc8b0de0f9cd5f701ca3071487036648bd668af091d12137fd3fd35b4a85ba65bfad3aeb45d774b825247d39ac18d7a5462fa242bf66d75fde267505b83629b467b3cdc268131778ce60e56d49f788548b64a057e2c234b15c8106101e898e647283be487eb4cf49f02e44753697fd95a2bd874c2a37fcbf04cd8ed6bee0468f7d68ba4fb936bc9e2bf1899cf6202b6d09541af6e4c5e05947a86e29144d10c40d4c114fc6d435cafc17a6e68105ff62047673ea87a7ba1a4a7f2de3c9f0ebda72f6bbc24a427bc7d3b7b9a803c50f672eb881f469df596938ed0fcc2595c0e1a309b3806b678ea9b4453998c00a2eb25b6d4c44f75ad7fe9fbe0917b1eaed7ab5620c2598d577c97cae95e7076a7d05fdaf485e2d2e71ada7705536fab129bfef9e1fe11c30bee5b2d3818cb3bf8ec5e73beb5d6b65f48b54262a00c992bdf9c64a905159231278ea3a9a931b3f6d49672f7d8a871e68f72e78df7b29bbf048843be25176301e506fb8d3e89f9239763cf998e89c41f9e717e71061480a66c498fa5d09f391d6a5833050db0cedac4131ba106b2f52401a27de3d452ca8cfdd73370f54a22eecf46d98aeb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T653 : Nat := 653
private def S653 : Nat := 25
private def exps653 : List (Nat × Nat) := [(653, 1)]
private def certs653 : List (Nat × Gap) := [(1,⟨rootFrom (F653*1) (2769432476 <<< 2549) 16, 24, 25, 1, 1⟩), (653,⟨rootFrom (F653*653) (2211553211 <<< 2554) 16, 7, 17, 5, 12⟩)]
private theorem check653 : (certs653.all fun (r,w) => w.check (F653*r) S653) = true := by decide +kernel
private theorem sBound653 : T653 < (S653+1)^2 := by decide +kernel
private theorem matches653 : (certs653.map Prod.fst) = cores (exps653.map Prod.fst) := by decide +kernel
private theorem T_eq_653 : divProd 653 = T653 := by decide +kernel
private theorem fact_653_checked : F653*T653 = factorial 653 := by
  change F653*T653 = factFrom 1 0 (600+53)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_653 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 653) : factorial 653/Q+1 ≠ y^2 := by
  rw [T_eq_653] at hd
  exact exclude exps653 certs653 fact_653_checked (by decide +kernel) (by decide +kernel)
    sBound653 matches653 check653 hQ hd
#print axioms exclude_653
private def F654 : Nat := 0x4122d69236b825f43dfd345ad82fae67d4887cf8d4ec572e0b6ad037d9709919a1d3ee334660e25bdb2b581eb5b8390b886e8c8276f2cbf09f77c064ee3313b8cc8210a39bdbfc106e9ed6ec74391bbeb8e109fd97c3675a2b63f767c939320c85a8c6dd8342f9444e64f8608e0ae16f74aed22e6a479d10f0e8b002781271562f965ce75d3b13cecfa1b3bae188d5d834d8cd0d675339e2df1651b7fd58c06c50df51924443018d3da5c8ff93a84235bf05f8377644889cfe03d9a2ce736f1b56324d1a0a3cf929c1db47cfc296e1d28891f09b681c2dce441c67c27be5202e97c5a59d51bacbdc3d1f8efe43342816440ce8f3b6548d92a4d437f604433d99e283576d901d33abccd1c3c742096e985b794b7328fd48788e47618ac80cc3538059ff4f619298b46b89e2091bc351ee3ec3ff1a92642378f954c1d16b196b51fc7312840435d79937bf1c1218012341902cb07867311506af461976a8279bad840f70fe6e8b27a931f276c0cb4f283099482c129e2ec542fb5b33f7e08bfccf076ea4121465667f10b680bba4a7f7ff2e22cd0911ee6e7df6fb88200e7056397e0701ebdc7fa13c26a9b44ccca9bb897e06f66044460877dae12447204e64fec876b14f99734dddf7930cb4b4aae62d017bf6a2137d5d8807559e66c8082e7cd16de330d244ae69d0c32e4004e204d803fe46d4ec83c6763372456ec7e0e53b905061e329452cd453b7421d337d12f1e81640b57caaf4624810780a9606cec2e2f8fe9e78a898cd5608c881bce9402a872d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T654 : Nat := 182940976656
private def S654 : Nat := 427716
private def exps654 : List (Nat × Nat) := [(2, 4), (3, 4), (109, 4)]
private def certs654 : List (Nat × Gap) := [(1,⟨rootFrom (F654*1) (2166460174 <<< 2540) 16, 147222, 408245, 53993, 149722⟩), (109,⟨rootFrom (F654*109) (2827313532 <<< 2543) 16, 85535, 130904, 200579, 306969⟩), (3,⟨rootFrom (F654*3) (3752419094 <<< 2540) 16, 98579, 135385, 248933, 341876⟩), (327,⟨rootFrom (F654*327) (2448525344 <<< 2544) 16, 9291, 27497, 137660, 407409⟩), (2,⟨rootFrom (F654*2) (3063837361 <<< 2540) 16, 33949, 216573, 46354, 295709⟩), (218,⟨rootFrom (F654*218) (3998425142 <<< 2543) 16, 295779, 409517, 184739, 255778⟩), (6,⟨rootFrom (F654*6) (2653360988 <<< 2541) 16, 33927, 82078, 149659, 362063⟩), (654,⟨rootFrom (F654*654) (3462737748 <<< 2544) 16, 69905, 95561, 276631, 378158⟩)]
private theorem check654 : (certs654.all fun (r,w) => w.check (F654*r) S654) = true := by decide +kernel
private theorem sBound654 : T654 < (S654+1)^2 := by decide +kernel
private theorem matches654 : (certs654.map Prod.fst) = cores (exps654.map Prod.fst) := by decide +kernel
private theorem T_eq_654 : divProd 654 = T654 := by decide +kernel
private theorem fact_654_checked : F654*T654 = factorial 654 := by
  change F654*T654 = factFrom 1 0 (600+54)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_654 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 654) : factorial 654/Q+1 ≠ y^2 := by
  rw [T_eq_654] at hd
  exact exclude exps654 certs654 fact_654_checked (by decide +kernel) (by decide +kernel)
    sBound654 matches654 check654 hQ hd
#print axioms exclude_654
private def F655 : Nat := 0x43c5adcee984dd2960df3921c7ace7db38c3fc39c957b3fb6bcf25d841ac574f96d485ef236a0be929179cce0fa8188c90ef492b118f5b29ee4bdfa5fe8fbd7058de34416c2eb896041e1a13520d615ce975fe2ddbfc3eddb1a8d61b65970804c759f6a7066561dc91bb56f16ebab8fffdf505d14f2728697fb72e90e05fc10bdb28da3a48296e6eff2e661ff494f04c4696f4c52fc6f291109e72f054b8cd55cf76616e0dd61bc415fe93662de038802cba5f33d514836300874be393c9be83b5c47697dfee978d8ba088900e1a3b8b1fb0558b41753fe02496e3e0b7df2ca2b412cfff7fec9a4450b6a5edddcbf6f0455d9d8e9494b097c58dd7d4d295bfc8bd229f999e076a86dc5bff89fa0a01737f2b427516f42f7eeb2122c58ae2f3b4c49b72ba8b7d0b7ed36b7a80863b88a56d03441de127faa4a39277e2650e34f1857e9bb28bde516e6ea3d10cab00b73e59ef701224b1714075db54d3b35d2b395434cdd23f1c8330fc088e1bfd1b51730e64333a303bfc6ccfe9115d68eb5f015e6cdc6493133f03dcaca30503557de53bd4921bf56a543019904a19351bd8f8c333d3257d899499c13a22b75499a9d76403c22cd56ef0c53dfaad372ea3f24db969ca39bcc595f0aa36fb9105445fe16b6066e3472b9ac71d0c09d8ea24958d38f0574cd860e3fe23a28b2b15b25240bfb3bfd6749efbdbbf528eb68023a34ea1f9efce8ba6125b6000ddd17f346a27997afe3bce179f95e12b4967a92bbfdc708a13b68ee7fe2d5451106f95f4802e0b2c0702e4e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T655 : Nat := 429025
private def S655 : Nat := 655
private def exps655 : List (Nat × Nat) := [(5, 2), (131, 2)]
private def certs655 : List (Nat × Gap) := [(1,⟨rootFrom (F655*1) (2209864357 <<< 2554) 16, 389, 408, 430, 451⟩), (131,⟨rootFrom (F655*131) (3161631705 <<< 2557) 16, 199, 209, 617, 648⟩), (5,⟨rootFrom (F655*5) (2470703462 <<< 2555) 16, 535, 622, 123, 143⟩), (655,⟨rootFrom (F655*655) (3534811706 <<< 2558) 16, 365, 549, 244, 367⟩)]
private theorem check655 : (certs655.all fun (r,w) => w.check (F655*r) S655) = true := by decide +kernel
private theorem sBound655 : T655 < (S655+1)^2 := by decide +kernel
private theorem matches655 : (certs655.map Prod.fst) = cores (exps655.map Prod.fst) := by decide +kernel
private theorem T_eq_655 : divProd 655 = T655 := by decide +kernel
private theorem fact_655_checked : F655*T655 = factorial 655 := by
  change F655*T655 = factFrom 1 0 (600+55)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_655 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 655) : factorial 655/Q+1 ≠ y^2 := by
  rw [T_eq_655] at hd
  exact exclude exps655 certs655 fact_655_checked (by decide +kernel) (by decide +kernel)
    sBound655 matches655 check655 hQ hd
#print axioms exclude_655
private def F656 : Nat := 0xa4a23788e2d05baa9b4160d22d89a6b0a12876cf1701b06710da06be7932b220b89741c8375f5604e133757e011a4a57b1e4b0808e0475497086dad134cdaa875049ce97f6117afb371cb0f7f0bac2a672d6eac7101243371ae8752efc46886caaf2ac658813df701851e0af3c2c92ee2ee1338685b6ecac8ec36e6f84aa08dcff275460acaea31ddecbba391c5b59d265a36eeef892e1d05f8d2c79a6996da1d492cf30e7e618fa6902794926924e17dc18214f794eee52d336459b4493bfc46fb5ce43cdcef345b6e3dcb69cbfcf84cd9e91f74a67201054562ee9a283119622c4a7d2553b1fe051c9abad2743fd36bdd1bd2caf13bb8bde7ad1bf1b275fdbec3b413fefd3ac467bdacbf63473616734873e1d11ab15a39f18d05c5c707151b31cdb1363e0ede828db04dc8f8091fdfa2cc0fd19fd4aa0cf720919d29a484718afecbc0905e21187c0e4235b990b6d001ce4f3d80a237c398df76772c10305b4fd89162b51259001588a9f11ad62be60fe0abe01fa85c66e258b7e4ee6fda268b3b69ec49957e50d95116e7d6e98dab866e862bed64bdd3377603f06af04876571ee3903c23021cecab21d076597a8700832bbe58fd0a5556a3a897782a29f507fdbac3f90d773fea631ab8ecfc611f5c373edc5c3f579d25c81bed42e0aaf6d493fe2d9be80f91af4a839bebb332bde4b46878c3f53f4e2780b972506ef6db087fc264d88ea94c0451d02e1edd637e37fed31eb9c44d3ee051c378f7c05b2c83adb2a980869e89417dd9e0fea4fc7d672190ece00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T656 : Nat := 121484031819776
private def S656 : Nat := 11021979
private def exps656 : List (Nat × Nat) := [(2, 20), (41, 5)]
private def certs656 : List (Nat × Gap) := [(1,⟨rootFrom (F656*1) (3444285910 <<< 2544) 16, 3306816, 10726703, 570959, 1852086⟩), (41,⟨rootFrom (F656*41) (2756773824 <<< 2547) 16, 1395970, 1944609, 7406359, 10317179⟩), (2,⟨rootFrom (F656*2) (2435477924 <<< 2545) 16, 8748617, 10590755, 501830, 607497⟩), (82,⟨rootFrom (F656*82) (3898666931 <<< 2547) 16, 9227675, 10246069, 3527604, 3916921⟩)]
private theorem check656 : (certs656.all fun (r,w) => w.check (F656*r) S656) = true := by decide +kernel
private theorem sBound656 : T656 < (S656+1)^2 := by decide +kernel
private theorem matches656 : (certs656.map Prod.fst) = cores (exps656.map Prod.fst) := by decide +kernel
private theorem T_eq_656 : divProd 656 = T656 := by decide +kernel
private theorem fact_656_checked : F656*T656 = factorial 656 := by
  change F656*T656 = factFrom 1 0 (600+56)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_656 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 656) : factorial 656/Q+1 ≠ y^2 := by
  rw [T_eq_656] at hd
  exact exclude exps656 certs656 fact_656_checked (by decide +kernel) (by decide +kernel)
    sBound656 matches656 check656 hQ hd
#print axioms exclude_656
private def F657 : Nat := 0xac9c49c43abf8de1f9d01f11ca13ab0a22a55b4347c5e8ece7dcaa26f2b4a9fde807fc40f4b444755cbfa811da24514ceb91ba69fb4650ba11b7c208edf4046d917e3eed56da9682df745a52b7893142febe35bba6fc7010058103de653daa2d331b3a0824252489d83fa9c3e66ddbffc4c1890fdf6cecf05251438107d097933ae43e471004974dba7261cbcb4197d3044eb224d3730850a7f976a6c3794ab647e18b2ece3284cf2f032f2e3c26ae1a2aa0142f440eae1ed9c0b81d47459b54e23214302be3b85725f462d4d160e81c503511c3bd00f437e2ecfcb619628a2e83e8beea86dff3e1a2d5b219ff242870ed03d38cbc9848bdaf5d70b8667ce0d5d3251429f7896b3c2210dab14d537da980fedfdbf21274026f6d94ef2a05cdf668a52417d5e8222c60a402ab808ac94a69db3cbdcc014e5ded9024f46217912ae85333d40a8afa851e7c1b63b0fb294320adea8d075436f8a2938ebd322e9754f0cc089412b760b369ead7e6481e46d9655b0cd2c60589f9b4a783474ce05829d713a3116733d7fb7ed02ef39e94ed7135e9f08cf96d166a381a9ba0fff71ec1c7d65f94cf3634be3169580b549f1484b299cd726ce22690bb78a6ee8493efc6e97a9084fb2cc62118f8638480a40308aa97a725307adb78d41746b925a625ed76086c79d4560c558d884ecaae2602e1eed6a06e293fee268ac6f030c067cf565a0b81e07443b3d61542620242797c6ac24da63026d8ae2da6767fc88a13cad80e4d0b9b2af7cc94e6c74476880df6363bec31744efe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T657 : Nat := 283593393
private def S657 : Nat := 16840
private def exps657 : List (Nat × Nat) := [(3, 6), (73, 3)]
private def certs657 : List (Nat × Gap) := [(1,⟨rootFrom (F657*1) (3526740334 <<< 2558) 16, 1879, 2675, 10927, 15556⟩), (73,⟨rootFrom (F657*73) (3766560327 <<< 2561) 16, 10699, 13382, 7457, 9327⟩), (3,⟨rootFrom (F657*3) (3054246722 <<< 2559) 16, 7893, 11023, 7951, 11104⟩), (219,⟨rootFrom (F657*219) (3261936929 <<< 2562) 16, 533, 7983, 755, 11308⟩)]
private theorem check657 : (certs657.all fun (r,w) => w.check (F657*r) S657) = true := by decide +kernel
private theorem sBound657 : T657 < (S657+1)^2 := by decide +kernel
private theorem matches657 : (certs657.map Prod.fst) = cores (exps657.map Prod.fst) := by decide +kernel
private theorem T_eq_657 : divProd 657 = T657 := by decide +kernel
private theorem fact_657_checked : F657*T657 = factorial 657 := by
  change F657*T657 = factFrom 1 0 (600+57)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_657 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 657) : factorial 657/Q+1 ≠ y^2 := by
  rw [T_eq_657] at hd
  exact exclude exps657 certs657 fact_657_checked (by decide +kernel) (by decide +kernel)
    sBound657 matches657 check657 hQ hd
#print axioms exclude_657
private def F658 : Nat := 0xabd320b88ae885d3d2d0b9640e84e88a5b1f5f716bba1e55f5efd113387f663f32e182452338d1cc04f3ab65887d0aaa264ef19d70fcf8ba07e78bbbe0c7873261d6c18b94ff2f66a02b586995f346426cb8116eb1c49ab9a0b330ef6c32664757de960ea3b83ff4e19e87f645378ac1d5b9516644e9e10107e0e9031a8bf6fd5874891b19bdef43f02c0ec64f0824000b3a34e940bc5ecc189213e9ab0b1267ba4329613497de5f976ad660e1d368727c5ec0f2a6800614d0716eafe993176eb757425f7b2a546a89eabc3b92875e753962457714e677669df68a39e9da17326a9f54d7a9afd52d691f86ecf2599f5d1a6123990d7a8fccf7ce1a22bdd44bc09d86ca587ecb5d5e6a799f8ba4a751e9077ad6236239386fe9d3711f2aabd7338d3bfc3cf29ae770cc4059ad4c3bd86d7e3832b81c53dfce4df4e988799d456ee76cbcd43b602062fd8596d7fd23bbe989efef8f05dbd51d93d105ffd85c39c285da84c9f3b9984382b929171914f437446c6bd7aa4c04471dfc30f1fccc36fce04b8d9a482b397d320b57d5920c8eddda3464026016cb1da80b9b75bfebb2333cd2529bd81db3c03b502e97bbeeea6038482abf5758619a8a17bc4ad8bc966aec1488999e11aa6817b1de2e55c276b10f56a20534fcd3545eaf9c7a4a2471f9a5722c6cee911ff1f04116283c31c0960df5ca2819d92676e45403146220e1fb93f084f17450d28f9e4a2e3ae1fb51bb32ae54c6beba7e7ea0642e96072fc7c8021a76594d8ac36407fe2c3de4f5a2fcb1c5dbcc0ae9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T658 : Nat := 187457825296
private def S658 : Nat := 432964
private def exps658 : List (Nat × Nat) := [(2, 4), (7, 4), (47, 4)]
private def certs658 : List (Nat × Gap) := [(1,⟨rootFrom (F658*1) (3518703707 <<< 2558) 16, 13283, 19111, 295410, 425023⟩), (47,⟨rootFrom (F658*47) (3015377158 <<< 2561) 16, 159979, 167262, 297289, 310823⟩), (7,⟨rootFrom (F658*7) (2327403737 <<< 2560) 16, 36103, 378419, 13869, 145370⟩), (329,⟨rootFrom (F658*329) (3988969034 <<< 2562) 16, 67917, 410681, 15425, 93272⟩), (2,⟨rootFrom (F658*2) (2488099253 <<< 2559) 16, 211084, 394813, 215629, 403314⟩), (94,⟨rootFrom (F658*94) (4264387272 <<< 2561) 16, 90524, 257729, 63425, 180576⟩), (14,⟨rootFrom (F658*14) (3291445930 <<< 2560) 16, 41202, 132817, 94723, 305345⟩), (658,⟨rootFrom (F658*658) (2820627054 <<< 2563) 16, 147206, 182817, 280965, 348934⟩)]
private theorem check658 : (certs658.all fun (r,w) => w.check (F658*r) S658) = true := by decide +kernel
private theorem sBound658 : T658 < (S658+1)^2 := by decide +kernel
private theorem matches658 : (certs658.map Prod.fst) = cores (exps658.map Prod.fst) := by decide +kernel
private theorem T_eq_658 : divProd 658 = T658 := by decide +kernel
private theorem fact_658_checked : F658*T658 = factorial 658 := by
  change F658*T658 = factFrom 1 0 (600+58)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_658 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 658) : factorial 658/Q+1 ≠ y^2 := by
  rw [T_eq_658] at hd
  exact exclude exps658 certs658 fact_658_checked (by decide +kernel) (by decide +kernel)
    sBound658 matches658 check658 hQ hd
#print axioms exclude_658
theorem band_649_659 {n Q y : Nat} (lo : 649 ≤ n) (hi : n < 659) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn649 : n=649
  · subst n; exact exclude_649 hQ hd
  by_cases hn650 : n=650
  · subst n; exact exclude_650 hQ hd
  by_cases hn651 : n=651
  · subst n; exact exclude_651 hQ hd
  by_cases hn652 : n=652
  · subst n; exact exclude_652 hQ hd
  by_cases hn653 : n=653
  · subst n; exact exclude_653 hQ hd
  by_cases hn654 : n=654
  · subst n; exact exclude_654 hQ hd
  by_cases hn655 : n=655
  · subst n; exact exclude_655 hQ hd
  by_cases hn656 : n=656
  · subst n; exact exclude_656 hQ hd
  by_cases hn657 : n=657
  · subst n; exact exclude_657 hQ hd
  by_cases hn658 : n=658
  · subst n; exact exclude_658 hQ hd
  omega
end KihelFarey
