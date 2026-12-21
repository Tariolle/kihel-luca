module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F549 : Nat := 0x6f4dbff0114cc87a2735f8c631fe36607872a6289b1d1f4dcc5fab0b9a23cfb57d939edb0235c24e67e868fd47096906a709981eb25e36a3768be2a0a7c588479312390c6d355d8546ce0cf79cadcb48b256c1baf4c0c2f64871aba36179c8a2949a2c0eb83217213028874b66712b6b7fe07bf06676b32773da8bc848258e8bd2289e21a4d0c0ae9487fd4682e07ce371605198b026e354ecd47a1f53e68a458c2c5e569123ff7e435de62d0555e85d14c3453cec18b42b42304df030cbbcb98b836a1b8961a83154c706ff21476a942cf0062c2501707e69ed97e74ba1ee479acdc57716f13d0412ab3f69f1dd6f713d65e842408f2a0e6a43e89767ace41eddd958a830c3cfe9156b4f5be9072e52b62f2a8d9c285f3d4a3fc9f66894f08b0386c88822dfd30186fa899e75e9f2921698389b23f67e103949591117f5947d74331b4b73dd7f66c116c573049a26325d5f602f6a1114181d6b8abfd18eb71e181487744f35bb4558fa186ddfd3a0a767e5ea92525cd6466ed6bc5a5523624783f6855ae60f0bdf87cfb9f5eaf98daaf97e4f1cd74a6156351e3e942efbb1e0d3d999500086d581634eaa15a0b955dc3bd0261405bae7b8e4dc1a035488f6f20dab5c3dba19f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T549 : Nat := 165469149
private def S549 : Nat := 12863
private def exps549 : List (Nat × Nat) := [(3, 6), (61, 3)]
private def certs549 : List (Nat × Gap) := [(1,⟨rootFrom (F549*1) (2832009455 <<< 2060) 16, 8677, 12781, 74, 109⟩), (61,⟨rootFrom (F549*61) (2764837616 <<< 2063) 16, 1485, 3571, 3946, 9489⟩), (3,⟨rootFrom (F549*3) (2452592132 <<< 2061) 16, 3694, 7925, 2387, 5121⟩), (183,⟨rootFrom (F549*183) (2394419613 <<< 2064) 16, 5587, 9281, 7591, 12610⟩)]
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
#print axioms exclude_549
private def F550 : Nat := 0x17fb806deb0056ac0824042223d91e79bde818243b16377277085bee31900821d4025fb9a35a999fc4ca3947a181a9fabcfb663649bcf9b75fab752cded74ca9fb43b3ec7f6597c6057a6ff0b20d8f397fce62d7fa5765e0285511efe119af9a9a3395ac5e4e4b78da68ebc7d32876eb52291ff0f0b935c3ab55d92abdd086d3a42712c5c221f4f2f5c6f1c0ff88c2b48fcf3caef4aab5c00b20eda07990162205a6903a9d47999cf684b70440f1ed648c2edb860cc54d0d03834909cd9e65d5fe5873783fdf97d3165339b11ee7fd82d8e82b415516268f5deee6f6cd43850b04ca1cc236434ce65be1bb415ecc145f4226c433b0c5f8164f9d06be52d3cb0d2d45d98c60dd9dddd884aa8f1decebc5a0fde66dfee725bd366294ed895606941ebe2780f2529ea7ff42bd22dfe27b918e5f6511e29cac531d2feb423343b4071072b51eeed26ac5a5af7c4ce67a71c4eea42c1f9222224c88ac5513b82d97bb736e2c1308197c5d0f1fe1c5301e37c391c24cd06b6f33cd4d7c5677c9cf96a343c0ad75a38a6f5008b9f72fc695bee8ec9fddaf98aeb652de25f3518074c494617e755ebdc1158979c903e9bdffaa5121c520a67677c160ac8e5afb156ce032d8de2d6d125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T550 : Nat := 27680640625000000
private def S550 : Nat := 166375000
private def exps550 : List (Nat × Nat) := [(2, 6), (5, 12), (11, 6)]
private def certs550 : List (Nat × Gap) := [(1,⟨rootFrom (F550*1) (2629156589 <<< 2051) 16, 21687840, 49259287, 54338023, 123417190⟩), (11,⟨rootFrom (F550*11) (2179981480 <<< 2053) 16, 17853126, 120877999, 12408565, 84014559⟩), (5,⟨rootFrom (F550*5) (2939486428 <<< 2052) 16, 69200383, 165914110, 10909909, 26157483⟩), (55,⟨rootFrom (F550*55) (2437293390 <<< 2054) 16, 16520672, 159509485, 11401093, 110079207⟩), (2,⟨rootFrom (F550*2) (3718188905 <<< 2051) 16, 149775103, 161881702, 9722207, 10508071⟩), (22,⟨rootFrom (F550*22) (3082959375 <<< 2053) 16, 16123613, 145729626, 10618019, 95968561⟩), (10,⟨rootFrom (F550*10) (4157061573 <<< 2052) 16, 90881069, 91511158, 77662049, 78200489⟩), (110,⟨rootFrom (F550*110) (3446853367 <<< 2054) 16, 6389519, 36884176, 23453108, 135385553⟩)]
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
#print axioms exclude_550
private def F551 : Nat := 0x447c4207a9d17cbaf1968b377aec45039071f06606d10ac0362d8a6497df3bfa31e99b8ca77092246609057dbbc639d2b363e1e4d44b858129f4e6d88882114cbc9138578a9b0db0400a2bafca6496b1b9d69f25a73825da2ff2d11f3445923efd447dfd78639abf9030d27e0a4347c87e13f8b399f83a0f68413d82e0e54aeb982999bfee2e5d6b59e35953319dc305ca256442e5534c15f96aad90b7fd8feba539553c669071bea035e616363d0b8204ad7a0bea02ef51b2c6e2532ef32b2147ae12bd09983fc417c02f36ac59d147e00ea9fe83872374a4e9608d90aa2a6b5cf83ca12cc83352ee8227a4800f707eee651e0edd2acf6c8a4042aa39741c31013f60fa34e8bd17b22377a58a92affe3fd1fcaaa999eb5438a3a39230c0d7b832997771303f2101cf94ad8e23185ff38e8dc4e93da12830275ca17e3bbcd5dfc34d1c4cb9400ed25779f92c76c649d4e31d82e51d0c0f6807363ef0a9e1c6874a911bbbc886a521bdebd18d1d7b7046c70ef2705e79f21c8bf1ae302894ccc170b63db9e244b2c8f57a566054055ea05a1d9240d5f39e42a5ac63c27474262dab4f0c6ed1fc24a2a4c318e143184514e1605b66472923cf988a2f56bb54be30e0af7bed41d3ca27430ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T551 : Nat := 303601
private def S551 : Nat := 551
private def exps551 : List (Nat × Nat) := [(19, 2), (29, 2)]
private def certs551 : List (Nat × Gap) := [(1,⟨rootFrom (F551*1) (2221461657 <<< 2074) 16, 500, 511, 91, 93⟩), (29,⟨rootFrom (F551*29) (2990734284 <<< 2076) 16, 381, 391, 343, 352⟩), (19,⟨rootFrom (F551*19) (2420781718 <<< 2076) 16, 25, 191, 61, 466⟩), (551,⟨rootFrom (F551*551) (3259077128 <<< 2078) 16, 285, 419, 134, 197⟩)]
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
#print axioms exclude_551
private def F552 : Nat := 0x176c5acd23cf8f00db0006215fafce7fa7d1e8020df814bba440ca28de77a66497ccc791ab1f4feff6b347b16a481b5081d784639af7135e21e132cb08fc3125a58074beb0bca748865b81cbf076943918e35a5dec0ca8e960755d49b689ebfed5962474104e37d1f21d3769d286f86aee155d5759d93b2519bb36e4a87d306cde811dc499bd4618c1c78d948c2dad8da2d112b5b9232ea1c089a5db0c0bb12513f1969230c4f8419fc1bf60ecc9c5073836a2da08008074d6256ad29932df8e1c0ea76d4c34dc4385db7930ff37c5b5a6699ba017560c086907a68588cfd27f53d488e7e51e64dd2fb72109a38c75cd046153d08a23dc50dc0096b5bf26a1fc9e7423dac9ce7a39bc73771c975ffbbaa360504b8f5db66c70c0075312b66694457fe5ae219671714e467437ef17c81514c5790118aa6ae1a33c02ecb937bcd281dcec6e630d71843146235381dfd581a56436573441ddc97c1abfb363eb4df9603290a8d25689a0a4f3ae0450193feb73e726d09f88417e6cbaeb0fc1d4c5ad8be685c282381d29f577730876b96464c888be58377d9f1e20e2c84fa6a175dcf295f26bdb0c0313206c63f13ac80f58a01dc1402a17deff8badf3b226defd9dd624cc2c3922cae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T552 : Nat := 8620106308238186643456
private def S552 : Nat := 92844527616
private def exps552 : List (Nat × Nat) := [(2, 24), (3, 8), (23, 8)]
private def certs552 : List (Nat × Gap) := [(1,⟨rootFrom (F552*1) (2598325459 <<< 2051) 16, 21512591177, 26276279319, 71456994271, 87280231624⟩), (23,⟨rootFrom (F552*23) (3115282786 <<< 2053) 16, 49898742014, 75941579845, 39278330057, 59778229226⟩), (3,⟨rootFrom (F552*3) (2250215855 <<< 2052) 16, 13122000703, 34770719817, 27801470047, 73668425066⟩), (69,⟨rootFrom (F552*69) (2697914033 <<< 2054) 16, 3182243207, 62533398175, 3844296821, 75543234182⟩), (2,⟨rootFrom (F552*2) (3674587104 <<< 2051) 16, 49474486973, 77943485521, 17146551927, 27013155742⟩), (46,⟨rootFrom (F552*46) (2202837584 <<< 2054) 16, 11909328082, 18648113135, 51022912643, 79893764022⟩), (6,⟨rootFrom (F552*6) (3182285780 <<< 2052) 16, 37673144150, 56434902933, 33382814297, 50007928114⟩), (138,⟨rootFrom (F552*138) (3815426615 <<< 2054) 16, 1475610608, 72174352379, 585715619, 28648239075⟩)]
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
#print axioms exclude_552
private def F553 : Nat := 0x13cb0c7a7370ea3c241609e30d76ae465fe793f5d807fd9af75cf5f77753a27aec4ab244128e4e36b0f289caf5a60b7666b22a7be8e737d4c79791be42cc7346e2d529f5357b7242db14becabff4e573ee41935388c8a0f55b1aeab32a7266900c4dbdec3bb58915791cb9cf43edbb66e225bc0d02b167297961bb9893166f6beead3968a390324887c748e167ae55ea73198f28ea33fe24240e84562c5c5db57bb7e35d873f2ad1ba2e429c22f995a9dc80d630bb0ada491c58b513697b9312fa3964f3c9148ec2b2b168424faae5c1996ad07b8b417226156f810e1d9b7d7343bca4b12eeb88c2aa898e03b9c27a9ab91076ec04626679baf6c13a0041a62e24d4a4504e014a21985aa9886949ba6ff1d74a5cb242fec996eee02c7ce1214664bd22fde4c69ddb6a923cd189979d5d33f36a484557700345cc1fda0c597d14b15d4e6ff232d745e4dcf93f5c626ad0b23321362ff1e28cfc3ee99db6a28621795066a4831cdf787098335b1a35e6b2638e80fb4667c94e8ac2d16b4d265864c8ee6093dd792265b432eb4389d355d2d9db0e7a4bc5ca8738e87a7065980c027876a7706f901bce23ec50e18cdeeab0c93cf2bc151423eee744c99d5b9385c34302603005381b6823427893e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T553 : Nat := 305809
private def S553 : Nat := 553
private def exps553 : List (Nat × Nat) := [(7, 2), (79, 2)]
private def certs553 : List (Nat × Gap) := [(1,⟨rootFrom (F553*1) (2388512029 <<< 2083) 16, 447, 523, 100, 117⟩), (79,⟨rootFrom (F553*79) (2653694910 <<< 2086) 16, 23, 59, 200, 513⟩), (7,⟨rootFrom (F553*7) (3159704415 <<< 2084) 16, 70, 281, 71, 285⟩), (553,⟨rootFrom (F553*553) (3510508393 <<< 2087) 16, 395, 456, 136, 157⟩)]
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
#print axioms exclude_553
private def F554 : Nat := 0x2aaddc0d7caa1060a85fc25ad7852839bc261560c78bd7f67cfe01520742d94579db230123a0ea76ef7d6e004e683d3b7b66308c785b2fc37c0a28050e027f49e4c9ca98b122ae99339abaf878351c99b9b7d1ebb1930c2dfd2d5a0ffa3409c6ac59719a83d4cccbb08982437063f027472e3ffa8b850e9e701d61a5d53b200ff2c1358b593f645db288f4d0ac7974a9323217a6c6efe58f05d76567e9af8fe321a6b22f228d80b04225fda1b6c96bdb0a014ad889b1b3de18c71100824c4b4d15a176ec3a31571963ae0c5d08d76db2dfbf58aa30bd0d27683964c5bee26b49c6ccce1607f2319147ed96c53a7509b2de2b42128e629fbd5dc95eb8d24664db30f181c2d3516b6dd462f4f068201ea4d61e8c5ef12df33227ce61700aecf09e1cfbef849e6ba3ede0bb580659d75ea6bd8056379407e5a45ee92a21bf5abe6a7294a1966f61a4e5299913410397baa824a9c6a2e8938ea04b04c2a64f8cb14821a122c8495574474eb9994adb6cb4744d5846d5f53b95939169016d8d382a0c1384e7b90054c21956e74db0a39e617f17584cfc1de31602f4ea8659734b2ebbc2a809500e55a2ccccd96ef11def970bc52f3f9b97f4da1c024bb36ef57c4497533d03389581aef3a102c55419300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T554 : Nat := 306916
private def S554 : Nat := 554
private def exps554 : List (Nat × Nat) := [(2, 2), (277, 2)]
private def certs554 : List (Nat × Gap) := [(1,⟨rootFrom (F554*1) (3507338633 <<< 2087) 16, 117, 274, 196, 459⟩), (277,⟨rootFrom (F554*277) (3648359289 <<< 2091) 16, 129, 247, 211, 404⟩), (2,⟨rootFrom (F554*2) (2480062932 <<< 2088) 16, 95, 382, 48, 193⟩), (554,⟨rootFrom (F554*554) (2579779593 <<< 2092) 16, 299, 462, 288, 445⟩)]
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
#print axioms exclude_554
private def F555 : Nat := 0x139d87f8aa70161476c9c101d89a2a8489b7ca70f38873b3f23811703a1371e56aa07cf49d782a71afe9e491f90ac2b2f7d49880fe4141ac5d36498855b88a2f2dacf565ef892e5e8ec868c11244324b03593314653e733506897dd4ede146b45c0004c189396e3428518b389a83b53647655c7b73dee34989eb0ff085adf9cbbf7239a4e070db3e58d44623909d1a201dd7ca3921ae95ff7517b3bf938c2c1b0995eaf9e2120bbc881df050e35af4667fc165b891f361168bd87665d6a0e7dcb8bd42d2461ec9452ac43ca9799793f9e5468f84d962276762208738970c511aeecb9fd6691b2d64c4e3dd3393887cc96e0dc96c224330fa0512ff57ec5c43e05739596977fd73b466a34a6b1067205046060397bea4115b0da9ab0245efb433572803c2ef61dcaa56a47b972c6966ee4f33f20cbaa11f0ef13b1bade08b8708cfabc69cd315120cfc7ecebbd48b1b6fba0ef1be15aa2ce4e562c4d98c67cec6bfb96d6d3ed1f9c09957ad37d44565bc9cc1dc795ea515898aed3efcc953c3ab2d1169d9d6e929053726723ed8d66705e6e0547b3a28e84b156e045495d62f2a0fb660d507e143abfa9cf8f093dc2888719aeb8fe6d813edf92392cea8f64acae32e397d83c49a81b89e52ae400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T555 : Nat := 94879400625
private def S555 : Nat := 308025
private def exps555 : List (Nat × Nat) := [(3, 4), (5, 4), (37, 4)]
private def certs555 : List (Nat × Gap) := [(1,⟨rootFrom (F555*1) (2377759753 <<< 2083) 16, 68404, 150985, 137001, 302396⟩), (37,⟨rootFrom (F555*37) (3615836983 <<< 2085) 16, 190952, 279217, 77681, 113588⟩), (5,⟨rootFrom (F555*5) (2658416221 <<< 2084) 16, 15003, 221392, 8173, 120605⟩), (185,⟨rootFrom (F555*185) (4042628644 <<< 2086) 16, 10467, 206398, 6742, 132945⟩), (3,⟨rootFrom (F555*3) (4118400700 <<< 2083) 16, 468, 150239, 851, 273191⟩), (111,⟨rootFrom (F555*111) (3131406683 <<< 2086) 16, 202595, 202973, 187052, 187401⟩), (15,⟨rootFrom (F555*15) (2302255981 <<< 2085) 16, 161209, 267716, 53421, 88715⟩), (555,⟨rootFrom (F555*555) (3501019104 <<< 2087) 16, 43607, 48253, 237905, 263252⟩)]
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
#print axioms exclude_555
private def F556 : Nat := 0x5bdcd1b1bae09755bbf1e36053166e9e97a0f4d2ec6bac720ae9292823482dc5f7f780a6dc7532b9a86f389c0988a4a96aad5df3861a79f4742011f512e30815e78e55f1dfd2a80017769be24f335ee715a2301b2e602ffc1177952c4af825c4fae31f8b666942750477f4f312fbddbb1e4b249ce5fbe5afa336ba86d1bbab79f59815103eb24b18497430e2ee1c6ced485e276ced03c5e1a088587cb50e65e98f0d45af8b3378735669feb537a4690a0994bf6337644426abc6c54e09c4f2b3bf800fafd15cc3fd9e779dcdcf0c6ffbfd867bd40fc9d340c7873240ec1c151943c13dd7ad47154dc169f9c05b9826ec8caf28ee15a9a45f4afd41db136afec3448ef4ced63723044d98a9f6666642125ff0001781fa1db6da4fddb7856f399762e3473888aaf5cf12db8abe6bc4c8f9870958f1beb53e11315dc08022a8202673f90c701fa47f70f691b0d7eb3133595f272f159a815883d99375c27fad913df286b6b8eb736369bdea8ee4242c4787bc4301f4326f022b0e50ebc1a43b42dca148cb37e5d4c5b836228e27b1686214034c59cad46e64438c157d9be905adc1a9c82335ef217d79d8715e745e2fa757676041dd8bd52d8dc96c5cf227964ccd75d1c792187d219a440e11bec61fc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T556 : Nat := 171879616
private def S556 : Nat := 13110
private def exps556 : List (Nat × Nat) := [(2, 6), (139, 3)]
private def certs556 : List (Nat × Gap) := [(1,⟨rootFrom (F556*1) (2572818710 <<< 2092) 16, 3385, 8664, 3469, 8879⟩), (139,⟨rootFrom (F556*139) (3791635655 <<< 2095) 16, 2221, 7936, 2139, 7643⟩), (2,⟨rootFrom (F556*2) (3638515113 <<< 2092) 16, 7391, 10999, 1985, 2954⟩), (278,⟨rootFrom (F556*278) (2681091283 <<< 2096) 16, 2124, 11225, 653, 3451⟩)]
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
#print axioms exclude_556
private def F557 : Nat := 0x3ad1da8fcd8b7290e3a120a4ec23fd25f7a875d6586cbd9e0a9b4f05f9f3313c685100bf11691a19f85eb8edb9cf0f5744fee64c15d97eb738915d4903591cb840e6bd58fd1675e17ce60a5e1982717ed1a0301e85b54b6e01c3f934d917d29cafe4e89d94c3b72321c3b62c42776b878604a5233f06a2c3827efed9f369a2daf17f8221c98dc6bf2ecf79ddc3fe95154cc52ed56be4d9508b2358e4efc90a5456c8537f0b9ee5aa8d6e62ecab0af3806afa7775a578892ed10764336ec784573ca2d1a555838a6b8de71d179ab42da9b7ff2bcc6090ec922c99159301b96f40c00c1b00d7c0839ea0333b04372ae2d970d09f46960889fc1ad5bc2e8017737c76274b2d6289bc65af3e8f98e5dd0f23948825e24d51cb1de5d21d24286407aaaa3bbce53572d3afc42a090b033c8bb7653739c8ac465c281b9b849a4096d5c3d89c38fb388c02b87fce294139095e160c32249f04a4ccb5ee96d625fceb35df83c8d2be1c8d0b6525cc34b8c96f0ed817f0e983aae16009db32eb7c4670289cd1a496745a5f19869268473cbf85413b928c9397103618069fd58e4035f9da83a895f2a7029de20ff62d1f3ec59b2a2996106e4cf907184acb2718bd7e9dd9d4cb05fdb59c2a7a49a71e1863e6ab58b6783000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T557 : Nat := 557
private def S557 : Nat := 23
private def exps557 : List (Nat × Nat) := [(557, 1)]
private def certs557 : List (Nat × Gap) := [(1,⟨rootFrom (F557*1) (4117479344 <<< 2105) 16, 1, 5, 4, 19⟩), (557,⟨rootFrom (F557*557) (3036750058 <<< 2110) 16, 15, 23, 2, 3⟩)]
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
#print axioms exclude_557
private def F558 : Nat := 0x299e5a9a9f07682f7d8b383195cd3e464788df80645282e6f30f82627b7a6a0bf5dea4d53022f780b384767a056679bf820e80219e57f12b70207a97e532622c58cdc130efbfde2b19366663bc756786960c591b151f4b3b8733af8e9c208bb684331132405d0aeb72d78a8cff60ec7da07cbc7ab31dec669d0f4b800d9fff4065d754cc5a988072d7aff9759cb652f2d90ad0979599e0f0ceb1bb67463c11278682c893446c5fc7813ae94b33f7a14f4ff00741812be6d680b8e3c728f8e80ded85dc64c50b1eb2b704ea47054925ae94cc515132d1e066158bbad981be2416269cac6a48514257952f02a5f2af32bd25e35c226dfc92449d8f0d4fdb97b3834db31b0c570c89648b71c32aa57f73a533b8273fb05251f7d78ee613136d8e763fd6ddcdb051359759c0b006f6831bef080055bdda4d0de87157ea533fa7f7f08833aff34d3fc422a4744af79fffdf7fff1b9ca6f467f87eec62b7fa00463cb29b4d6127cfb145c5960f5a7a4ebc7476692aa14ba254c21d16038045d610a0463cb8fd62566b2653e70d28846d5b8be2eb7e610163b7a54f90433a73adee5ac09205056ba37ef2ff209863ea5ccd3e60bf42ccb0be0079be6bd05e9777aa12199e4aa1d2971b6a6d403a8645bb880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T558 : Nat := 30185973998996544
private def S558 : Nat := 173741112
private def exps558 : List (Nat × Nat) := [(2, 6), (3, 12), (31, 6)]
private def certs558 : List (Nat × Gap) := [(1,⟨rootFrom (F558*1) (3463486118 <<< 2087) 16, 14277765, 21091364, 111813629, 165173047⟩), (31,⟨rootFrom (F558*31) (2410484323 <<< 2090) 16, 91615733, 147215336, 38198548, 61380419⟩), (3,⟨rootFrom (F558*3) (2999466964 <<< 2088) 16, 91164174, 98316929, 136523135, 147234761⟩), (93,⟨rootFrom (F558*93) (4175081317 <<< 2090) 16, 59419458, 125789051, 29922485, 63344923⟩), (2,⟨rootFrom (F558*2) (2449054521 <<< 2088) 16, 26296514, 45692665, 96052873, 166900896⟩), (62,⟨rootFrom (F558*62) (3408939621 <<< 2090) 16, 58046130, 139484291, 16840631, 40467874⟩), (6,⟨rootFrom (F558*6) (4241886860 <<< 2088) 16, 141112043, 153504276, 18925329, 20587321⟩), (186,⟨rootFrom (F558*186) (2952228312 <<< 2091) 16, 11240045, 33528378, 48952932, 146023651⟩)]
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
#print axioms exclude_558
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
end KihelFarey
