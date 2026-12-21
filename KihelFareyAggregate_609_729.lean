module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private noncomputable def F609 : Nat := 0xdbd8e4cd4bf6be4b442c8884c95a9983108171a0b4fbed6ccb7f2b530e77250821bde5f67c3f81e748ccb7afb40e270e84008c0788ab514e1ff99e1e67aaa2d33000c5d72940e054c7e2ea9099ee49ccbf936ff9f59f2fddf58187aa98487acd4db7fddb4e35c8965dd6292b26d89431d241841862d39fff2eef8e56aeb7ff8357650efdc10fa0515da2fd305e3baa0e31435a9899f89e4bf7a102666fc5cc23ee3aac279cfa65a0405d34189abd03f34f4d52a2888631f28b43e7ee5017211fabb4835986602b2dd3bc9711da73c2bfb3ba05a591185897660c81ff68faaf8cf8914ce852aa25dcbfa9901996b7ede9a55debcd20b32ef12b2864c87cdfb92d6d2ad1ae23b584691b090e097ef401b10598d03b54ca3506d2a5edae9454b456ff0a1d27387af4528df5ec2b020621c51510d10163da04d52859b31147c7a18de211a2c856c4dff2cee74b5ab98d64f1b825c720a35839328ad654ddd7aa5c3dd4955ee87006ef0db30aaf6dbb5175a35750d36c1e99befae3b1da4c19732de15f3ed77ad44747a2f6568c4a1197e4d3f21f954520ece93fc2a408795f6441e9d14c1e3c125739f4c60ea4c9cf92f50ab54111f8ae85d52ebc37aa527abc6731081474c25ed0d35b282f73d33b0670ad6d5951436005057af3c9b67dbad97197db86a7dd158f57e6f2c77022933142e12eedffe4ebe09f514b357d6bd2fde523af930a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T609 : Nat := 137552716161
private noncomputable def S609 : Nat := 370881
private noncomputable def exps609 : List (Nat × Nat) := [(3, 4), (7, 4), (29, 4)]
private noncomputable def certs609 : List (Nat × Gap) := [(1,⟨rootShift (F609*1) 0x2287f127ba134e3a5e82 2362 5, 7987, 370701, 46, 2135⟩), (29,⟨rootShift (F609*29) 0x334c49c59f1cc55ef30a 2365 5, 157109, 327105, 28235, 58786⟩), (7,⟨rootShift (F609*7) 0x3434bc70d46fb9d69043 2364 5, 60937, 79566, 256044, 334319⟩), (203,⟨rootShift (F609*203) 0x26c713a64fa17bf9610c 2366 5, 131437, 190106, 151965, 219797⟩), (3,⟨rootShift (F609*3) 0x27df7c5d74495447cd7b 2363 5, 37537, 169424, 58395, 263567⟩), (87,⟨rootShift (F609*87) 0x3b3bdc3782d2ee747160 2366 5, 16381, 70550, 81993, 353129⟩), (21,⟨rootShift (F609*21) 0x3c4844996d0bf2492314 2365 5, 254149, 261011, 132556, 136135⟩), (609,⟨rootShift (F609*609) 0x2cc6cd0628680d0dc210 2367 5, 18, 366805, 1, 20378⟩)]
private theorem check609 : (certs609.all fun (r,w) => w.check (F609*r) S609) = true := by decide +kernel
private theorem sBound609 : T609 < (S609+1)^2 := by decide +kernel
private theorem matches609 : (certs609.map Prod.fst) = cores (exps609.map Prod.fst) := by decide +kernel
private theorem T_eq_609 : divProd 609 = T609 := by decide +kernel
private theorem fact_609_checked : F609*T609 = factorial 609 := by
  change F609*T609 = factFrom 1 0 (600+9)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_609 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 609) : factorial 609/Q+1 ≠ y^2 := by
  rw [T_eq_609] at hd
  exact exclude exps609 certs609 fact_609_checked (by decide +kernel) (by decide +kernel)
    sBound609 matches609 check609 hQ hd
private noncomputable def F610 : Nat := 0x2086d96984b00b30645f48cd8d4f2980189b08fc41c6ccb8fcae3cc9de7369e4ed6343644df0bd72f2c657dc59bbeb24254e046d6d061bb748cc1dc1a1f4c6265b018e7e4c3374111d6fbd63c6a75a50fce7ba4812ec66894835b7d7e029609a270147474b051883cf94a96cb52d2e6862daec146cc8df8558920e9a2a9197fe913092933d33c61e11625eb3aba50adedcf483b4c837d4a5f6893b3f73dc5011832720d33ffdb73bcdf7c21dd4a6ea65759ec71e62fb03e6de80982b3beaa6c7f4b14ebc0714e3de127739391f3a2c35506ecef245074950dfcb12ba077765af6634be6362d9806298f935389a49c9dbb8c1adc1efa8bb02df0e51a479462ffb4a724c8f39fb8c5aa95fe303abf47cab47e78701a2f3c8c0678baf2d969b19d362a22dce7b5e503f6cf0fc5eae44a421143649174107bcdf0f786a66fd5175e8706b9c246235c786f61bc1934586dffe30fc075c6836b6d76bc5dfc2b0b4dfc080554a035accaf449142c58c0a936566934a21068659c14090b78bb97a9285aa82206f12a00898b84bd88896ad95f50e072d4e5988910f051b0d9f27fcf8a83ee880df154b408806190057b3957d023f68eeafde2730b0fed35a2ef751fc9b23e3c83bb0581c61d37d57c7e12b503b58b16929df6ad5a0a698dbfcd3309eb8d5c94c398bb3149469f28f437060325dd53c54d15c70fcac20b715e8677fdb309061312ef4d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T610 : Nat := 138458410000
private noncomputable def S610 : Nat := 372100
private noncomputable def exps610 : List (Nat × Nat) := [(2, 4), (5, 4), (61, 4)]
private noncomputable def certs610 : List (Nat × Gap) := [(1,⟨rootShift (F610*1) 0x2ce30bc427b9953ec6bb 2367 5, 65969, 324226, 14288, 70223⟩), (61,⟨rootShift (F610*61) 0x2dfa38ac2903fa4d42af 2370 5, 110813, 271348, 68560, 167883⟩), (5,⟨rootShift (F610*5) 0x2825e76a01fbd2b0207d 2368 5, 17255, 33097, 193383, 370930⟩), (305,⟨rootShift (F610*305) 0x523f364b5a0cf33a7831 2371 5, 87881, 179475, 136212, 278179⟩), (2,⟨rootShift (F610*2) 0x3f7acb0500ba68555c75 2368 5, 87196, 215905, 82533, 204359⟩), (122,⟨rootShift (F610*122) 0x2082cda875357b6d9828 2370 5, 3429, 35561, 33656, 349035⟩), (10,⟨rootShift (F610*10) 0x38c726b364eb193d336c 2369 5, 208230, 210461, 270671, 273571⟩), (610,⟨rootShift (F610*610) 0x74509105a681ad29ebac 2372 5, 252171, 348904, 80443, 111301⟩)]
private theorem check610 : (certs610.all fun (r,w) => w.check (F610*r) S610) = true := by decide +kernel
private theorem sBound610 : T610 < (S610+1)^2 := by decide +kernel
private theorem matches610 : (certs610.map Prod.fst) = cores (exps610.map Prod.fst) := by decide +kernel
private theorem T_eq_610 : divProd 610 = T610 := by decide +kernel
private theorem fact_610_checked : F610*T610 = factorial 610 := by
  change F610*T610 = factFrom 1 0 (600+10)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_610 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 610) : factorial 610/Q+1 ≠ y^2 := by
  rw [T_eq_610] at hd
  exact exclude exps610 certs610 fact_610_checked (by decide +kernel) (by decide +kernel)
    sBound610 matches610 check610 hQ hd
private noncomputable def F611 : Nat := 0x1b756949fde0dea6d592ac75a53fd14e07662672ee1793a06f072cc44d4def7cc3a915ce895ae548b3144123b96bf9d0c9ddb3a6f327ed7d6f9cb9454a0ce554e4cbee9567a7b5692d3a1534dad569b3915d132c3f04c8cfb1b2e996291d11885d2d6bdfb4191b4913b41756adb254c9de534db5fbaa464bcb01bb04e089be13d33a1a8f12224494d67548475af57be8085f62696c1bb3b77b623ae08002c1749a3359b7e1d61aa0e94a42e8954c66be3b400a2792b55b6d5fd3b14168eb2eca28577395d94853f834ff05553dab5cc6af348c5ff61748bac9d9a526eb4daefce26f02b181728a3b44dea26adea8fe1e8c6a58928d384aa778ea4b256ebfbfddaea1e201be57be2fbcb8724f1094acc4e651a4e062264ee24d7870ce25d5dcd28b60755b55a09ee237b822743022a34bf2fe224776815d988506e9a8d14f4f401a30dca05e4cd895e1fffb68e530330fd9ad40aea14ad4b85dea0b95998f13b9174e6930f03f8d885a08b1be21160aa68e83a37e3b6e314b360fdfa8eb39bc3bf8a03269c3d596fe5834c3db37156a2c22db0a71388edf6c8b35d0a8bf84c2dbd507cd8b8f50c716a19208c8bada0b7a805e357428eb17fa3e08630697f1bb76efd646ef69b15749044b0e9ea517b990c7a6a8e483726a726da81b4b96835a5004f76d0ea1c3b98d3ae1287fd8c3c8de589ff382eef6d5a5400d784e197f940d7e0ac666622b131c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T611 : Nat := 373321
private noncomputable def S611 : Nat := 611
private noncomputable def exps611 : List (Nat × Nat) := [(13, 2), (47, 2)]
private noncomputable def certs611 : List (Nat × Gap) := [(1,⟨rootShift (F611*1) 0x61b5448aabd36b7b4ed0 2381 5, 233, 520, 82, 183⟩), (47,⟨rootShift (F611*47) 0x72047b0e8fea88f30ec8 2384 5, 289, 607, 10, 21⟩), (13,⟨rootShift (F611*13) 0x6c65baa2e88610ea2c55 2383 5, 185, 517, 73, 204⟩), (611,⟨rootShift (F611*611) 0x7e7db64147585d71549f 2386 5, 53, 72, 438, 595⟩)]
private theorem check611 : (certs611.all fun (r,w) => w.check (F611*r) S611) = true := by decide +kernel
private theorem sBound611 : T611 < (S611+1)^2 := by decide +kernel
private theorem matches611 : (certs611.map Prod.fst) = cores (exps611.map Prod.fst) := by decide +kernel
private theorem T_eq_611 : divProd 611 = T611 := by decide +kernel
private theorem fact_611_checked : F611*T611 = factorial 611 := by
  change F611*T611 = factFrom 1 0 (600+11)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_611 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 611) : factorial 611/Q+1 ≠ y^2 := by
  rw [T_eq_611] at hd
  exact exclude exps611 certs611 fact_611_checked (by decide +kernel) (by decide +kernel)
    sBound611 matches611 check611 hQ hd
private noncomputable def F612 : Nat := 0x2588d033fe3bc60f329d3d798400fcfd4a63d552c69529c9105c0b16c31eadce9db27c096564df011c7febb5241814b0226d65a105cd1b41aa451ec5d785d5970424adc6ab38fb54b90587e7eb55f3749f8eb6c09682dca402650ff03ee157a1d488f21ddb6a39ba58507cb164d29f0db1fd42c306c1c95f3cde58dcf027d6bdb1c036578c06c7391b117e0d109d1f307a741f88e3eec40e1058df6e6978a57e1648826a12f799b120b7eba52bb006e33f2c1a91a3bcc2d25d7ecd869704dcc3728a5915f91b1c96d4de0cf4c057b9b379c81f409cd9d9eace25d1a501bdc0e97671d378c735700359fd3496deaa8c72b8d86a012141f9a6139eb2007d154def563f43b82708524762da6082b13c9d4571da0722d4eefb0a56d680d87a22e4332547b202659d11d7921903218dfd4244c30ae56bcf22c5fe71177939a060e1f53bad80afafaf73f296a090bc787157b51341ca81e48e535b093268cc9e1cdd54443aae18c47b7743adae423d1302a152d6e4a5774e2889fb04ba4e38216051def04a810538b67faa5f2d00d698398a2975be73f92a53549583b8f5f9b25876a4de6df715eb65dc5a7ebab1809e7a732774deb4c783dddc80da400bd6f056e82a96740447f886b586a5caf831b2c99bb4fc31fae81741f619489a34c538476b425a74c07a4a315c2da6ecdc1dc52b594492a357b12238d4383bd7ce01c17b80a788b9fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T612 : Nat := 12043779598434788188618752
private noncomputable def S612 : Nat := 3470414902923
private noncomputable def exps612 : List (Nat × Nat) := [(2, 18), (3, 18), (17, 9)]
private noncomputable def certs612 : List (Nat × Gap) := [(1,⟨rootShift (F612*1) 0x29c9132b51a71a61a227 2353 5, 1265026435597, 2328746797556, 718459142784, 1322588509499⟩), (17,⟨rootShift (F612*17) 0x2889afdd23d21408c811 2355 5, 241150620647, 557448659642, 1352712965031, 3126958691683⟩), (3,⟨rootShift (F612*3) 0x303feb0a174373d1e695 2354 5, 521430305417, 1574791292917, 708635983109, 2140178206856⟩), (51,⟨rootShift (F612*51) 0x2ecf1ee81b5e7827c13c 2356 5, 258879022277, 2700495278646, 173476630207, 1809620635573⟩), (2,⟨rootShift (F612*2) 0x3b17f2c88ce479a47688 2354 5, 944384950664, 1825348559981, 1281738296829, 2477399870407⟩), (34,⟨rootShift (F612*34) 0x395444020d6c59c0d1de 2356 5, 1002768513996, 3069120917507, 601867108667, 1842103044708⟩), (6,⟨rootShift (F612*6) 0x221e200446898b056db3 2354 5, 964638370685, 1814586475048, 1451809548257, 2731006821491⟩), (102,⟨rootShift (F612*102) 0x2119588eb243d1b3c740 2356 5, 1086234685683, 3081332335504, 705123692677, 2000231131829⟩)]
private theorem check612 : (certs612.all fun (r,w) => w.check (F612*r) S612) = true := by decide +kernel
private theorem sBound612 : T612 < (S612+1)^2 := by decide +kernel
private theorem matches612 : (certs612.map Prod.fst) = cores (exps612.map Prod.fst) := by decide +kernel
private theorem T_eq_612 : divProd 612 = T612 := by decide +kernel
private theorem fact_612_checked : F612*T612 = factorial 612 := by
  change F612*T612 = factFrom 1 0 (600+12)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_612 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 612) : factorial 612/Q+1 ≠ y^2 := by
  rw [T_eq_612] at hd
  exact exclude exps612 certs612 fact_612_checked (by decide +kernel) (by decide +kernel)
    sBound612 matches612 check612 hQ hd
private noncomputable def F613 : Nat := 0x175eea8aa4f01cc3aba425b7a01f888cf9722caedce3687fff3d9d85c3928c971a42611803b333633321d11a0a60bdc2b7bb3313598f313bec4c25b796a80f3c109b903d3f4069f20f396b25827fb7f358bd2abaa8b5b41fd091cdc2849f7ee13949e7a90633d37b5cdca2bf41993b3c2b7bf5869716d94eab69d77b6c1098b271481fcd3c8ce3a76e313098d60ecc7f058d846877f1c62d2b382401420dc48e8061fe60d5c4df2372c6d690f8895ca2b7beca0560956ece22b1b43c93de462d9f41b9731fdfc00b8e34fd3bd5c7e6f4b738cf6ef6db0742ce1889ae50789888e8af5ced8ef8a8b3b4b96be24524b46d8b98980f12399e3454658470c62bbc03a07b187c4e2d5dc7567fa10c7db66cc8a52e9df2258de0cddff5717710cdc7b99e031744835c85b94c861cabc5dbdbbc4851901af647570e755e2d5d5ac4d2bd28107f01f7fb1021e4ac6b60566a8c5a975d14d92f2890d9a036be98a4091d5ee5a9416f70611528f59bfb09d004b28bda5447d914a342321617456d79010e8b01d4acc797504562370a0439f9d5042b072b0d45ee56dd5b4dbc0247ba3213e2f0db88a6fcafa27f5d19053ba874412a4f9c519f39f41d731dfdc5234ff812a13c5a7c4cd9450a07c22de9f201519b102dee833f14539936ba43d45afbb95611e6b138dcdd418e363373d43578d93ae550d4b6d60c9331c88953c2415d1b8e81ebd8644e994ac0deb85c2700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T613 : Nat := 613
private noncomputable def S613 : Nat := 24
private noncomputable def exps613 : List (Nat × Nat) := [(613, 1)]
private noncomputable def certs613 : List (Nat × Gap) := [(1,⟨rootShift (F613*1) 0x69e8be15ed53205bcfa4 2395 5, 11, 14, 15, 19⟩), (613,⟨rootShift (F613*613) 0x44712c77c36a6f0ef02b 2399 5, 17, 24, 5, 7⟩)]
private theorem check613 : (certs613.all fun (r,w) => w.check (F613*r) S613) = true := by decide +kernel
private theorem sBound613 : T613 < (S613+1)^2 := by decide +kernel
private theorem matches613 : (certs613.map Prod.fst) = cores (exps613.map Prod.fst) := by decide +kernel
private theorem T_eq_613 : divProd 613 = T613 := by decide +kernel
private theorem fact_613_checked : F613*T613 = factorial 613 := by
  change F613*T613 = factFrom 1 0 (600+13)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_613 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 613) : factorial 613/Q+1 ≠ y^2 := by
  rw [T_eq_613] at hd
  exact exclude exps613 certs613 fact_613_checked (by decide +kernel) (by decide +kernel)
    sBound613 matches613 check613 hQ hd
private noncomputable def F614 : Nat := 0x17552c092aec62c35a0f08785e673205a8275b4eaeaa55914ccadb63c62c292147a9abfc0a5d6fc2845a0c6220e02ab078e42be78a31fb5e6e6a0af8bfb01fe328c3560cc8523cbe61c0d47515772bfa09cb08e3370720a6d9d1c65636db4662f110a9fe38a450a2c55cb17de704228a0a0eefb4a6afd3f33b65154144479af331b8ff3a8e96aa946541c988be5c5340462b4e684c6334579f79822c9e16eb0303179e7c31fb2b7dddbe2cf0a1689df1abc590fd079e5cb248297e287746904765e07885b30052e9590634b0e5b17a97c1c38ee31bfa5be337a997a1f071ba79ad19d044ba845860069117e7525f6eec1db6c82d10f1cf8ff8885ff3824dda24f9dc756c426028acbf0256fd0b444dc0d0464e786c5f5defba7c8c619b9dea0171f9e9c892284120d091915df150a8ed976b47bd86235e00ad0be313678bcc8efc387ecd03ab04d94a736f5eee0a7a9d2760aeaa22281533547cb37208aadf32f6cc6b70821fe1d796fb3495788a1c2864d064152edf0822293bec81b96eb5b6246f0338ac54ba0368fb6848e4294ecb0fe985bf25676695f176e86d228b388b6e616e29a2374541730b388205fda7a03c4d43502a6eb6d5be76af8d92f74076720a493b364f59a62eaf1702b4999a64caa02823e02d1aa1caa39d6401fc29513f1fd6ca28c7492f711353dcfe7d265eb02d97af579a75a9c5f9fb0f398429cb173d5af894df7a82a18b8880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T614 : Nat := 376996
private noncomputable def S614 : Nat := 614
private noncomputable def exps614 : List (Nat × Nat) := [(2, 2), (307, 2)]
private noncomputable def certs614 : List (Nat × Gap) := [(1,⟨rootShift (F614*1) 0x69fed92abeb24b136ff6 2395 5, 34, 247, 53, 385⟩), (307,⟨rootShift (F614*307) 0x60caae756330c39bcc7c 2399 5, 231, 614, 38, 101⟩), (2,⟨rootShift (F614*2) 0x4af33c390adcd63e6516 2395 5, 402, 521, 125, 162⟩), (614,⟨rootShift (F614*614) 0x44712c77c36a6f0ef02b 2399 5, 332, 465, 337, 472⟩)]
private theorem check614 : (certs614.all fun (r,w) => w.check (F614*r) S614) = true := by decide +kernel
private theorem sBound614 : T614 < (S614+1)^2 := by decide +kernel
private theorem matches614 : (certs614.map Prod.fst) = cores (exps614.map Prod.fst) := by decide +kernel
private theorem T_eq_614 : divProd 614 = T614 := by decide +kernel
private theorem fact_614_checked : F614*T614 = factorial 614 := by
  change F614*T614 = factFrom 1 0 (600+14)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_614 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 614) : factorial 614/Q+1 ≠ y^2 := by
  rw [T_eq_614] at hd
  exact exclude exps614 certs614 fact_614_checked (by decide +kernel) (by decide +kernel)
    sBound614 matches614 check614 hQ hd
private noncomputable def F615 : Nat := 0x9ae5075a866b92ce6b81bfeeaf4c1095ffe1e621aeb3b75108e05dc89333e9516665c24aa8eb1fcbbf97fb7e3312d912ce702b92e7afbd831fe0cde7779ad2ae34491278c25935a0498912490eef2072999372a130843dd36626cd990cc2b632011cf469e4d3919b55dba5d708f21d60da19c70ad4a37e7b028b1aad0fa4f998e239c488960df119b02d5dfde76309635ceb9e996997742ffba1659f861c9ea7c56b3873cf7306f5051a947115ea9ee5a6514672baad926c60fc0025b5fd97455464ca6e5cd75abf0e548ad0d0b8b22223ecf5efbfff8e716c966f6f5ff4e556de50d3ee475a73557e4322a25264ddc4af8e739761c8b754742a72d1760b501fa7d7a9c3f8c0ae5f14d845760096b6b3d842845ec76d78d0b376e823372f53fc828a11834880b45dd6cb88ad49c82b55306ec690277243370aea60c749d094081416d71b9768bcfeef47a0b9303d7d59ad29348b79fd3edca42daf15122fa399b5f5b9b3c724532c8ce2c236dee165cde6a7fa333f847314c1b75baf71ba64500ec1cc03b750327a0b04a30ec0d8350d7a6efd6429bb47f139c636dec06fe4b8a8a05c9c0aca16abd25cc80aafd2b9fb556beae64e724aa03ddadabf41800359abfff5e286b6e3a43a9006cd1ea95468469edac3a179bd734e7e14472f7f61045223fca17a1785fb985ecfd6c4fa540a31abded53956657bd17cb494d37d44d4c0c81d77a1d011f129e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T615 : Nat := 143054150625
private noncomputable def S615 : Nat := 378225
private noncomputable def exps615 : List (Nat × Nat) := [(3, 4), (5, 4), (41, 4)]
private noncomputable def certs615 : List (Nat × Gap) := [(1,⟨rootShift (F615*1) 0x5247128e55ceb49a89dd 2390 5, 186579, 249362, 184787, 246967⟩), (41,⟨rootShift (F615*41) 0x66cbfe7f999d30f28fb0 2393 5, 253321, 307962, 109245, 132809⟩), (5,⟨rootShift (F615*5) 0x4997627f5ec9cc2e17d4 2391 5, 89278, 201839, 152727, 345284⟩), (205,⟨rootShift (F615*205) 0x5bf1bd9f4f14c2a83dd4 2394 5, 130964, 158459, 230067, 278368⟩), (3,⟨rootShift (F615*3) 0x5f018a87fea596e86150 2391 5, 14521, 193927, 17561, 234526⟩), (123,⟨rootShift (F615*123) 0x76b317b4504c37fe58c2 2394 5, 214721, 264829, 122380, 150939⟩), (15,⟨rootShift (F615*15) 0x54f9d9043607999efb20 2392 5, 11253, 38614, 102721, 352481⟩), (615,⟨rootShift (F615*615) 0x6a2b0ab82813503392c0 2395 5, 85245, 184909, 90619, 196566⟩)]
private theorem check615 : (certs615.all fun (r,w) => w.check (F615*r) S615) = true := by decide +kernel
private theorem sBound615 : T615 < (S615+1)^2 := by decide +kernel
private theorem matches615 : (certs615.map Prod.fst) = cores (exps615.map Prod.fst) := by decide +kernel
private theorem T_eq_615 : divProd 615 = T615 := by decide +kernel
private theorem fact_615_checked : F615*T615 = factorial 615 := by
  change F615*T615 = factFrom 1 0 (600+15)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_615 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 615) : factorial 615/Q+1 ≠ y^2 := by
  rw [T_eq_615] at hd
  exact exclude exps615 certs615 fact_615_checked (by decide +kernel) (by decide +kernel)
    sBound615 matches615 check615 hQ hd
private noncomputable def F616 : Nat := 0xb0bb08b51b74e010aab03240173941d5f265ca13e4311f76218703ba7a7386372c8ecd80357979f577bd8fe373070b40e8c9d00f7e1c6c2b23d6cbf121ac7033e062208b241962cb547e8991ad6d6ee2f5d709b45cca2ab9aa6b651278175dc056b9d820098ef0d2d50e948396dbc3ab559695753ecd03c4bae51899e91eb9be80c88a805b737aaa0441e0b086d98dc739ef4120efbcf98db80aa2d8b806b9e775aac82fbc942713ac987649ddb9783b5b9286bfe79350ae155d9e41318dfb3dc800b4ed8d4116a77c4d660444c1cb2e043bd4f0b8085a634f3cb1487d085a7c1f1982c9ddc6c2eff6c4713b24b01d58be768659b489472226136de2f723e29e1bc473c48adc8dc1dbe06e889a2bec305be797b0de4c2c1cd62b3e608d171fa96575dddf24db5051a2d9763dfb997a4fa49277a795d98c2f88ba8ccc7758c3bb24bd48fcac91b426dd73510830b78df55b2f4ef16a828a3a9e48b8081db3766c1d788ede8c02da9a9afd7d6324131c6a2f517d69480b8236ffb2d52b5f9ab9d32d956d5be10eb6db186c68be2b1b7b513434c48a0d21f470a8dc3567bdd18f730a53c34470c74ac24e144e9041d443f32857db099f9747f7ae88fe2a2ecc23817c436d26969748a259b815d444af2cc1c15f604b9b21a9b6d02c81a74717e08f08ccb97f71df6c9c8c403a30ed92889768179dde080ce5d0b4913546e323605065b711d3ae202fa03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T616 : Nat := 20732214682334418436096
private noncomputable def S616 : Nat := 143986855936
private noncomputable def exps616 : List (Nat × Nat) := [(2, 24), (7, 8), (11, 8)]
private noncomputable def certs616 : List (Nat × Gap) := [(1,⟨rootShift (F616*1) 0x4d06f6339b8813b2c4bf 2376 5, 36930466249, 140143180910, 27570764343, 104625124121⟩), (11,⟨rootShift (F616*11) 0x5ce5f670758d481140c8 2378 5, 85522313827, 124864729498, 63476218372, 92676875565⟩), (7,⟨rootShift (F616*7) 0x747444958807a82d7837 2378 5, 2137893247, 74120149924, 2452504996, 85027649649⟩), (77,⟨rootShift (F616*77) 0x46397955a202f150bf45 2379 5, 1305179557, 18547526346, 9433234664, 134052948899⟩), (2,⟨rootShift (F616*2) 0x6ceed2b72a14b97030da 2377 5, 121910102418, 138406470875, 21186197621, 24053025843⟩), (22,⟨rootShift (F616*22) 0x41b063168247f2becccd 2378 5, 46163376425, 130832955141, 13546179111, 38391616498⟩), (14,⟨rootShift (F616*14) 0x525874f0cd716532af4d 2378 5, 106400597282, 143905645419, 143696723, 194348248⟩), (154,⟨rootShift (F616*154) 0x634ffccc8219f3e06520 2380 5, 29633656653, 131435726540, 7625757035, 33822923983⟩)]
private theorem check616 : (certs616.all fun (r,w) => w.check (F616*r) S616) = true := by decide +kernel
private theorem sBound616 : T616 < (S616+1)^2 := by decide +kernel
private theorem matches616 : (certs616.map Prod.fst) = cores (exps616.map Prod.fst) := by decide +kernel
private theorem T_eq_616 : divProd 616 = T616 := by decide +kernel
private theorem fact_616_checked : F616*T616 = factorial 616 := by
  change F616*T616 = factFrom 1 0 (600+16)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_616 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 616) : factorial 616/Q+1 ≠ y^2 := by
  rw [T_eq_616] at hd
  exact exclude exps616 certs616 fact_616_checked (by decide +kernel) (by decide +kernel)
    sBound616 matches616 check616 hQ hd
private noncomputable def F617 : Nat := 0x307e2bf4f018d18888e9bef19339935a02988cfb3a3d63fc99226483b94bc6b2b0117752d971b81f5b2e114407a22f15fa2b42070b5e6fe4d1be540239dd055c0b6f5027c203c27641fc17f0f2d3c2688008b22e27adbede6de32712cd2ab6e6a28e8c66e7024c2061cc6ebdb4384e46253e0ea3ba8ec887aa581fcabdd3951c82d74f795618b7a506ab459f868ebc621a76b1fa457e3dd1c8d782aaaeeff1905155805d6bc61f5f4ad7107aebcd6e3d7a2d0327ef469f8a70868a4b10afe7a0676b36927f2612366a9e48a8fc335e8bedc31c1cf9bb3da8b47a784c3583b9c2e9e885f62558e471d035107b68c01d3a33e608a2cf4e7f754131ba9ee47f32051adf1fb6ef98743f7af12cd816528b76971b8f6e6f87e67d36f8c242b46cccc0269931d9db452708b3fef27c83150d6a63c13d456b2833e433fcdc225184d3fc4f89d7d1eab17afce34970932a925f6858a92094084f5b9c588077222a0ec6dd56a5e71c0b259b825a2dbd0f0b9a660423105a0f390018cf334597fd884080bfc95c2e5993d505e69ad879b82cfbde5cbbfd1bb82ac32cebc9c87f9bf1a709bdfcde2da2ea44c90a40c392b28275b1492e90621d619f083689eb72342cf2888e11760ba4ebd06f229edd2d16815535270e1a08614e7b9fe841f7b0851bb85544359cad7530d885a8a4a62307264cca5579ff253d9528f44661e034530584b370910af32dcb1326601212a79adb0863000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T617 : Nat := 617
private noncomputable def S617 : Nat := 24
private noncomputable def exps617 : List (Nat × Nat) := [(617, 1)]
private noncomputable def certs617 : List (Nat × Gap) := [(1,⟨rootShift (F617*1) 0x930c74d92f55660791c9 2413 5, 0, 1, 1, 24⟩), (617,⟨rootShift (F617*617) 0xbd7047b1152bf1fe9fe5 2418 5, 2, 15, 3, 22⟩)]
private theorem check617 : (certs617.all fun (r,w) => w.check (F617*r) S617) = true := by decide +kernel
private theorem sBound617 : T617 < (S617+1)^2 := by decide +kernel
private theorem matches617 : (certs617.map Prod.fst) = cores (exps617.map Prod.fst) := by decide +kernel
private theorem T_eq_617 : divProd 617 = T617 := by decide +kernel
private theorem fact_617_checked : F617*T617 = factorial 617 := by
  change F617*T617 = factFrom 1 0 (600+17)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_617 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 617) : factorial 617/Q+1 ≠ y^2 := by
  rw [T_eq_617] at hd
  exact exclude exps617 certs617 fact_617_checked (by decide +kernel) (by decide +kernel)
    sBound617 matches617 check617 hQ hd
private noncomputable def F618 : Nat := 0x84ec139354ba5e18f20a041b68d412144ca8454ab539e8d7a2f96eebf51aef5a3c46a6881745e231a1ebb9f03365bdc595cd24948ab249b20ad73ca7b6a68da80b24ee8a918c3cd1937f7a75ea59ce0c4d943feb6e50de81a8dca7cdba9440e5c789310390fe3ff4a892cfe3e466703dd04690486c36a8d3bbf9b2925b26cb4165898f92507fb207d48cc0efa6eacd6dd263ad22b73e9a5a57b41fbaee3577011416103f37035858b52b266fcfeebea2c239686051421224b5c73cf34c5f575d78873c7b11ecde275c456733c2a39ea433b9a8834f462f7103c755005b10520a56b0dc0fd4ae04c82d33cd4706920877c56e473afe498204be704ae14b0f5669387010f096766a8a1fe18e66372f5b94b33c7f0b7cdcec903c194008e36c9b7f930d6e3e0c494e4de0a856ca1129828566f077c9395bb51a7a3ec84197861b70c212bf18dd8392dddcc99e4931aaa14e5e574389025f5bd26e1faf070fee908b9e152466cd99a945f43f3b2157ac0ee7c10e358b19b4ecf22beffb220ad9f6c3c8d0b305471d5a52c3c6a5ea883c828b7e5ac2901596fba367358a5f27b3621c3813dc5f076d21dcb58f6d5c249b22e2db6c05988236243fdf8079eae21dc3c388ebe34360a66447ed42030174e78a790a3f16b61171fb591d7d57afdea21875b7af318d25f11f628b5198ec9239234e77faf96256049edafc272a184e6cfb10c93a7c3eb54d3dcdea14433b8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T618 : Nat := 145865941776
private noncomputable def S618 : Nat := 381924
private noncomputable def exps618 : List (Nat × Nat) := [(2, 4), (3, 4), (103, 4)]
private noncomputable def certs618 : List (Nat × Gap) := [(1,⟨rootShift (F618*1) 0xb1a2d79726893c5dbfdb 2404 5, 23805, 381434, 7004, 112227⟩), (103,⟨rootShift (F618*103) 0x8c06279b3a3cdc294df6 2407 5, 18383, 121683, 45264, 299617⟩), (3,⟨rootShift (F618*3) 0xcd1dd3206bda35656ce6 2405 5, 292033, 318176, 275467, 300127⟩), (309,⟨rootShift (F618*309) 0xa1af92fb2d5290f6e407 2408 5, 24346, 150121, 51575, 318019⟩), (2,⟨rootShift (F618*2) 0xfb372375c02586592f2e 2405 5, 207667, 299288, 91450, 131797⟩), (206,⟨rootShift (F618*206) 0xc6061e3f482f9b504772 2408 5, 11971, 40731, 108467, 369056⟩), (6,⟨rootShift (F618*6) 0x910a0d9a2d4fffc0794e 2405 5, 75515, 198662, 71198, 187305⟩), (618,⟨rootShift (F618*618) 0xe4a88688be8e0b185700 2409 5, 139809, 369028, 14278, 37687⟩)]
private theorem check618 : (certs618.all fun (r,w) => w.check (F618*r) S618) = true := by decide +kernel
private theorem sBound618 : T618 < (S618+1)^2 := by decide +kernel
private theorem matches618 : (certs618.map Prod.fst) = cores (exps618.map Prod.fst) := by decide +kernel
private theorem T_eq_618 : divProd 618 = T618 := by decide +kernel
private theorem fact_618_checked : F618*T618 = factorial 618 := by
  change F618*T618 = factFrom 1 0 (600+18)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_618 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 618) : factorial 618/Q+1 ≠ y^2 := by
  rw [T_eq_618] at hd
  exact exclude exps618 certs618 fact_618_checked (by decide +kernel) (by decide +kernel)
    sBound618 matches618 check618 hQ hd
theorem band_609_619 {n Q y : Nat} (lo : 609 ≤ n) (hi : n < 619) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn609 : n=609
  · subst n; exact exclude_609 hQ hd
  by_cases hn610 : n=610
  · subst n; exact exclude_610 hQ hd
  by_cases hn611 : n=611
  · subst n; exact exclude_611 hQ hd
  by_cases hn612 : n=612
  · subst n; exact exclude_612 hQ hd
  by_cases hn613 : n=613
  · subst n; exact exclude_613 hQ hd
  by_cases hn614 : n=614
  · subst n; exact exclude_614 hQ hd
  by_cases hn615 : n=615
  · subst n; exact exclude_615 hQ hd
  by_cases hn616 : n=616
  · subst n; exact exclude_616 hQ hd
  by_cases hn617 : n=617
  · subst n; exact exclude_617 hQ hd
  by_cases hn618 : n=618
  · subst n; exact exclude_618 hQ hd
  omega

private noncomputable def F619 : Nat := 0x11a24f9cc9b3ac68eff68cf0018720b7ec1fe88b46d78d3d1dd1205060f880cd2033d7f5bc03a102020486660ead1f729448ed3a8707bb3d33afffb54fb9e1f80ec5fe443726a53dc8226b963dd3566ac767f98835ec87bf8b3269484fa4b382ea16896916eae73e0a044ab8a2ba3621b4c0bb2b94a1f6468a671bee960ba1d1fe49cafdc9d98cbee606f5d940baa55bc62acfdc17f7863baa72735b708d8fa6187d9125e8c60b8e435b69158d01a3e1a1cec08cec7c1cd9c40782a7c83d516105bf7e182175d08133011740d836ef966f09b257fee5914dda42258109794ac3d3964ebfc8687d516da41de27a715558d7599b3db155e5ec1be1350291ec0b68d87ba95cc24c3eacca0555cc438d0c0833b6b5063b1569a62246914728f36cec334136ff5e62fb6fe3913a7e5c5c3eb1032ea7f77f759e6fb0d2282e484806e4b90dea7fcd01c24ed828278c7a0bfa6af6369f7168ae189aa074562267ce7fdb82a76404a40330d6d4aa302709ba892f2adead19d75caba58fbf6383414521b98dd971f851b8a7ad71a8ae7223f6a6861599cc4d9667d994ad90557c6d8ddb944b052c952543dba1c7194657431e0b84124b5fb7ba6ce848f22302d75e64c17d76743ebfbcc2fb7bd548428a762fa3cc37da22325f7dc74001c6119c055aa5dca5e55d9914af4a8999808c8e9472ce57397512b32efec4a51c8d3b52fd2a978ef3f45cfa53dfd295512e71dbf93c829d22e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T619 : Nat := 619
private noncomputable def S619 : Nat := 24
private noncomputable def exps619 : List (Nat × Nat) := [(619, 1)]
private noncomputable def certs619 : List (Nat × Gap) := [(1,⟨rootShift (F619*1) 0xf3d9cead9bac14e3e8a1 2423 5, 11, 19, 7, 12⟩), (619,⟨rootShift (F619*619) 0x9cd1ae40a9a4b8c109ff 2427 5, 4, 13, 5, 16⟩)]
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
private noncomputable def F620 : Nat := 0x8300f1fc4a0714b98d39bedfa1769dbeb2d030f1fbbff8680d2094595764807f6acac8a0fc89c751383102bacbe14edefafaf2cb18251c1dc5ee8e12ba6602c3fae142e8e110c402eae5fd8215fbd3f3f60560e24358884b969e72795e433cc955a4f9dbafb26e54aedf590e0d125188f02a1bd3c3220eac222303d195053a0b5cba21576907eaef9806de4ac4db0bd0b8d6fa641ecfd233c7dcd180aa8100105885cf74e01d7e2bdfc7c7d8f25fe1d461c79bed7bfd9baaab38452f989043348be7477d5832df6e5314259ea3296d033548d44b45509f387d7cc5364f03ee4b6cd78acc4b835a999625bea3ed3f82ba85c9c8a1da7df919037444b7fe1517d9e35576f408a37c826f7ed193a7f4b891f2ebe13df51a04da7bf8dd763ec993022bc5c7fdd2c2159bf01a17302d00b34d0b6b3faac97ca079fe58b094620576fbcdf04397828e4a9a4cd05f5a0f71cc29bacc7db9b8443ebd7ec70e17b08b85ce8390d37421f4e916380fe15fe2f505406e348fb6deab3a1466c3e3c56c98ea91ea3a922d6192b6a7a6f35dfc3427c194fa71ea049bf7803f2442ac4c612aa1e0cf7e6014520f8f10d07540f99e367b90a031193f26c23b42c82af72ff74445e313f334a6b9b5b2a7984019736c3c9be07f52b77ff1b01ee140aacddc21cc1de738a5c42ac2064e4376146784ac2dc899cb1ee72111ffbecfe7a27b680f999f764558fdf37c33ba5dce46557da4b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T620 : Nat := 56800235584000000
private noncomputable def S620 : Nat := 238328000
private noncomputable def exps620 : List (Nat × Nat) := [(2, 12), (5, 6), (31, 6)]
private noncomputable def certs620 : List (Nat × Gap) := [(1,⟨rootShift (F620*1) 0xb2ee9c14b42edd82c782 2404 5, 218113261, 218190863, 90039668, 90071703⟩), (31,⟨rootShift (F620*31) 0x808c709b8bae3494234d 2406 5, 28497064, 207855951, 12204431, 89018420⟩), (5,⟨rootShift (F620*5) 0xa00aad5f472343d6b119 2405 5, 112061337, 197350000, 76392913, 134534727⟩), (155,⟨rootShift (F620*155) 0xe5f46828c9c28efaf10d 2408 5, 42043301, 235134888, 1044940, 5844019⟩), (2,⟨rootShift (F620*2) 0xfd0c5423cc1c72fd04ed 2405 5, 85783826, 213166325, 90658501, 225279524⟩), (62,⟨rootShift (F620*62) 0xb5cb8fde490d688603f3 2407 5, 40659996, 204286003, 15141619, 76075286⟩), (10,⟨rootShift (F620*10) 0xe25549936760e180dbf5 2406 5, 11760833, 14238319, 193623222, 234411049⟩), (310,⟨rootShift (F620*310) 0xa29a3fec264bab51e28a 2408 5, 182184292, 230756825, 31525297, 39930322⟩)]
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
private noncomputable def F621 : Nat := 0x73bfdcf9c7614c33c24efe8a3d04c6124ba501bac1e0c8b9c91a386685380fd0e125ce40afe2e957918b42a5c08aa901b57b731e18e5683832ceb399e399c26d70c88f601d020f10d47a059c1ddc30eeb039102d5093f04a5eeb509a850255317047da771d01b77fce59d38cfd066e48b8467175a9e78a68cdcdffe181d184b354eadc15d00a4b314e345035b38a7e82b35f157a61381f84b8a83485f28e5c8c37e990eaba40b16b73fef707942839c8b0fda803a3882a7118da1e392f9c6737f59a5987b04791971f660644dd75fe024d1548cf3214b730e7693ab34e0f5820f83bfff4ae271b558dd0598dc4c55e8e948f38253e383bbfc0515a1ebe61e65bd585be92ff95f706747a4765dd136733dbda95f7a44e65db55d2fd985003a254e9cb0819619ab9c151274827e5d67d95d7fc14c61a5b6278873b6b851c6f3547290841841e784ad8f105c29ec6333a55930b1fe659d91762ab52acc958e0a02d9f8c58bc795f271b0b44b001a82dae0c2422beeec6868ad996eaa736409c6273bb111dd511650c016201728035417c04ec7fac74e8436cd2f9c72e593cb57c3e7a2842a5ed2f162bb03083c3ecb0972808ee96f4473f80fa948ca0ccefb70a4882b85ac50928d4ed03a6b2d5ac8d680b1ab3f0aec1f251b2911ecbbdf7aa9b17eec2e4db9a7258068383d07d03fb00146e65ef65828fb1823c5a59a03aa0eb00e44faa5fdac867a03318fa1f37bd6998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T621 : Nat := 148718980881
private noncomputable def S621 : Nat := 385641
private noncomputable def exps621 : List (Nat × Nat) := [(3, 12), (23, 4)]
private noncomputable def certs621 : List (Nat × Gap) := [(1,⟨rootShift (F621*1) 0xbe5b926835a82a8aafac 2418 5, 35587, 102345, 104013, 299132⟩), (23,⟨rootShift (F621*23) 0x9ec4f0ce23489cd527f2 2420 5, 303404, 371417, 19945, 24416⟩), (3,⟨rootShift (F621*3) 0xdbce5f4fd7124352d6f5 2419 5, 210451, 243678, 257802, 298505⟩), (69,⟨rootShift (F621*69) 0xb754bc1ed83a32a4bbd8 2421 5, 45531, 218617, 60619, 291062⟩)]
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
private noncomputable def F622 : Nat := 0x671962a0d657e4ed3d07bf5d254727ab20308698a650240b54a3b6714242255faa52871969df3696a83241ee9e302497b68f56bfe0b6cb6856316e471b5ecb8a885d1652a76513a019e91f3dd4f840d3c94e76bc111cb60ddbb39d72f1397b946bfe70a33174ffcdac3e393d91ac55563ee00af6e67b5f4d1b1ec0054bc2d8a797639904d5483428d4d7c7c4bc38ddece862e5cf6021b3360b7a3d7f897ae199cde91296ea940a1a7a945b7246b99d93084b789d50153c2057c9413586abbec08b9a56d9e8704d24296109bb4213d952be15762f88cfc3e0cf1fa85ab6eef7cc88d675b4038dc2a170cdc282153a56c0369e0e060190f20fccde6ff440cd575a3f58bf5e5da86a6fe6f32d4749c8d022801a57b8993289a9cba91b298ed090824113ab48b5336d8b83cc73787205a83d60ebac0d91e28d2ed4b8082b914140f56727274dd84f734613c78cd430de2420dd5cad6e58b741c6442b411bb3c6cfdbf2f061c208a77cda84b1ecd3c36fe883810b3bb9d58198a5a5dcf669174b6673326a5a014009e510948fc4a764ccdabe86ff9d9c76d56f57c56a61d3d81065fad3bd5e3173c69cfea4e93fe044eeffaa921c3bf2f74f2a0b7b7f35a3026405d55bf451943db646ceac2ee2f2894aa02864b43c0633739f4812f6a1a529ab23a76fed9ba9b459bc9181c446ce741a7e36eaf6922110b6428a415ae44e1e64a26b7c76c4a72395ec153cc1883c331caa8a606acd4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T622 : Nat := 386884
private noncomputable def S622 : Nat := 622
private noncomputable def exps622 : List (Nat × Nat) := [(2, 2), (311, 2)]
private noncomputable def certs622 : List (Nat × Gap) := [(1,⟨rootShift (F622*1) 0xc9b2c84f408ab8283382 2432 5, 158, 191, 407, 492⟩), (311,⟨rootShift (F622*311) 0x16dfe139d2971927a524a 2436 5, 2, 129, 9, 580⟩), (2,⟨rootShift (F622*2) 0x8e9f4e08d17e557dbcee 2432 5, 202, 287, 385, 547⟩), (622,⟨rootShift (F622*622) 0x102cbb788e8381c1a2bf8 2436 5, 83, 146, 278, 489⟩)]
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
private noncomputable def F623 : Nat := 0xfa18be9d9790efca330d1fde24e33017a91210faf69fed1c89e53243c82ed9da05a2746c06045b6cc805789ae19e462c0b06616d89c85d5569cad9629d8f51ff7ab9976a564857ce5b00594cf1ccfbb75f82ea145ee7593d4a24c7b75f0db514e6754ea74cf2baeeb3450a6df69e2595751e70af221796eace18883c1a1fb640672ac3da4445c88b3daf854f00e86e87b570c72a57b981526d5829b0532414a2337335447fa67517d2330abf663c237cca9641512d641a1aa7f492d699b848873f557d2c79f7330342175109cc88b6da3cc82ef4e34aa3adc9da8dcdedd9cf8a8033d79a68b29bea0c33212a1a3c64e448e854f56360208ed0e91ec4954fcd829e8eda3c53c59e992bea14e4626362f5486ebef9c7cf816bf8ad15e0910b7ca5ad48e351a02f1f533c65649d356a4b685bc86dc319c0481c515a4998fde94a44e9d297c94f7a34cc52bddecf0822926344542933844a764d8ae5dea02cfabe86f4a1a1d6ffd8165c6dd1bd78bae0f2e4721115fc99160a06ae38665b1d579e16a8f48aadef47ab34e3585c01bf3fa638fa6b149df199d18429b83b09304e25eadc68c41d22b7487b8fd2314cb5ce4399f603e2f6f50135e88dc0fb38dd3da38b3f0ae159052fc4f876d43a5709c3fab60491b12b5ea5a4b6bd763ca654fb8ef535e06e7dbdaa5982a35ee7c7db1158589f327169989f8460daccfa86aaff9c4eb7578ddf6f20316b45f4abf938fb631d31a80f8b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T623 : Nat := 388129
private noncomputable def S623 : Nat := 623
private noncomputable def exps623 : List (Nat × Nat) := [(7, 2), (89, 2)]
private noncomputable def certs623 : List (Nat × Gap) := [(1,⟨rootShift (F623*1) 0x10300f3da6c1268f81942 2436 5, 267, 383, 389, 558⟩), (89,⟨rootShift (F623*89) 0x1b744f980d07e3c6f0153 2440 5, 333, 374, 398, 447⟩), (7,⟨rootShift (F623*7) 0x18793aa71a0038fa53700 2438 5, 154, 163, 445, 471⟩), (623,⟨rootShift (F623*623) 0x14c0e7565a9a35855f061 2441 5, 261, 487, 82, 153⟩)]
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
private noncomputable def F624 : Nat := 0x7cd63432d9f2f417bb53ca46965a3b4291bdfafb845b28bb7ad30e8e8c487149f33e8b3aee8e0d982fb1e42bab6fcf03b24a4df998b54ef84b68f229356e37f13ff4806b6a8d8b0ad6affdc8a771b8e647039ab431b99af85a7fabf5b7d0c9583dc757745852af979f7f6875a4d2ac4fe7b3271a3a7bff2acaf9939464625acbbecd24dcfbe2742bade31fde155b0380ba3e255bdacaae081e32be8154b539767f73e9c895f8f8e352891086807481c6bc678c4bc8acbb487421d00e1f112b1015b4961a04bb14db209a83452349ca7eb165573ad9c3d0d8c72ab213663c4c22cefe7f353a8d8a65adebfb02e0465813d657227502a56b157bd7b350f90f211cfd4d57436623867867db25abb5b598c3bbb403c40b0d9f57f252890895e88b9a9601281b4dd69bc88e92a35f97aa98a505baec9f3f1b0cb0322819fe618346fd83869a4de7688f5be5a47f43af62f91051ffc45b20357f6f502fe827de935040f4bfe31b80870d2f29862189b882e0cddac91a70866499a37f06086a2753b0b7b32f2edc2ad586f686a7bd51254367641eae41a603b0455183deaa20df59ba0e3f1a999838cdd6e3359d820d06f99f70538e180d927b34ae7fc4a5455275d260e56b7d3e7f52c54b7a1cc7cbba4dea3d07bf2de688f17fe61740001628773ee06ba5cbb6d4ac733cea22fffbe5ea76f9ad149dbbc1ce3a560c5b4431eb1864343d473322cdf7a21dc7c25921f3a57bcdd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T624 : Nat := 8950471145486672944353509376
private noncomputable def S624 : Nat := 94606929690624
private noncomputable def exps624 : List (Nat × Nat) := [(2, 40), (3, 10), (13, 10)]
private noncomputable def certs624 : List (Nat × Gap) := [(1,⟨rootShift (F624*1) 0xb74c662266d02bd4be1a 2404 5, 8378707289133, 37177427153986, 15433360644772, 68479852716227⟩), (13,⟨rootShift (F624*13) 0xcb59f255fa566fecb0ca 2406 5, 33281218479017, 66128587210644, 39748908836024, 78979655932615⟩), (3,⟨rootShift (F624*3) 0xd3a7a0f56f4c5c0777cf 2405 5, 26497587018365, 50330255423299, 42856783450779, 81403369152208⟩), (39,⟨rootShift (F624*39) 0xeacf56c851cffeb26c6b 2407 5, 17204798403275, 82222265763543, 2889370358607, 13808390656264⟩), (2,⟨rootShift (F624*2) 0x819c8f8aa74e5640d202 2404 5, 26080365479248, 64348731270225, 13592921161441, 33538150824263⟩), (26,⟨rootShift (F624*26) 0x8fca86ee3dc50ecb0f55 2406 5, 12445517200633, 34544279873813, 22521253109170, 62510899143073⟩), (6,⟨rootShift (F624*6) 0x95a99c7f224aadd494c8 2405 5, 70333582801341, 71068121824940, 25676545700321, 25944702447879⟩), (78,⟨rootShift (F624*78) 0xa60922ab78d76d4d58d3 2407 5, 5867426008866, 18597706505279, 28438572127037, 90140415413617⟩)]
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
private noncomputable def F625 : Nat := 0x3b26e22cb4db98ed128e0afd0d0bfe8b08a94ca5de1f5700b5703357ea26ce260edd62f261653aa63d3f35ececb07538731fb6591f709d2849b58383d50d9af1d96e5f2ad8ea2e2250efb8f96df5aabdf0948355b012cce8e634cfe04868ab7965c85be61e501dec16705767c7b88e8ffdcdcb17bfa87b32e8ed9cea34f5f7daa4cea47f034a8c960797aab7fa2e76a0cd8794ceb9bf633e2ffddadc22c1fb394db94007ff058b24591f2b26f5dfd7acd7a47ff523d6987c252b41dad35932bcbc66114b19b5a23692aff33b65458703992467e3dcb95b6ffc8e86a4c4c53dde4888b95f1a6678eccc3dfc1071e21082846e01af58908092b29debdfcceef53a183f580ee8caf251914885789ca8af934cb8c987d33920609dce0d16ed3b0abb5ff5663ffa5ed47690a0334b05e38674d22e6b44c54daddac4141ff5a5b5a6236e37be3a4bf3e727ab982a5e2f6bcaf2745838aff0d1b5de067114aa851520a1da8c915f88d4b1ffe37922a608af8cf4075be8dd10a69eed1abc23154e1c8a7e1053cc0c5865069f06038fb0b2019b2ad70b1d2f990b20938466e1b4a837d29f5b812b66a82b7212b79146054e82621888df79a165711248afc63a6f6f8ba40955d9573773345a42fa0128c532634ec2bd3c4b4d9e01e2866d137313eaa5916493bc7f37163a16b879948d3c1af29d50aa4ccc5b7064928aad7b4a40a82826122f4cbb24291a3ac0dc14b8d9f0731b1d2e818e241a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T625 : Nat := 9765625
private noncomputable def S625 : Nat := 3125
private noncomputable def exps625 : List (Nat × Nat) := [(5, 10)]
private noncomputable def certs625 : List (Nat × Gap) := [(1,⟨rootShift (F625*1) 0x10a48cb38f2acd71d9d7b 2443 5, 1222, 2027, 1559, 2586⟩), (5,⟨rootShift (F625*5) 0x1dc580baa9f0f5b9720db 2445 5, 309, 1834, 448, 2659⟩)]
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
private noncomputable def F626 : Nat := 0xe1493d343b92233d7ad26aabf155a59cb8956d7d862ae978b8b9e5be427a32f3c4db1ccf47a0ae6ebf55a272d6b24bb765fcd0702998ca61e4b0116358d6af22e45979ca40c8ae782256eedeb7f5e28d3a9bd2df20d5b78007493c20ec219c8b6611eb14ac42b277df57254cc17afb6f9aa746af857c89023e7b925e44e4359bcd03ed65ed644f3b412826d29584f3b9699bb88bbe56286981b3dc50261db6abb50389016663c25793fdfb61d99cde01ad7bcbb2aa0268ecb367a9c329e053bb55bca10686ecf44fcf7435209cf58ff7fc9f8ed88b5ab7e7061ad725560c1d0da0575938acd067c7fbb4b980ef5f70ff086236f42e2b2c0968f213a5bc9c23816872ec16c115b371c94b9e41a26536095809501601c38bc8b7d315e00674411d1477f15f881ca65c9eb6d8196dc9a7c0d815804811ba99768a9b9726c259a4b15463e4e5e56cd035305ed16256fefad9ddb3a6a97fecd2da5c7155673473c5c6cdd38242d4e0575dc3a8cd3b9463b3d4b5d33b1d7e36d2ff90b960a16642b44ca81d8dcf282a854996dec2b8607d8ee4bd3c258a2b178310c3a3bafd6a2f94f9e69771d5504aebe960f35c02dbccb70d0437a23ae759b7a732ecd81afb21c3df878bdbc42610b7329a44da964d08fcbe1707449c714c904067d1b1505fe990184fc3191bf6dd3f491b581e39c0615f291e59e567f8cd25c4aab591de81e16188254f1e71cb85608adb2dbefd3330ef2fa23a3fa549743280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T626 : Nat := 391876
private noncomputable def S626 : Nat := 626
private noncomputable def exps626 : List (Nat × Nat) := [(2, 2), (313, 2)]
private noncomputable def certs626 : List (Nat × Gap) := [(1,⟨rootShift (F626*1) 0x110e4aa9c34eb9a881c79 2450 5, 144, 467, 107, 347⟩), (313,⟨rootShift (F626*313) 0x1ed984446b71679a2997a 2455 5, 615, 622, 88, 89⟩), (2,⟨rootShift (F626*2) 0x181ede6e7236e4d5e3f85 2451 5, 363, 607, 61, 102⟩), (626,⟨rootShift (F626*626) 0x15d063392d078607d531f 2455 5, 423, 449, 179, 190⟩)]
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
private noncomputable def F627 : Nat := 0x5bb08de6b9ae2a930ffd69878bbbd11ef3c194cff05c7e903496ef7c0744c28b41aa7bedd44d1ee6dab446637e00452d9186749352a752b72869f41acd4225f7e0af5a59978b53348c9295f52a23c39ac1bff864893175b4d9bc60b315bc0ca0dc96ee323a2908e33414e094bee5bec9d70e9b098c93f46b6fb55bf6f0aee59f7ab2f126887bc78df30526b8114bb5683e1c7f0bbd6e2fd18b956820913401add8e0b9ff7c84c666a138bd54f4c08faac1deb987830cfa73eacc78be1a4063584e03f50269fc623621591ce0c2b779e180054f77d780bfdac215559bf5166330ee35c2828971d739c776a518461890b65039823feef8ae531d637273e287dd2f248572bb47f8a2a0781bb4c7de2d0357b1a51740a0cdecec839333c266c27f24d75a5991cec08a072ededa26765f54846e7517a7e46ca60d45ab7cff8dc0bf02275f60175779ec038416ed24d49b627a79ff85de0a9e831450dd4cc17a44c6a10991c03454e85e0ee01a275485b7c73f0028368a8fc3cba6c02cba7bac7fe80fb3f5574f713a5bef2220fe9bf06196645886e3af5d044e909f2830e30ece4c65435e3fd86350bfbcabbe44b4483b6244b355eab9d068b9bdecfd3a636c79a2e1d054b00c3f4e710a1553a52fa1521f8142fb0f4fbe4cd7650b77f0b088ab2dd75c90851f5e5f4ba59288b73f6b922a4eb7fe5ed5a90adec59566b62277199c7b368bc445e60e3ab6c4547c96f02fa03537267cc4f87e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T627 : Nat := 154550410641
private noncomputable def S627 : Nat := 393129
private noncomputable def exps627 : List (Nat × Nat) := [(3, 4), (11, 4), (19, 4)]
private noncomputable def certs627 : List (Nat × Gap) := [(1,⟨rootShift (F627*1) 0x1abc274767e89890d22ae 2446 5, 40695, 175091, 66581, 286466⟩), (19,⟨rootShift (F627*19) 0x1888a03cfb59b6925ddea 2448 5, 32584, 345673, 17249, 182989⟩), (11,⟨rootShift (F627*11) 0x101f2e07eb8fef927d264 2447 5, 54990, 238579, 70339, 305172⟩), (209,⟨rootShift (F627*209) 0x1d96b849d1b442cf169ad 2450 5, 134677, 191737, 254312, 362059⟩), (3,⟨rootShift (F627*3) 0x1edef299773cf3aa88359 2447 5, 27347, 95321, 103863, 362026⟩), (57,⟨rootShift (F627*57) 0x1c543dfd1abd4b56a6e7b 2449 5, 35489, 220135, 60180, 373291⟩), (33,⟨rootShift (F627*33) 0x129da8208d1ca90d0b9a3 2448 5, 86214, 385937, 28277, 126582⟩), (627,⟨rootShift (F627*627) 0x1115443d412a746f1d62e 2450 5, 347299, 389527, 49190, 55171⟩)]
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
private noncomputable def F628 : Nat := 0x224441a0d3fb2f0c8fd8eec9aec61b2e0a0091bbae6767d145dd2dc3fba9ed36f0441b24b3fdee14dcb860326c3961c027df2f00c1bf94650630e5c9425754713347ceb90b3c34e815071501038347d03044148aae05e13d4bcf2c98e7621899a386ba4c13054b189c680e18ec9ea85e2e9bab7ed4d009bb6fa80ad6c3ad069bcc171ad8a74df084ff61f17d302c2b1a3a349b00d9dabda5b5b695c2ddd9c1bd5a1c38cb7b5d2f83448c331bab13c8c8d6c8204def05dec68745cebb22e0e736ce4e38b5074ed316c620f67644fe0e7c8c0a77292eeaaf753d9a9518cef7ba93f06901d374d23a078a79247e9d0c38b545207eac832dc5219dbf126fb319f4e56668da71c6e830efab5fa454ad6298e172acb3b655a2fc23b6b96f7d9caafe609144483495607aa24393e8eec9dfcb5583868e52bfafd2e6f92e17a601ef1b93349bd52debd6f5ee16cb24db0205223c9b70ccc540f86365779a1ef97a6a13dd2e1834edcb46feb2ee339f9c122353f143488e3709f9876afef41312096914e09ae01736230d920230008c571c8b22ca0f41e2054696b6d6aa8437faafd08e247b66f1adb50fb061fc7cc71a8df33b4503ceeaeaa3e93f2be8a03f5f07e3d50ed01ab657a17fd8fcaf3272c548e44bbd21d199e8bb8d7c3861a7a73ec23fe08c5cec8b0a4b527de33ed1affc310b02ee07dd8f2b746f8032d7fe98cb50b2416df6bace9a645748b1968388d6737b2c2ba3bcdecc43eab4766e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T628 : Nat := 247673152
private noncomputable def S628 : Nat := 15737
private noncomputable def exps628 : List (Nat × Nat) := [(2, 6), (157, 3)]
private noncomputable def certs628 : List (Nat × Gap) := [(1,⟨rootShift (F628*1) 0x15ddc2833d6681ba1a3ae 2455 5, 14063, 14699, 9309, 9730⟩), (157,⟨rootShift (F628*157) 0x1bebff76b86f5764b5aa5 2459 5, 3267, 12340, 1270, 4797⟩), (2,⟨rootShift (F628*2) 0x1eec6d87893ce7accd07c 2456 5, 1292, 1315, 15167, 15437⟩), (314,⟨rootShift (F628*314) 0x13be65d59d03fd58a1bc5 2459 5, 296, 3387, 1123, 12850⟩)]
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

private noncomputable def F629 : Nat := 0xcde1f3f5b67edaccd0a0587b5e87a2baf37ce09ce9268fa2c726efdfe37cc6431a4671df0ae86c4c8561bf15e8e9c494cca27d9218cee2274fb32e601b61bd9560c5089b81cfa285f22f0b42a5c4ece8b6dbe2d47e65401f82494adcc6a02f8593efeecc71ec61cec0a2d8fa27905025845403432683a37c085d2167efdaae07105c038ee4aee39a2aed4146b209926c09c57e0f9f0fd5348fe27bc557c336912b15a5c6e2c84464fcb27a447b8287517138613805da82d1e62d2d8959b0661be22cb7d11302222ada7f10b4694a1b9000496f1f7c3bae1381b3e4b26d2a36b0046839db651a4395c4318414e15584f82c14715160e928eca14d63c77fba8df8f5c61c9b4bf1c73ed18d7461d1e8ba67572a3385256eaac8531b5ed12c9bb23d6e7c1886c305abcaa351c47431a1f4244da1ea4147a66548664316e0804cb94e9332276d55aa742dc0b9093609bfa9ab248518ea1a7697d4066e702ee149f2377b36505f699a663cf9f8d3dbe96bd982ca069be5e20489430cfa1a08ec1cb0e6b1a0aa3a0ba4a7f74d89e6ac1fca53f85827786bb2122a205cc29372e8ecda9d0d7d817bd027c150a334676cc9944735b1f4c8c86641ff3e80ac94446111b081969eab4611a67d55492fc8eb95f65bf66e08e281fdcfd4b9c455ba89b53a1f23633183dba8bf2b8600ee2a9b04f9e35ac8679fdebb9567bc6b8a845e7eb5c7147d2ce53e002a6f7758ba5b1235b4b004401478dd113e2769ffd3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T629 : Nat := 395641
private noncomputable def S629 : Nat := 629
private noncomputable def exps629 : List (Nat × Nat) := [(17, 2), (37, 2)]
private noncomputable def certs629 : List (Nat × Gap) := [(1,⟨rootShift (F629*1) 0x11d7692cc1415cc9f9904 2464 5, 350, 463, 127, 168⟩), (37,⟨rootShift (F629*37) 0x2eee0b20864895f120846 2467 5, 69, 551, 68, 543⟩), (17,⟨rootShift (F629*17) 0x114f0a14328f1d12ec09c 2466 5, 499, 621, 45, 56⟩), (629,⟨rootShift (F629*629) 0x2d87558bc6022fed97190 2469 5, 75, 143, 257, 490⟩)]
private theorem check629 : (certs629.all fun (r,w) => w.check (F629*r) S629) = true := by decide +kernel
private theorem sBound629 : T629 < (S629+1)^2 := by decide +kernel
private theorem matches629 : (certs629.map Prod.fst) = cores (exps629.map Prod.fst) := by decide +kernel
private theorem T_eq_629 : divProd 629 = T629 := by decide +kernel
private theorem fact_629_checked : F629*T629 = factorial 629 := by
  change F629*T629 = factFrom 1 0 (600+29)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_629 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 629) : factorial 629/Q+1 ≠ y^2 := by
  rw [T_eq_629] at hd
  exact exclude exps629 certs629 fact_629_checked (by decide +kernel) (by decide +kernel)
    sBound629 matches629 check629 hQ hd
private noncomputable def F630 : Nat := 0xfdeb2c26e08f7c438eb2de899a10ed7776778b0985f23014c950b1e8e81edbc7dc3ff120900888ec0740a866d2f0f5e27ff5fb1dc0f9a399303a154fc299ddc5ded0f9b575229d5ffa5605e2079b0c12ac14e218c267d310cff0fa6f85cb3963f133368783f21be7fbea77ce61757c826d48aa7c810518dae2ae3e97ff9a79685527e4b172ba142f3260f6757143129a8d0658823650ba42ac8914b73723f33671df16dccad84c7210296ffc12efbba2d2e3dfec8bbfca3c40bd1b842db85a6eee8e4d1022b2f05e3fa0f46788684076524850d59caa3899bc12d790205c7ecda9ead120f82d69568af3800daf95b6a4e0853d267abb8945d3202dfa9cbbec28d427336bd4a557da2a651c7dba86068c4fcdc1fc3be3b2d11e9514bda8923b195f49adfa1f5879242464663b7a1b2a963201c3c26bfe91d0e3fd4c64bd484c005377cc01b9a1199797806090480e8b902b936b105736905b21e4ef52eaeff75cb54ec13491af18ca16af45c271c631b5cbcfaf004985386055285d360b3ffa424153997606135ffe3a3733647a36285f791e2d670875ee5f2c918f6913fc88648fa2b19d7cad83d3a0c40e0f9e5ed40374503d373f1c59169c5722fa9703138bac9cf31fd351735a67fe05155df61f98e9238a0428976cda451f88db1fa6be70144037e61c5892c04510938121fc32e9888815b9d611baaad47e3b828968ca31986cb89b707b39dcb182d7db4ff6091585000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T630 : Nat := 3909188328478827879681000000000000
private noncomputable def S630 : Nat := 62523502209000000
private noncomputable def exps630 : List (Nat × Nat) := [(2, 12), (3, 24), (5, 12), (7, 12)]
private noncomputable def certs630 : List (Nat × Gap) := [(1,⟨rootShift (F630*1) 0x80860651bf835167f501 2422 5, 2703551950510297, 7043396958798614, 23906175673323950, 62281283332548267⟩), (7,⟨rootShift (F630*7) 0xc24f2f88f9a1658e2f92 2424 5, 11408762208414313, 30661046199782573, 18697062998190251, 50248353144300894⟩), (5,⟨rootShift (F630*5) 0xe5e8ee5842064e48aa47 2424 5, 18348623112454312, 51858047916720791, 18184273243143679, 51393551842787449⟩), (35,⟨rootShift (F630*35) 0xadcba8685ee57bcf3f5a 2425 5, 3537603014360086, 3944186912880959, 55732304642690191, 62137731595119688⟩), (3,⟨rootShift (F630*3) 0x9467fc516bed538b1b9d 2423 5, 40351393414554872, 61871831890250475, 460895037506755, 706702244125792⟩), (21,⟨rootShift (F630*21) 0xe05e7bb8e18d72f4a7ed 2425 5, 9725000853175916, 56790360026255613, 1628367795849981, 9509057611165222⟩), (15,⟨rootShift (F630*15) 0x84bd10a2490321df289f 2424 5, 36036385671111412, 49648949137749649, 14481379450466269, 19951647713578215⟩), (105,⟨rootShift (F630*105) 0xc8ae8a904a6b8b944a99 2426 5, 17081846703762824, 48328440039328403, 5052351644149043, 14294255049020697⟩), (2,⟨rootShift (F630*2) 0xb5c27d526ba76908bbe8 2423 5, 9985917359729860, 61844949474615983, 3992917042295767, 24729000235166686⟩), (14,⟨rootShift (F630*14) 0x8965be71343052c3e351 2424 5, 19093306482819707, 57523497732329722, 4494707687033711, 13541463217762463⟩), (10,⟨rootShift (F630*10) 0xa2922292e81c09cc1f6d 2424 5, 41841944968156410, 57193360138641211, 16027287173125141, 21907547749885575⟩), (70,⟨rootShift (F630*70) 0xf5c8b4b80d92d94a5343 2426 5, 1294988354450308, 23433318962436715, 3190597234068767, 57735100404310813⟩), (6,⟨rootShift (F630*6) 0xd1e0c804b14e349d8fd7 2424 5, 40254757452559177, 62458461638649222, 91771963947140, 142391509784927⟩), (42,⟨rootShift (F630*42) 0x9ea7241ae39e7cc9ff0a 2425 5, 25483192465349144, 28985895791644217, 35522998205402105, 40405688007444186⟩), (30,⟨rootShift (F630*30) 0xbbb87ba2d457d7c5283c 2425 5, 12901793255020965, 57882680945767259, 8130801443940014, 36478075296223525⟩), (210,⟨rootShift (F630*210) 0x8de749589b0bdfaf5fc4 2426 5, 18155678044704349, 52888928106587300, 3573361581438915, 10409485303397351⟩)]
private theorem check630 : (certs630.all fun (r,w) => w.check (F630*r) S630) = true := by decide +kernel
private theorem sBound630 : T630 < (S630+1)^2 := by decide +kernel
private theorem matches630 : (certs630.map Prod.fst) = cores (exps630.map Prod.fst) := by decide +kernel
private theorem T_eq_630 : divProd 630 = T630 := by decide +kernel
private theorem fact_630_checked : F630*T630 = factorial 630 := by
  change F630*T630 = factFrom 1 0 (600+30)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_630 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 630) : factorial 630/Q+1 ≠ y^2 := by
  rw [T_eq_630] at hd
  exact exclude exps630 certs630 fact_630_checked (by decide +kernel) (by decide +kernel)
    sBound630 matches630 check630 hQ hd
private noncomputable def F631 : Nat := 0xbf2bbcb1a3991d8ac41accd4807ca85675eadd896e1b527014ad2c87f1c0cf2ba87617fac06f1a0fdf0d369fe0c968d96f3e81bd3c3be00a5ca06d1dd9c4bc3b12e496c842e0cd8d593ca321bf0db1f607f80edf3c2ad7a952dc85e8084b5af03eba747ed642bd9096a26888b12c086bfae5ce6bc8964600cd3f802785f0eff41c6ce6be8030b25fabc4f051fdc21d0d28bbf6b32b6425f2cdf9892d9fc61b2bd5e0b28b2718cdf3c35ff74dd1c7f250593bb7a32da7038598655836f65fa65ae2a82ab6a351143eecd842f5c86b7eec207045caad134437ca873833b51a3cade5815d310ae610d4f0508f6283e0b1dfee4413bcab2698bdb36e574e84c35126d84b871310f3d473baf7da0a37b7fb848b1efbecb7d028b2836802f46cf8f7d63051e1c197fb3a8a1ae96d1f6fb1e1534e74c5bfa48b87c5e7ad432a504ecffbacb3c42082cd72bbf5df6a7feb79f0b31008fdc6f58a2fc8b4f6695967601494f23d5cb0835640f1ecd57c063b94e470b78c7ae3b3d1def4cefa23dfa0471fb6bd8c0fec316898807fc19c945d3c99d70ac27a2448eb31723ce902c3608b754d9bef414b45499940c4fe237d3891e16855344d4e65038f83a5137cb5b09c8a09e3f08cfcf7b4bebe9687a6a1db2dc4528c0ca8ab9dacc4a950b80ce6a95fbdbad42918cd02094e311f9d601243db6a36c0df772ec4806a43ca2f3a753bfe0948666d66b2b83e6671b2b231709c0e1db1b35632f5d30d9a107e79cdca215000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T631 : Nat := 631
private noncomputable def S631 : Nat := 25
private noncomputable def exps631 : List (Nat × Nat) := [(631, 1)]
private noncomputable def certs631 : List (Nat × Gap) := [(1,⟨rootShift (F631*1) 0x2507cc579d592800894ab 2478 5, 8, 25, 1, 3⟩), (631,⟨rootShift (F631*631) 0x2f2c505921ab04cf4b027 2483 5, 3, 10, 7, 23⟩)]
private theorem check631 : (certs631.all fun (r,w) => w.check (F631*r) S631) = true := by decide +kernel
private theorem sBound631 : T631 < (S631+1)^2 := by decide +kernel
private theorem matches631 : (certs631.map Prod.fst) = cores (exps631.map Prod.fst) := by decide +kernel
private theorem T_eq_631 : divProd 631 = T631 := by decide +kernel
private theorem fact_631_checked : F631*T631 = factorial 631 := by
  change F631*T631 = factFrom 1 0 (600+31)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_631 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 631) : factorial 631/Q+1 ≠ y^2 := by
  rw [T_eq_631] at hd
  exact exclude exps631 certs631 fact_631_checked (by decide +kernel) (by decide +kernel)
    sBound631 matches631 check631 hQ hd
private noncomputable def F632 : Nat := 0x1f5124e06a566e8a7b54f6b4ce11fc5d9db66b8ca108f4432b96e776af188e7b511ed3d16cde646792c70c7fd974ec4269efdc16a3eb5ad0a79c6c7171b33dca8dfcd45a1b2b4fe9239dda525ab4f46a31b1c78718020bd1bd591a0b74d526a4a3856733984171a40d7f13931bcbb637d96073cfd213f52e288ad38f62e7471f3ec061fafca177b3277d0dc11fe89618f25b69e234a29d513cc696b2132bda4de485435ff66ff98561b6a9ec8d8628038bdb7fa75ac43c0fd5c7ebdcb26a2a57f7c866bd21572561b2f549be94176f72e53b3a13f4c909d364e730cbe44054cf143776914134e242a7062a049cd241054a19e5280a2e16a2dd1a35144f14ff0ea98acfc68d5e5b64d835027d93462f1234db57332d50f41bace5d6624a03281835743b5732b88e137dab339e87009f8879a757b3c5cfe58037e5a5f39835ff0eb39d4e1c365facf5c86b48f4a28d5e4f362ac1bdbfd413890f09430ce93d3208c1f1942c71e2ce6f5df16ca511fef65be2007bcf98f9a92f71ad0943c023032d94af954df4fa1bb8847acdd7214150ac1cde5162822e527a40e37c69ad20370e323145ae5fc376e020eb2f19a59af41d8bf5666c2f248e0ff938c3c89003853b2741bca0786a3c18b4ca0f529b87355b7bf822bcfbedcf81a78e154fb5920463b1b936f18d6e6fad73c4dec45c33719ed7182647559652aaefebae8c1af29fd73d58609f75521a475c0a98ac955f140eff675e97f50f7d651acb59ab68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T632 : Nat := 159539531776
private noncomputable def S632 : Nat := 399424
private noncomputable def exps632 : List (Nat × Nat) := [(2, 12), (79, 4)]
private noncomputable def certs632 : List (Nat × Gap) := [(1,⟨rootShift (F632*1) 0x2dbee5002b93a9f20c399 2469 5, 62139, 90578, 261572, 381285⟩), (79,⟨rootShift (F632*79) 0x292ca0ebe142531120997 2472 5, 178858, 321337, 49529, 88984⟩), (2,⟨rootShift (F632*2) 0x2058da5a2fdd481a9b90d 2469 5, 224779, 391967, 211739, 369228⟩), (158,⟨rootShift (F632*158) 0x3a3ab32e058f19efe0970 2473 5, 66477, 339776, 68060, 347867⟩)]
private theorem check632 : (certs632.all fun (r,w) => w.check (F632*r) S632) = true := by decide +kernel
private theorem sBound632 : T632 < (S632+1)^2 := by decide +kernel
private theorem matches632 : (certs632.map Prod.fst) = cores (exps632.map Prod.fst) := by decide +kernel
private theorem T_eq_632 : divProd 632 = T632 := by decide +kernel
private theorem fact_632_checked : F632*T632 = factorial 632 := by
  change F632*T632 = factFrom 1 0 (600+32)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_632 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 632) : factorial 632/Q+1 ≠ y^2 := by
  rw [T_eq_632] at hd
  exact exclude exps632 certs632 fact_632_checked (by decide +kernel) (by decide +kernel)
    sBound632 matches632 check632 hQ hd
private noncomputable def F633 : Nat := 0x1d6763cfde80dc6b1294d5401ce73144fd2305c90c1549a61e7757219b9737acd99f63cb4b3ae550db4c7a1fe006e3e4cfc246df7a039ebf0a735d24b2450c186cfe5bb1b0351e609699f8cf5c3e2b397031b10ae71c8048054a02310ec121d81e90819f6789ca303d664e2be7f22100631e055bc62593f27dccba70bee69910a93db03d4afb755b4771505dc94ff893cf57effb5c4809bb89362ec4b1597f242a9e18cec1c1baa41b578a43ad8a565e6ebfa4dde66c7f7776b45bd2618d40239b97197522babc3ef3a80bef8ca33ea89374fbf5e5079e413a99a578ae066bf83dcb332e68e320f69a7d1c7c9e27f3e6f967b05c0df613f246fd3a03c299447a5aca1e85ac9cec05b572d80826bed338dcdb9af49040041936b728edac203c9bfd4018510e930d20589bc5a35293508a81f3e7c89ef9dcc2581491d101b4ba8dc1438ba27362b91b926ecf4c9e4f2e69af06598ac045ff6877f28deefd90143a2f8fe2986a9549b741fb898ea14b9ad60aa05fc6d8efd2395af27a87c35986274f68913ec93a074f966145e0fa4fef4ad87a92382ac386277e1f42d3ba1b300f7c695a0f9db48b2fe3e923b344d33232578cfbd49476d6d0c739a48468f9c88a293a3d684206dedee4759a25a05dd753321ada95a00d51df54063acca9aa0cef5b27ba226ec00135882e54068664f7847fbe39cb22b8aefac69d192944c9fb793da9a3f8729bca5bd7e0b12f886b78418a946852ba5af5ce0535ba6efe0aa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T633 : Nat := 400689
private noncomputable def S633 : Nat := 633
private noncomputable def exps633 : List (Nat × Nat) := [(3, 2), (211, 2)]
private noncomputable def certs633 : List (Nat × Gap) := [(1,⟨rootShift (F633*1) 0x2f35dd3797759634de996 2483 5, 243, 620, 107, 273⟩), (211,⟨rootShift (F633*211) 0x3400673786467f9909c49 2487 5, 491, 622, 15, 19⟩), (3,⟨rootShift (F633*3) 0x36838dc6f58784fb32d50 2484 5, 383, 438, 195, 223⟩), (633,⟨rootShift (F633*633) 0x3c0bd6d156b12bdc21464 2488 5, 296, 347, 267, 313⟩)]
private theorem check633 : (certs633.all fun (r,w) => w.check (F633*r) S633) = true := by decide +kernel
private theorem sBound633 : T633 < (S633+1)^2 := by decide +kernel
private theorem matches633 : (certs633.map Prod.fst) = cores (exps633.map Prod.fst) := by decide +kernel
private theorem T_eq_633 : divProd 633 = T633 := by decide +kernel
private theorem fact_633_checked : F633*T633 = factorial 633 := by
  change F633*T633 = factFrom 1 0 (600+33)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_633 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 633) : factorial 633/Q+1 ≠ y^2 := by
  rw [T_eq_633] at hd
  exact exclude exps633 certs633 fact_633_checked (by decide +kernel) (by decide +kernel)
    sBound633 matches633 check633 hQ hd
private noncomputable def F634 : Nat := 0x48974a48a0b63fdb2802971348aac06231242936fb4bb094717b5026d1001654870e26ff2648dc8689bc5dc455dc77b8b205d42b81153152e2b4ff64346d1d22fb8d411afa07db343426cdbc467fe22d63ae899e8060b1f02fb1d8a81ae320a7095fcd27b0a4cfb5f28216ccdea0f2b6621f4ae7654e98e3398650bc8a575182e340d008a79e857a22d0833a08bbedcd3268b0d232fac59116e5f4671f6ddb0162b528584ff9b41ddcb16b68a920abcd0d5ecc232ad96424398e415aba663a9aa1e92f0fbad81c7be938ea3faf15c1884bcba977b3c2ca430ccf58049ca76576677b2c53ca55074360c2ca55b6cbb7318adbe892c7dc7926bbe6d1368c41e75a7c8b4d3c2d267ff656f36739d0860cd59f1c94b8d4a78dda6aba37d44ea2bba2cf294f1c5640e924716a4ab69e4fb31b1d74ab0fac86050089f4f065330d64f73c68f34d75b1e930da3b214ec404fd887664447c8338d1e11f9a8dc58665e3057b84537ed7ec3b0aaa93ed0d076834197df4110ae10313681f7b0d84342cb08e8877b3a9095b5c62e72fd31a22d7da835f95b3d283b4af76c1a5a6f8c9968ae81fb53e1343101c720841c3c895055c2e2d920572fbad3071a3e38a682802dcc6a9c8a6fc01db1c2dbbe19488b1165bc833c6f7af75f04716fdbe400f82fac47ddeeb20e839ff96440861d49bd9935dde3c480453f11e266121fdbd546ecf1e4798b2d251a6d6f23aa0d3f52d05471bc07b0ad06b49ec82dc44c200007d4896a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T634 : Nat := 401956
private noncomputable def S634 : Nat := 634
private noncomputable def exps634 : List (Nat × Nat) := [(2, 2), (317, 2)]
private noncomputable def certs634 : List (Nat × Gap) := [(1,⟨rootShift (F634*1) 0x3c17f9f4e65d84d2e8c9d 2488 5, 361, 371, 325, 334⟩), (317,⟨rootShift (F634*317) 0x3600cd9ba9db316a2854c 2492 5, 17, 18, 596, 631⟩), (2,⟨rootShift (F634*2) 0x2a7e1d3104658156410b1 2488 5, 179, 338, 170, 321⟩), (634,⟨rootShift (F634*634) 0x262f9cafff900b7dab8e4 2492 5, 14, 145, 59, 611⟩)]
private theorem check634 : (certs634.all fun (r,w) => w.check (F634*r) S634) = true := by decide +kernel
private theorem sBound634 : T634 < (S634+1)^2 := by decide +kernel
private theorem matches634 : (certs634.map Prod.fst) = cores (exps634.map Prod.fst) := by decide +kernel
private theorem T_eq_634 : divProd 634 = T634 := by decide +kernel
private theorem fact_634_checked : F634*T634 = factorial 634 := by
  change F634*T634 = factFrom 1 0 (600+34)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_634 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 634) : factorial 634/Q+1 ≠ y^2 := by
  rw [T_eq_634] at hd
  exact exclude exps634 certs634 fact_634_checked (by decide +kernel) (by decide +kernel)
    sBound634 matches634 check634 hQ hd
private noncomputable def F635 : Nat := 0xb37e33f16dfdb3e76ae9a1363a335d12a4f631edda7587b0a9a90192123ad4717fdc6fbb929d521de0677119e97f0e9b6df5d54600b57785f31a2a9f05e400037b9f1b78c8709dcf3617e9193b99ae320f342d5e80d952fe001cc976b2684cacf31752811cfd040ae88ddfcc3fc210963c3c5b051886c297ff7e1d09eea34296d8f00d484c460c73391ee842439e57692bf1f1f17a3ceaff6e656342d7c93aaf7d32c04370085154725c5e33fe5d9744d1f93fce29d1bc8f9e778a9b7547d390f6358e12fb9a435b7c77452ef7d2ddb711568c46ee5f19541dd438051ac29377e7856c1d1198c28522a08acb3c83da28f5578ed1301deca6556460904ef44494f3b75cd40562f53046e969be51d36c454dbe8d24ddcc302f5a686f808f91295f16ba721554a560bbfb6f9941e73c7da2424d431f1d88bd49c79d74cf65b99464f809bb0422f35bf8e719ee7f4a45690cb8588515de3e7491322ee23e9e0a61cea22d8419a8f0bac8a78eca9e88c595a323e4cc551c6aa2a69eb914a3f4226ee55ff065dbb0a4546f1610db0fb65e9d6963d9eafbb321b73adaa0ea5a0084e093ffa345032b225d035c97c78a2523cfa75f88a3a8e4d982cd810a48e5e3ca7442af7244a81c8d1c791f502bcdaf12f520228c1964bf14a05c51ff6033a8b3219633eecdf5da3ebd46b295a18551f2710aefda2964254e2283de2f2297c27f508f41ee52a49e4ee4173aaffaee17aa10348cf761d9d16a617b78ce2f495fb6238030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T635 : Nat := 403225
private noncomputable def S635 : Nat := 635
private noncomputable def exps635 : List (Nat × Nat) := [(5, 2), (127, 2)]
private noncomputable def certs635 : List (Nat × Gap) := [(1,⟨rootShift (F635*1) 0x26375188f67aefe4f14ca 2492 5, 5, 13, 242, 629⟩), (127,⟨rootShift (F635*127) 0x364210effdd76880b015b 2496 5, 467, 508, 262, 285⟩), (5,⟨rootShift (F635*5) 0x222e7751183ed0b019ce9 2493 5, 526, 551, 505, 529⟩), (635,⟨rootShift (F635*635) 0x3087a721d64d236410c9c 2497 5, 422, 463, 175, 192⟩)]
private theorem check635 : (certs635.all fun (r,w) => w.check (F635*r) S635) = true := by decide +kernel
private theorem sBound635 : T635 < (S635+1)^2 := by decide +kernel
private theorem matches635 : (certs635.map Prod.fst) = cores (exps635.map Prod.fst) := by decide +kernel
private theorem T_eq_635 : divProd 635 = T635 := by decide +kernel
private theorem fact_635_checked : F635*T635 = factorial 635 := by
  change F635*T635 = factFrom 1 0 (600+35)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_635 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 635) : factorial 635/Q+1 ≠ y^2 := by
  rw [T_eq_635] at hd
  exact exclude exps635 certs635 fact_635_checked (by decide +kernel) (by decide +kernel)
    sBound635 matches635 check635 hQ hd
private noncomputable def F636 : Nat := 0xbab3bd4838183d9f97baacd3a8288d3b5cff967628bcbadc902745b54f8b6755f8a9a6fc864d403c0b14ca9e166163cfe0ee4d49eaf81bd43a31daa9e83c608de5758beb60e19c398e1696e583918e564982fe4d8d02c5bef8fda4082b263e1452a52acc3d6b1bc469956ad9b781cc2a3ff29ea0e390c1eff90e833005bade6ffd1ea2c26c41e6054be724f06ef0234a2881253912e9dce6974d2d20c32a735c68cf6809dccd0fef40f31eda7b7bd428595c0bbe227a60500d43966bc7bb28ab7324a5b04a86d8d647e7c5dbcac2351cafdb945a3d9920317ac11e34f3a84ccb046f90d818c5e3529e0602dfa6ea831b9d7ec0495a717ad4e36983b147b55fecc1ff1da12a7b1e3f3da6d7d2956a7e9d8741f3dfa4a68f1ec996cd4523050ad3f840cf30bcb8e16af95b73a922917c402ea98864d7dff68be4f5ff3f247f637824daa83688929defff51a8d048ca01a0fa5e13df300ecf680cd0fe94ba404fb7428fbddcef44352011aecb266b22c982ac798ca9788835f6052926cf54e37ea7f06eb3c493fae085a3b3c7701faef067bdf230af3a2bb0d6cd53444225bfd44b467cdbf75947f6b284143b8255b0e2aee878306b85af0e5ea33f1d41236578ab76857e5dcb632dadf252741dc86e0f1cf36d800612c706841a6cc9dcf9ecf1c7c8347f3e2703c14bba6f032b2056156558df35968506f925c4a80f5b9619a3342dfebe2520d7b4b5621f82db538de1d0522a1c87a09daef2cd74c979a51540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T636 : Nat := 66182427701415936
private noncomputable def S636 : Nat := 257259456
private noncomputable def exps636 : List (Nat × Nat) := [(2, 12), (3, 6), (53, 6)]
private noncomputable def certs636 : List (Nat × Gap) := [(1,⟨rootShift (F636*1) 0x257893d73c0ad9734b2d6 2478 5, 80761679, 142799550, 129245749, 228527131⟩), (53,⟨rootShift (F636*53) 0x292d228526d737c765e0b 2481 5, 15235080, 43312117, 86104813, 244789114⟩), (3,⟨rootShift (F636*3) 0x2b448deda00b3ec258f2a 2479 5, 41885707, 248454143, 7855905, 46599002⟩), (159,⟨rootShift (F636*159) 0x2f8bdaa4f8b43d55dedb5 2482 5, 96334451, 251699580, 93549102, 244422109⟩), (2,⟨rootShift (F636*2) 0x34fdf405197c65b867308 2479 5, 60532575, 218371627, 59558713, 214858414⟩), (106,⟨rootShift (F636*106) 0x3a3b6a75c4fb6c287cbb2 2482 5, 101209523, 110044633, 150735165, 163893628⟩), (6,⟨rootShift (F636*6) 0x3d309d0c2af51a949ac57 2480 5, 79946327, 253029959, 8830202, 27947571⟩), (318,⟨rootShift (F636*318) 0x219eccf1763acebc95246 2482 5, 125622823, 223529800, 37078977, 65977313⟩)]
private theorem check636 : (certs636.all fun (r,w) => w.check (F636*r) S636) = true := by decide +kernel
private theorem sBound636 : T636 < (S636+1)^2 := by decide +kernel
private theorem matches636 : (certs636.map Prod.fst) = cores (exps636.map Prod.fst) := by decide +kernel
private theorem T_eq_636 : divProd 636 = T636 := by decide +kernel
private theorem fact_636_checked : F636*T636 = factorial 636 := by
  change F636*T636 = factFrom 1 0 (600+36)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_636 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 636) : factorial 636/Q+1 ≠ y^2 := by
  rw [T_eq_636] at hd
  exact exclude exps636 certs636 fact_636_checked (by decide +kernel) (by decide +kernel)
    sBound636 matches636 check636 hQ hd
private noncomputable def F637 : Nat := 0x1bb21d0dd37c12950817ecaedb374afae8fe81951736176bb8568e53d98279d6b3daf58570b2911633279b02cef67efda8e58614f6e95568c8969a411d6af062265673e02c148e82b81deb0685905e84f74a96ac762ae911960d99ffe7a902b02b00abd854ec022b1f1d440dd43bc487713973943716848688e7643411b445d8cdcd64b1ec33e29cb315cb06828651f0108c10ab518a560afb1290a636e14fbe60c7cb55a34daf023b3e8403481988b655399a58aed60333ccc1d332b972a57020b69e9b3b61c9797a40b70d2a4d01760e4bb62d71b6a9bb77bf37fc8a1515547018478f5fd41580e1f741f940240dbe524b7d22090d5c6d0dc9b39883f1d3082290430bce1cc3e3b223fad46ab8a76ba7df3e66c600ee2aa010c06e41165002114938cf9f6d9ad2ba37e24e5eeb445aa1357310154ef1bfce80e902ecd3686b7938a80e883f7511f40ad252a21b7919e954c04ec3485d8db2e17fe3b7e91dc3aebf82d42e405f2503777029cc662a08a021236186b9789f2783f52e3eac927212261bd1e11a5a9407a443a3fa549618dc3fe3135e0dffb75de7bc370049dc46155a5061722a3cae6b36932f88d0590fb6edaf4ee2ce5060270e26b359ce6b5fc86493e613cb39897dc0faec4c7fda7e624d53d0ec63b63c3f1fd67ec90a9c11d6afc3dce48fa64de4191e467a0eac57f3c018c0128dd139592847b578def99c81ae72c15c1f67b7b803327541048da1847cec61fe4f098e3f9f495d9932d515acb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T637 : Nat := 258474853
private noncomputable def S637 : Nat := 16077
private noncomputable def exps637 : List (Nat × Nat) := [(7, 6), (13, 3)]
private noncomputable def certs637 : List (Nat × Gap) := [(1,⟨rootShift (F637*1) 0x30a4fb18122d9f107ed3f 2497 5, 1499, 9666, 1528, 9853⟩), (13,⟨rootShift (F637*13) 0x6beeaf03e84850619424b 2499 5, 455, 3317, 2113, 15404⟩), (7,⟨rootShift (F637*7) 0x24c59194e4a521659a97e 2498 5, 3737, 5614, 10112, 15191⟩), (91,⟨rootShift (F637*91) 0x5196d564f7300ea2a54ed 2500 5, 2986, 3187, 13489, 14397⟩)]
private theorem check637 : (certs637.all fun (r,w) => w.check (F637*r) S637) = true := by decide +kernel
private theorem sBound637 : T637 < (S637+1)^2 := by decide +kernel
private theorem matches637 : (certs637.map Prod.fst) = cores (exps637.map Prod.fst) := by decide +kernel
private theorem T_eq_637 : divProd 637 = T637 := by decide +kernel
private theorem fact_637_checked : F637*T637 = factorial 637 := by
  change F637*T637 = factFrom 1 0 (600+37)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_637 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 637) : factorial 637/Q+1 ≠ y^2 := by
  rw [T_eq_637] at hd
  exact exclude exps637 certs637 fact_637_checked (by decide +kernel) (by decide +kernel)
    sBound637 matches637 check637 hQ hd
private noncomputable def F638 : Nat := 0x1b90d39df375fdcce7c8f01c819779b92d02a1796d6da14ce4cce9c86a56ac67e59efe7535955c8bad3f93f686aac15009ad8848f9e24757b543714ba2cea9ebf37c331081fe82a8f6d4f0e3b3351a21486de595d5874364e084830be305cc9656780825882014d06bb1a48f03ea88e3b95395c971196d5ce06993786fa9fe7f5fd3cff0b9f103d1926afdb1b0bd82219a52cef036fcebe7d6ad09dda16855841761a206e390c0c3d20ebe60b5a3f423eff1e04d24f3d67c0af4a1de9adb395da181e5791423b859edd1c344e9d0702782bc12afd8492b85259e3135333e7cfcb88e634d90a35c59daa26b21f0fa7fe5576b7848bccec5a68185f05e6a0250f5bf2c611aaffafd5c985f4f9a761993497beb4c4ceaf35fca8585cba2b211e921ae5a9f8f5a1b698910ae9aa5bdd755709d4222e464cc19749b42ad646458b93f91bdd1490309c7ed100806065a91628acd5be59ac4e1374487e01b0991373017fa602433480dc51c030d8d265c7ea4106fd31d11093ef3fcd480d69e9fd507c83dfd2d9c24ecf9604f30076be477de4b4135ceb0bdfa9ddca69b91cf66cb40b34b687079e8178604afd0fe5253e782fd23d2c4cd8e1feb83408ab47af78412c1f6de19dfc235c34bbde77206f0b9ed4d4ec1347ab16284e4b6cca75da7ba09e7ef19da5103dfb298628c6d349914b4c1d5e47afc584292072a0f47ffb6dba53825b78666aa4c85bb4ebce0448a933db7760640a2b3c0b52ff1a2b68f1000ace75e3f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T638 : Nat := 165684817936
private noncomputable def S638 : Nat := 407044
private noncomputable def exps638 : List (Nat × Nat) := [(2, 4), (11, 4), (29, 4)]
private noncomputable def certs638 : List (Nat × Gap) := [(1,⟨rootShift (F638*1) 0x30c25104561c0aef3c260 2497 5, 48307, 180114, 70324, 262205⟩), (29,⟨rootShift (F638*29) 0x486f438a45e400012b12f 2499 5, 29150, 92571, 109331, 347200⟩), (11,⟨rootShift (F638*11) 0x759c7aed5c91d37980dc2 2499 5, 204282, 227101, 167515, 186227⟩), (319,⟨rootShift (F638*319) 0x575c048402af55d9aabbb 2501 5, 135545, 192169, 202664, 287327⟩), (2,⟨rootShift (F638*2) 0x227a54a3ae27ca39ada1f 2497 5, 295919, 325187, 343975, 377996⟩), (58,⟨rootShift (F638*58) 0x6670229c471a4c2649b92 2500 5, 101431, 285195, 52585, 147854⟩), (22,⟨rootShift (F638*22) 0x5329e91727cfb865797c6 2499 5, 107336, 276951, 105111, 271210⟩), (638,⟨rootShift (F638*638) 0x7b8b7f3ef9b1378d42bf6 2502 5, 228791, 406994, 1099, 1955⟩)]
private theorem check638 : (certs638.all fun (r,w) => w.check (F638*r) S638) = true := by decide +kernel
private theorem sBound638 : T638 < (S638+1)^2 := by decide +kernel
private theorem matches638 : (certs638.map Prod.fst) = cores (exps638.map Prod.fst) := by decide +kernel
private theorem T_eq_638 : divProd 638 = T638 := by decide +kernel
private theorem fact_638_checked : F638*T638 = factorial 638 := by
  change F638*T638 = factFrom 1 0 (600+38)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_638 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 638) : factorial 638/Q+1 ≠ y^2 := by
  rw [T_eq_638] at hd
  exact exclude exps638 certs638 fact_638_checked (by decide +kernel) (by decide +kernel)
    sBound638 matches638 check638 hQ hd
theorem band_629_639 {n Q y : Nat} (lo : 629 ≤ n) (hi : n < 639) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn629 : n=629
  · subst n; exact exclude_629 hQ hd
  by_cases hn630 : n=630
  · subst n; exact exclude_630 hQ hd
  by_cases hn631 : n=631
  · subst n; exact exclude_631 hQ hd
  by_cases hn632 : n=632
  · subst n; exact exclude_632 hQ hd
  by_cases hn633 : n=633
  · subst n; exact exclude_633 hQ hd
  by_cases hn634 : n=634
  · subst n; exact exclude_634 hQ hd
  by_cases hn635 : n=635
  · subst n; exact exclude_635 hQ hd
  by_cases hn636 : n=636
  · subst n; exact exclude_636 hQ hd
  by_cases hn637 : n=637
  · subst n; exact exclude_637 hQ hd
  by_cases hn638 : n=638
  · subst n; exact exclude_638 hQ hd
  omega

private noncomputable def F639 : Nat := 0xaaacdd41dffbffb1b1e463903a0800623e144789c1f42ff18ee7454003d448f9bf23fae8408ad25375f1d22b65b547d53779e282dd1a9bff6ac9a6e5c57af01ea1a82d304c835c7849a99ba196a5bf6bb39f902d3ddcb38dbdcca57a2fff09ca21bcaa53be48467e7c71595b7c18c7e5762af96cef44254f8f7f51a170f633e4bca33b2a16e6e5723b69fed2d74893653a7bc312ace8ac3786496923c815c9f04a571621264902fc657effbec44a96cde57fe7b8da1bb26a67373ce6bef2d45249b96e589a8aed33387768fbec3523b34dbfeaa2fda6d49082689ccf6a2ef2336fd7e18b3619d7f9f344b26fe8ad0db4f05a63e97dd30f19cde7485035d851bc59a2665a5dbc7653ad31c3677f90c3ea934ec2a24cc611dc562086b4c0f6e8b6e1f689a7c28527b0b36abdfa2c921943d1b5f2faaa7e2ed5820fabefaebb4f1fc413533bf14446cacb7568b8357b007aced6c697ab58a1174e0764002771113850f0822cb108038ab559c8018bf9fd7dbc003b62b4240b52e807a7586cd138d80681e72db2ae286d817129ee57f288a8c18c2ee71a1de45cdd7ebd3707020eb7704a8a8c94f2f556c0c2324939a22f4e2fbc20ba4ae96c545501626af5824120bc35e77072457b40320ddfa6cb0be8dcb719a759c9dcc056a6dd6f95b64865292830af72a11e52d0c75ae681e462368866f9c1c40440e958b675361aeef3dfb4a79815ae20eaefbe420184353da6294b0970ce187e08c2888eaaeb028a63720c705ce3f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T639 : Nat := 260917119
private noncomputable def S639 : Nat := 16152
private noncomputable def exps639 : List (Nat × Nat) := [(3, 6), (71, 3)]
private noncomputable def certs639 : List (Nat × Gap) := [(1,⟨rootShift (F639*1) 0x4e61b71ff2ffb57b9de29 2506 5, 13346, 15063, 2635, 2974⟩), (71,⟨rootShift (F639*71) 0x4a6ae5f904358b82ded09 2509 5, 1994, 3753, 7119, 13399⟩), (3,⟨rootShift (F639*3) 0x5a81e46d822a5e4889677 2507 5, 5442, 8083, 8197, 12175⟩), (213,⟨rootShift (F639*213) 0x55ee15229bf2bdd3500d1 2510 5, 2300, 3107, 11443, 15458⟩)]
private theorem check639 : (certs639.all fun (r,w) => w.check (F639*r) S639) = true := by decide +kernel
private theorem sBound639 : T639 < (S639+1)^2 := by decide +kernel
private theorem matches639 : (certs639.map Prod.fst) = cores (exps639.map Prod.fst) := by decide +kernel
private theorem T_eq_639 : divProd 639 = T639 := by decide +kernel
private theorem fact_639_checked : F639*T639 = factorial 639 := by
  change F639*T639 = factFrom 1 0 (600+39)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_639 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 639) : factorial 639/Q+1 ≠ y^2 := by
  rw [T_eq_639] at hd
  exact exclude exps639 certs639 fact_639_checked (by decide +kernel) (by decide +kernel)
    sBound639 matches639 check639 hQ hd
private noncomputable def F640 : Nat := 0x4594d68218a3abf339f334316bb85f0017247d286c49879a99528e7780b85712e6197f8855bc6c5d27ace3f1b3ff105e62d224950ce4f1c98e81f4b3e1c64f482811a67c652a54e95b8481f3ad16de1496cd2641318e9b9774d35647d2580c001b257a3a8f2b9768c75726b3c6bf7461b0641c262b25f70291b89dc1929fedde2051d1c665e80434e064ce70c13157d446ada01c6a0bb27b59583481cd056cd4209ed5d779962d8199db89761e72cca0c7113c09034937b3080060aafc3e8cf509f97d21612635d8cbb62404854a9952e37ecd2cfa7e775345a4389db3af4879d3d04484837fe6f4790150735d884a2cf62196be3b687d824968e19f658e7d40b1767dff62125500b151e3535fe124de996313067a0bf223bd69171e61ce0624ae35ac8b09112d102467e231181ec96632676a7fe9770bdcb93113446a4fe63bb15ff8ca6c47aaebd246e62b0c28b299f97cb7aed1c080ad9123ed51773ba2c2c86ca5246498aed3bd62c7a538a153ae0e608148e62ab1f99abfec17a3cc0bc862569b8b20d96f918bbde691d7a9ff13cb9f14e3e0db75c544888c49207e0b89ce10b6a8f91d889cdb97dfb75c18318cf9e6a8aa2b0f3c95c1c63dd8d97bd015e88cd781662aeb2dbef378de4a2257587bff13306eada275138fb45b3cd592727203eaab49dbbde10a0022cde7fdfbb8e4c77b72d18ab4ca30e04ca29ee92202635a9a978bf289b07a306b2acb6463d51ec6736d28f1569ff6a4092e9af802ab06d413c4a940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T640 : Nat := 28147497671065600000000
private noncomputable def S640 : Nat := 167772160000
private noncomputable def exps640 : List (Nat × Nat) := [(2, 56), (5, 8)]
private noncomputable def certs640 : List (Nat × Gap) := [(1,⟨rootShift (F640*1) 0x3d6127464a4a816479454 2488 5, 81189997408, 131207420835, 28681813515, 46351359728⟩), (5,⟨rootShift (F640*5) 0x36e6458c49e97ca1feea6 2489 5, 130472848090, 151782108107, 30879368323, 35922689584⟩), (2,⟨rootShift (F640*2) 0x2b66e098fe2b33b8b1158 2488 5, 119924623089, 166936081666, 3071923162, 4276142819⟩), (10,⟨rootShift (F640*10) 0x26d1deecffececc3ef392 2489 5, 94869965656, 103749482327, 126753586719, 138617305427⟩)]
private theorem check640 : (certs640.all fun (r,w) => w.check (F640*r) S640) = true := by decide +kernel
private theorem sBound640 : T640 < (S640+1)^2 := by decide +kernel
private theorem matches640 : (certs640.map Prod.fst) = cores (exps640.map Prod.fst) := by decide +kernel
private theorem T_eq_640 : divProd 640 = T640 := by decide +kernel
private theorem fact_640_checked : F640*T640 = factorial 640 := by
  change F640*T640 = factFrom 1 0 (600+40)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_640 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 640) : factorial 640/Q+1 ≠ y^2 := by
  rw [T_eq_640] at hd
  exact exclude exps640 certs640 fact_640_checked (by decide +kernel) (by decide +kernel)
    sBound640 matches640 check640 hQ hd
private noncomputable def F641 : Nat := 0x19ebcc9a5851ea72a08fbb4ab4620faf708f0b4a3cd99316c22398c3d18d240b81c5221203d8ecc222b38c8d32cad9fafa5a2ae9e0cd0298e301266eba20bc594851c5c4659fa1606bf45c996cd445a09d66c9f30fb831333fb0c9eb8ad265edf2dce1d0f445682433e915d25f2f42e8f39a063ac1c9514d06752d704c594928c46c1ce8c3c6eb1faaf31ba5f1ff4bc91ba9a6962fcb0e280a9a3f74f606683104cc2db7689ad7a13087103d074329fdf9b28a0c7747f0c277304482f86e850a997c8faaed20f0159c90f0fa495fe89eb870c4eaf44bb85f9ee0b7a9931fe17cc6ddad2359bd07e3851b32e66f19216a707ba6a80b517aa7f6ed04d38d512125e7702d5b710ac6679d5e8a828766f75836f6000694dba6deeb8bc80154e5440abe802da04e3364989c40ed5bc41d598cccd145a50942e5b4b48301be87c6f66baf2179a6780f0182c04e4296ebb441fb4348838d1d82618bb0a279549dfe00bfc61215b3ef03df3a4ff46e31cb28fcd46679f84f8e42ea1ba533a4c17538578870cec5ab27ff724b9145e106a6fe638ea1c609e42d6c3f572a3a2a7b2ead469840ca7accd1e7fe1c379fcb82ae7c410705992ae77f0119c4c5af13da92325b4646590638f3e5876b035b533016afdba80df6b787f60e19f5f366d3eb10594b91977c78a5f9f85ec3f735c99732df4e2bea85965b67a2971e15add1da81790727f1df40d8aa3ddce634bfdd2f41e39c9f04ea43a04b7d6a5240ad6f0deb31d9bdf27fe5a27e413014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T641 : Nat := 641
private noncomputable def S641 : Nat := 25
private noncomputable def exps641 : List (Nat × Nat) := [(641, 1)]
private noncomputable def certs641 : List (Nat × Gap) := [(1,⟨rootShift (F641*1) 0x64906e390011364cf6341 2525 5, 1, 3, 8, 23⟩), (641,⟨rootShift (F641*641) 0x7f1b00fdfd545b5565169 2530 5, 20, 23, 7, 8⟩)]
private theorem check641 : (certs641.all fun (r,w) => w.check (F641*r) S641) = true := by decide +kernel
private theorem sBound641 : T641 < (S641+1)^2 := by decide +kernel
private theorem matches641 : (certs641.map Prod.fst) = cores (exps641.map Prod.fst) := by decide +kernel
private theorem T_eq_641 : divProd 641 = T641 := by decide +kernel
private theorem fact_641_checked : F641*T641 = factorial 641 := by
  change F641*T641 = factFrom 1 0 (600+41)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_641 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 641) : factorial 641/Q+1 ≠ y^2 := by
  rw [T_eq_641] at hd
  exact exclude exps641 certs641 fact_641_checked (by decide +kernel) (by decide +kernel)
    sBound641 matches641 check641 hQ hd
private noncomputable def F642 : Nat := 0x41d7ac470c0dd479ec81c60888aa330d7d559a82a38062d2d57af15366acc4b8cc5cf2918a7a4b8bc5207a2ccaa1b8c46fc7c409ecb62cc89edc28014bb24cf0b4bfd2478de42f8d806b4ca2f80268a540e98930df0b7a843a7a48eeea3cd0ed8b7b2f853c13df274127aae194e146415473d20dbdb3e3ba5993a5799398844b01c25a2f44c2c240fb058d5f7c34a49b9832368b3b5c2265976e351bae8dcc34362128199ed457ad9ebd32f90fa3e17a3c6f135979ffbf6e50f95c49526a711c5089b6123410ab5f683353f9626b68f28818bf188cc6bb0840f11f9683eb24bce625fb6a768e761a1b100d58256ac8df05096dd0127d94910e49724ec9dd5354ab29453405dd46d28f78118811a1624bde02483534baeac5b90d7b402a56edbbf4ff6ed224a335dab03dfd2c158b030d4a34dee903c1e28033152ce9073014d20246f7cda668820cb9f2f1fc26eadce1e9e1ab0182f1e462c94b629b693d142ac70097fea742c520ef9ed2dc0766b4b032abf458d7ea3b55031c9fd9a02bb9ea50b89349a3f252f6363f2ea2938634111ce871e26fe39fd6ed0b6e3d8c7f08041ab0e0152a611c48cbd9ce4e351d881a47234af1eb5b34bdd89d09cf65713693828a53d271cd502621e40257825dbb8478da7b89073d143cafdb8b41274769163cdefc20e6f79d1b579411414299a7053b5c34b0f4963ea358f3dda0b855dad5fdc94260f3a8cdf72316551f230e25978fe5b9ac8ce7d86e1cd0f1f0423e92a65a2aadca2e2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T642 : Nat := 169879162896
private noncomputable def S642 : Nat := 412164
private noncomputable def exps642 : List (Nat × Nat) := [(2, 4), (3, 4), (107, 4)]
private noncomputable def certs642 : List (Nat × Gap) := [(1,⟨rootShift (F642*1) 0x7e3245d85906f7b5698f2 2516 5, 26587, 406774, 25089, 383855⟩), (107,⟨rootShift (F642*107) 0x6199527cdcf106bde3437 2519 5, 53183, 205181, 73249, 282596⟩), (3,⟨rootShift (F642*3) 0x48dc090a7db802d410f4e 2516 5, 120589, 133811, 293173, 325318⟩), (321,⟨rootShift (F642*321) 0x70b290a4ea9caea2a2e63 2520 5, 4685, 32217, 57833, 397696⟩), (2,⟨rootShift (F642*2) 0x593bfc0e65d01eef5d834 2516 5, 350990, 408427, 50543, 58814⟩), (214,⟨rootShift (F642*214) 0x45034a6fec44bca47ea45 2519 5, 163135, 400287, 11073, 27170⟩), (6,⟨rootShift (F642*6) 0x6709f6186d2a4706b6f69 2517 5, 15601, 350427, 4231, 95036⟩), (642,⟨rootShift (F642*642) 0x4fb06e1f3d53634309e0a 2520 5, 131547, 249217, 103573, 196220⟩)]
private theorem check642 : (certs642.all fun (r,w) => w.check (F642*r) S642) = true := by decide +kernel
private theorem sBound642 : T642 < (S642+1)^2 := by decide +kernel
private theorem matches642 : (certs642.map Prod.fst) = cores (exps642.map Prod.fst) := by decide +kernel
private theorem T_eq_642 : divProd 642 = T642 := by decide +kernel
private theorem fact_642_checked : F642*T642 = factorial 642 := by
  change F642*T642 = factFrom 1 0 (600+42)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_642 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 642) : factorial 642/Q+1 ≠ y^2 := by
  rw [T_eq_642] at hd
  exact exclude exps642 certs642 fact_642_checked (by decide +kernel) (by decide +kernel)
    sBound642 matches642 check642 hQ hd
private noncomputable def F643 : Nat := 0xa2c45b1ac6cb104e9c1bc9af0e432a4242a91882bfacb0d08e3c0a08cbdd66f089745efa634caa5ee26ab677b98b29592aff252beceb13690a9f7ed6969e02f41a5009fa47a8a91438a1c35e2011c4de97a02be7551b3861b0d51b4c1e0b3cb0725de1b1597bbbfa243e8458a85603044b779152004d2595cca6d7bd024b3f960fb6685fd32918f73030e202bc5e785fe8c600df5e47eafa8ae3a6ab6dc7274c9e0222a988c71e36577a7b8557944cb49d688d3e5b192adcfcf08494efffed4518dedb1aeb562dd194cb5a4d81b24ff078658d62e2d760d3dee34f06bea9d6a6c5b6866ad4452e833a1754545c6b2b86202551f380623854a8553da86f860a47c510b3b00b0a0aed2d7a617bb6401cf45bce231553c66c0c15ce117bec984a8bff4b5b80764c5293125aeaf394add40a5335ae745af1a3e9fee60a79e912e7e71b0a11a3c22f2a1a8990ebbf323c3bb9c4f45c9da1e66e896abb9a23c8bdb1b035be1b6b86c0ae3e6783f9da879775e9b323afab7e6c498e6c11137411123415ef6b43d5c8fed630674d6d0d07a7b022e7f04ea85f01929454569234d48f6a239807efae15a9e3f22b8055a6adaa974c19b5541af7ce67514ada688920b858887d488f44abf1af9f8669fb931cd571297afed15fac9d782019d0168030fed6b74ddd468f286f0b0044562dc47f1f991b5f79aaae21f8432e975d229733b47b616199436f02b0c91342072ee1f89b41bfc09b0d7991469c1a51c58c32c4775d27efb5ff71a30f51e7f628000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T643 : Nat := 643
private noncomputable def S643 : Nat := 25
private noncomputable def exps643 : List (Nat × Nat) := [(643, 1)]
private noncomputable def certs643 : List (Nat × Gap) := [(1,⟨rootShift (F643*1) 0xa086c916858b3c0619804 2534 5, 7, 24, 5, 17⟩), (643,⟨rootShift (F643*643) 0xca93d82dc40b4047f6109 2539 5, 1, 5, 5, 24⟩)]
private theorem check643 : (certs643.all fun (r,w) => w.check (F643*r) S643) = true := by decide +kernel
private theorem sBound643 : T643 < (S643+1)^2 := by decide +kernel
private theorem matches643 : (certs643.map Prod.fst) = cores (exps643.map Prod.fst) := by decide +kernel
private theorem T_eq_643 : divProd 643 = T643 := by decide +kernel
private theorem fact_643_checked : F643*T643 = factorial 643 := by
  change F643*T643 = factFrom 1 0 (600+43)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_643 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 643) : factorial 643/Q+1 ≠ y^2 := by
  rw [T_eq_643] at hd
  exact exclude exps643 certs643 fact_643_checked (by decide +kernel) (by decide +kernel)
    sBound643 matches643 check643 hQ hd
private noncomputable def F644 : Nat := 0x40ed68c97ff29b67be01a5469c398a43c7284759b6fd831be6a69ed48ffd66c02e413e950f27c71a2ee3a12866f5ee8b62576007107f5b260faa384b9667b516aecfd6cfb45041333c9de525255e28d98409bc78bfec8f037f8cb77ddc7f38a6e68a643d7b0f6de8739a44cb2b779f18d09e212a8b483bf55a22703f0228442cff7827b8b0088425514045d9d259594bed053a262197b3006b1a13d2459fb4e4ab0e070758672b6b5111358cb4261e4bbb69f646c7b4e18830e7f9212bcef76afaec7eb6e59396e47bbfc1b6986dc2f438026cf30a63b2e928e38ae810ff4d0ecf9c9f6e936a583462c9d974305279d13ca5a7351247e4bb447b3cff1c3e436ac30e9a7a41b3c723da92fc363af82027fcfdd5d1c6f112987333c592e5c6190892b73dd5c1e029280a16d190ff10669acaff1c3278d81a48c78b2fc6410ba2657971a6349337ba9b48bc3f006ad3b83d98afc8c217d39961336a79e14257bcd1405f0871c6cf299162de06dc2c1b83fac1c7f86693a0ed7f8e3549a54900e782dfdbeac9932a804f6b85b3f88e3df6bb0ca6623e9ef34076d9f3a15fea435f27f98f2312173c50a8eab66da8d63db2771ccd11cc135d3ed71f13bbb27c04cf1de9b9d4bf02bd8058d57095b2f29bbda4cd6309d86c31ece0cddc9fe9d1e6018564306548903316621504f4c419c289cd982c174d9298abd6a4ab706e90a36c063c0fb13352a29a468a376bd53c72fe095b9a70542c700aeaa805ed7a25fc15cfec21a27d98bde0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T644 : Nat := 71337059553120256
private noncomputable def S644 : Nat := 267089984
private noncomputable def exps644 : List (Nat × Nat) := [(2, 12), (7, 6), (23, 6)]
private noncomputable def certs644 : List (Nat × Gap) := [(1,⟨rootShift (F644*1) 0x7f1523d7d103a685ce20b 2516 5, 109116434, 235977753, 46123751, 99748303⟩), (23,⟨rootShift (F644*23) 0x69fe83b6cc55c9af007cc 2518 5, 54317669, 55325821, 217776002, 221817989⟩), (7,⟨rootShift (F644*7) 0x6010be036de69e667ec27 2517 5, 70487716, 88012837, 207531489, 259129337⟩), (161,⟨rootShift (F644*161) 0x501fc3d3f1f73737b65a0 2519 5, 51677477, 117790749, 81326730, 185371597⟩), (2,⟨rootShift (F644*2) 0x59dc6767046cce484466c 2516 5, 60256045, 158626506, 94689501, 249273989⟩), (46,⟨rootShift (F644*46) 0x4af2ffcc69833cc1429de 2518 5, 83073398, 86264935, 250202643, 259814998⟩), (14,⟨rootShift (F644*14) 0x43edb1deca389ea80fd52 2517 5, 20313919, 82341787, 47266257, 191592182⟩), (322,⟨rootShift (F644*322) 0x71500424a99c8891d6fb8 2520 5, 20466877, 199406792, 9350862, 91104539⟩)]
private theorem check644 : (certs644.all fun (r,w) => w.check (F644*r) S644) = true := by decide +kernel
private theorem sBound644 : T644 < (S644+1)^2 := by decide +kernel
private theorem matches644 : (certs644.map Prod.fst) = cores (exps644.map Prod.fst) := by decide +kernel
private theorem T_eq_644 : divProd 644 = T644 := by decide +kernel
private theorem fact_644_checked : F644*T644 = factorial 644 := by
  change F644*T644 = factFrom 1 0 (600+44)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_644 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 644) : factorial 644/Q+1 ≠ y^2 := by
  rw [T_eq_644] at hd
  exact exclude exps644 certs644 fact_644_checked (by decide +kernel) (by decide +kernel)
    sBound644 matches644 check644 hQ hd
private noncomputable def F645 : Nat := 0x404d4bcbdbd29e7d92135c22ae3767eabc94819956e1f15bc7965976d67aa6ab1ab0bacbaad04d4c4188314154408ee1c2530486c9cd5d5c801d5815ca3c533de567b5dab2a17d10ea2dedbd73cf684ef2b5668afbdecd8a70599ad1669955d15902de64cbc93895eeaa22fcd6561290eece9262cb632df4b900806dc7ebed8b56a47b4551bafc0862c3ce83c2c6e7abf170eeac96d0c6cbec7b2b2b2d519294e8e5aa0ec3d0776fa3adedfb8862044c2727fb6629a4d19cbea8b56e837024b2922f4e73e50c68d07dcaeeda45637f20e78579299205344fc8f412bc013290e5bfdf3866b628a5a5ddb0611572f88f9988cc7718ac5e1241e4fa44a119382c0ab5bbdd4f9da43543bbd3f591f66ecd7c60a6e326720c06e8c092f221a0500b058b0a2662fc1f20f727358a2600d8b01d2a37fe8a4cba9f23e094039f0fcfab510aa0370e054ff51fc1970647de2dd834747ac5a134a79bbdc70c63f50f71f3efb3cfb8517f7a2e7a455d5c9aa68700b2e44767503b723299bda162b093b153b70feb2bbc07dfab55c2bf5b775cf75ac3d44f9cc670fc67596aa90a54b4b02f4fea46e4872db98d4789a49db4c99f432b1171057e8fce0af7102d7e7df92135c476b610df4d042f6b996e3bde0d4d3b7b6f359cb66f6f8122e7c042407ae1574922deff51468dc63ead41b09cea150ba017eced8ff10bdb9ea078c21538ab7698f54f2098e65d30eb1d682ce4b3a078c86158e98ce4160cab712e30eeb0b0ffd05fdc464fe9f0a71360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T645 : Nat := 173076800625
private noncomputable def S645 : Nat := 416025
private noncomputable def exps645 : List (Nat × Nat) := [(3, 4), (5, 4), (43, 4)]
private noncomputable def certs645 : List (Nat × Gap) := [(1,⟨rootShift (F645*1) 0x7fb2f9f203ba8386a78db 2530 5, 268281, 314615, 324266, 380269⟩), (43,⟨rootShift (F645*43) 0x9bca9e03f8fbd3d1c8542 2532 5, 73027, 184758, 103648, 262229⟩), (5,⟨rootShift (F645*5) 0xe46f657385036878cb6f0 2531 5, 353897, 372302, 147808, 155495⟩), (215,⟨rootShift (F645*215) 0x8b5818e9a2123237fc0bd 2533 5, 58501, 157451, 123357, 332006⟩), (3,⟨rootShift (F645*3) 0x49ba24dcdefa537a4dc34 2530 5, 238777, 290865, 224470, 273437⟩), (129,⟨rootShift (F645*129) 0xb3e47ac79d4a5e311ca36 2533 5, 6743, 107983, 23636, 378509⟩), (15,⟨rootShift (F645*15) 0x83e3185e86a8a3012ecf3 2531 5, 85300, 240189, 121709, 342710⟩), (645,⟨rootShift (F645*645) 0xa0e6970894f61cc3a0c0e 2534 5, 38281, 101636, 121785, 323339⟩)]
private theorem check645 : (certs645.all fun (r,w) => w.check (F645*r) S645) = true := by decide +kernel
private theorem sBound645 : T645 < (S645+1)^2 := by decide +kernel
private theorem matches645 : (certs645.map Prod.fst) = cores (exps645.map Prod.fst) := by decide +kernel
private theorem T_eq_645 : divProd 645 = T645 := by decide +kernel
private theorem fact_645_checked : F645*T645 = factorial 645 := by
  change F645*T645 = factFrom 1 0 (600+45)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_645 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 645) : factorial 645/Q+1 ≠ y^2 := by
  rw [T_eq_645] at hd
  exact exclude exps645 certs645 fact_645_checked (by decide +kernel) (by decide +kernel)
    sBound645 matches645 check645 hQ hd
private noncomputable def F646 : Nat := 0xa14270d108bcf1d225fb5549dd68227fae3ea3ebf308015a0ed2ba9d4ef8bda4a7f07cd99eb3d086c32ebbc7bae8e3a0a09b69729562e5b3dc02bdcf18f0f13219993b333c2038fb68668d4063679483eb4c579b6b46fb7d515c1cd1ef668c40f075e400b269432193e36f0908efcabf06ff7e4436008d5809ef3a8b13482d1f0021d772458e79b746d588f0e9cfa1f6ca7851a5498092470ff0177e626b9cf0bf7604d6f835af188fe9583b42cfbb9091269c66ac2f9bda89ee0bce7e4da745260b2560fb8410202d37af2f90a711952a8ad73365510bb1a4e81fa82d4173a493467087523faabd6ec54e591ad49ef87860272a83bb396083ede8d4de92e7d20140f6e20de845077fd727d3600f50c21670209cacd2467f67beb522844d2abb71ee6d6cbeca846121e35c524f2b990bc75103c3dd76875ced74249e17c4e57b6fbd2a936259be6f48e92627e17dd142feb3d6ea47626f482914ce2d1e9eafa08734a25c425b1ef0a75882c8521c9ee05f815aad164c8f06bd5526f41506ac01733c0d736023b4b9ad1ce9d7cac6c9148a70c3ae04f0f87673ee2724b41b223df689ac6a990a68826623c7eafe2963bd0fd09defd53368d8ddf0a74ece0b78657470fccff80759ff6fb6ff7f8f21f7ff4932f791dbfc3e6367c1b6b1911bde2a58d0f960e725ab640548a12a6898279ab4781cfc800a37d66d3ba70fcfc0539e5de0e2228f598332a9b6da1f15e47660f81aac23cc4499239f5c0b1c192df609c0994addbad8ab94c2c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T646 : Nat := 174152643856
private noncomputable def S646 : Nat := 417316
private noncomputable def exps646 : List (Nat × Nat) := [(2, 4), (17, 4), (19, 4)]
private noncomputable def certs646 : List (Nat × Gap) := [(1,⟨rootShift (F646*1) 0xa1466b4e4d0e863df9f6b 2534 5, 9007, 399464, 9261, 410729⟩), (19,⟨rootShift (F646*19) 0x93ff04403c41970b5469a 2536 5, 153472, 259671, 213607, 361418⟩), (17,⟨rootShift (F646*17) 0x9c75b5bc9e9120deae1b3 2536 5, 25105, 407991, 12101, 196658⟩), (323,⟨rootShift (F646*323) 0x8f93ce154a71fdfc426d0 2538 5, 16859, 40610, 161342, 388641⟩), (2,⟨rootShift (F646*2) 0xe413d05d40018b4a4ef2a 2535 5, 311135, 400608, 14167, 18241⟩), (38,⟨rootShift (F646*38) 0xd14c552d31cb7e67db00d 2537 5, 156262, 288933, 220281, 407306⟩), (34,⟨rootShift (F646*34) 0xdd447ff165757dc077bd2 2537 5, 42660, 406001, 8141, 77479⟩), (646,⟨rootShift (F646*646) 0xcb0c8ed5725708857cf5e 2539 5, 285145, 369042, 79993, 103529⟩)]
private theorem check646 : (certs646.all fun (r,w) => w.check (F646*r) S646) = true := by decide +kernel
private theorem sBound646 : T646 < (S646+1)^2 := by decide +kernel
private theorem matches646 : (certs646.map Prod.fst) = cores (exps646.map Prod.fst) := by decide +kernel
private theorem T_eq_646 : divProd 646 = T646 := by decide +kernel
private theorem fact_646_checked : F646*T646 = factorial 646 := by
  change F646*T646 = factFrom 1 0 (600+46)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_646 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 646) : factorial 646/Q+1 ≠ y^2 := by
  rw [T_eq_646] at hd
  exact exclude exps646 certs646 fact_646_checked (by decide +kernel) (by decide +kernel)
    sBound646 matches646 check646 hQ hd
private noncomputable def F647 : Nat := 0x198ac362577fb45cb570668141378be359fe41783678e1b811d397293e76714826afce4c9941488903d4a4fdc43433e57269a50a5d32f7734a42b5bfc9fd4e907c907fd1e61528f5f1a5c66cfb2d2164d8b626b43d0bec4e7c0471a8a52dd6afa0a637ceaca2ccfb9d2ee7541e5b119b6f7c998fb16b13e82a644512addce79e03e9f032fc7ab2d18ad87a206c06a4c25074b82918657b353246c5727960e3971cb9f378beb936e4d3510669ea5ef5ddb2012a92b66cc78cff126aabf2ac6532921bea95b332830918a6db50e1443fdfe8f9e2c9c99ec2f55cd9fd0dc915317e17fda26bbd89fd6f6b2a232459e42ee95ffa80dfe73c285e5dada761681bd03760b9f3f3d3c9aaca2d21e194420ffa5b4541cb00dd45044f4e44b6d6ef61a148cade068a43b6071b453acfc12e8a97442616eb922d5918331e2d9784723fed51855b75e7bb60fed2096fda7169c822d1caca4e3b86de4379643cb70b6d5ad10f4add42b111cc213260f981bf5023b738b63f347bb7db6bc89b3b0d5c566308eb3091df776fdd35a0dffb974021fa6226e7a7e9611dbfdadef1095158173ab149487f8fce711234254e6f980dc7dfaa8d8b0e053973ecebf0510b2f0a1f1ffd56487afca9bc6ec280b96e1b676f96a83440143e081e707ddb299d936d4f766abd0588678c6e26daae886865ef8f2a17b8a4f235620d194e8974048c7f5519903602a2f78663d8510e9d116024960e41f272a5c6cb4fa3accccf28a97a91b657c957f8920bed5c643f58c46c3e07c040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T647 : Nat := 647
private noncomputable def S647 : Nat := 25
private noncomputable def exps647 : List (Nat × Nat) := [(647, 1)]
private noncomputable def certs647 : List (Nat × Gap) := [(1,⟨rootShift (F647*1) 0xca9d81256afc18e417d09 2553 5, 12, 23, 11, 21⟩), (647,⟨rootShift (F647*647) 0xfee66ba474852aad4c4d6 2558 5, 3, 13, 4, 17⟩)]
private theorem check647 : (certs647.all fun (r,w) => w.check (F647*r) S647) = true := by decide +kernel
private theorem sBound647 : T647 < (S647+1)^2 := by decide +kernel
private theorem matches647 : (certs647.map Prod.fst) = cores (exps647.map Prod.fst) := by decide +kernel
private theorem T_eq_647 : divProd 647 = T647 := by decide +kernel
private theorem fact_647_checked : F647*T647 = factorial 647 := by
  change F647*T647 = factFrom 1 0 (600+47)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_647 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 647) : factorial 647/Q+1 ≠ y^2 := by
  rw [T_eq_647] at hd
  exact exclude exps647 certs647 fact_647_checked (by decide +kernel) (by decide +kernel)
    sBound647 matches647 check647 hQ hd
private noncomputable def F648 : Nat := 0x3dfb5a9bea5f4ba8494d36cec76dad71866122a593371052e512dec78a59dfc199bf3c915cf723669bab9e09f3c186829effbf2b22dfdf34187b5c1ce8ad482b9d7d9116178128171f2d98498145439ec976e80b9af45c91281f3ffc4eab4fbbc7b4be220b6eafe03c0766322788d1826f4ef7dcc44c9576e9c76029e19b5dbcd6648c55447a13b130f5acc84b6c92a09ba303db5998e7e5905ad2edcdb7683e51598cc186556694da87e88389bea10b3b841da3fb8506c2bc8e0c37a23a1ce4f7b58f1d7dcfd6a274249aff48f5fd06608bf69bd14d64ebb1d326a6cdc126079e84a8cf7710f57a07b91aee0803fca2ef93c74a7a089c48cab5f58ac6d5ae3385b384f58a0d2e74110e27571526aa7416872f4b3286c735b1fce8d8f5aa42de8ba60c57d7f5967636fbb82e475e9bb041f445bf96f8eb14e7b30f4ed3a74b6f2ae9c8739807096b5eaf53de436b7c215ea9dcd986cb886d83cf67a0bdc84d7c7dca60b58d9fd88300e53d80a071a631c786e23a08a43ce7d5d367f0b41deeadb9d031c33273c8730e9f6ab51b01f498b6c4f37e95cab8f3c38d08cf6175679c86cf70450a50c06b95e129af461f920080e709664baf669aa6c7adff61ce37bb449a003b90a64c3d41dc57e3b72344ad2be9312899bdcbad3e74a4533eb7c04fc6f3c2b70506e28f593432bc358cd2629e497283456bd331bf0a555c9fc79f204775a601d2ab39c6ef88b6213fbb937126a1d1e7ac25a80c0e49ed7ca50e5e2dfb4a9957bf4f616b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T648 : Nat := 13054193885589584050623873024
private noncomputable def S648 : Nat := 114254951251968
private noncomputable def exps648 : List (Nat × Nat) := [(2, 30), (3, 40)]
private noncomputable def certs648 : List (Nat × Gap) := [(1,⟨rootShift (F648*1) 0x410898f6daa794e17b670 2515 5, 21274969747817, 113046544662271, 6703306412331, 35618646546100⟩), (3,⟨rootShift (F648*3) 0x4b1824fefc936cb578e30 2516 5, 265892269076, 1977006467609, 15214267142805, 113123652093319⟩), (2,⟨rootShift (F648*2) 0x5bf8ac2293ad1ac43a488 2516 5, 18000177747319, 76223908116808, 12058916314013, 51064925136337⟩), (6,⟨rootShift (F648*6) 0x6a330bc00d929e3d399d4 2517 5, 66280277308129, 98451236875948, 36039659066510, 53532501006151⟩)]
private theorem check648 : (certs648.all fun (r,w) => w.check (F648*r) S648) = true := by decide +kernel
private theorem sBound648 : T648 < (S648+1)^2 := by decide +kernel
private theorem matches648 : (certs648.map Prod.fst) = cores (exps648.map Prod.fst) := by decide +kernel
private theorem T_eq_648 : divProd 648 = T648 := by decide +kernel
private theorem fact_648_checked : F648*T648 = factorial 648 := by
  change F648*T648 = factFrom 1 0 (600+48)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_648 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 648) : factorial 648/Q+1 ≠ y^2 := by
  rw [T_eq_648] at hd
  exact exclude exps648 certs648 fact_648_checked (by decide +kernel) (by decide +kernel)
    sBound648 matches648 check648 hQ hd
theorem band_639_649 {n Q y : Nat} (lo : 639 ≤ n) (hi : n < 649) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn639 : n=639
  · subst n; exact exclude_639 hQ hd
  by_cases hn640 : n=640
  · subst n; exact exclude_640 hQ hd
  by_cases hn641 : n=641
  · subst n; exact exclude_641 hQ hd
  by_cases hn642 : n=642
  · subst n; exact exclude_642 hQ hd
  by_cases hn643 : n=643
  · subst n; exact exclude_643 hQ hd
  by_cases hn644 : n=644
  · subst n; exact exclude_644 hQ hd
  by_cases hn645 : n=645
  · subst n; exact exclude_645 hQ hd
  by_cases hn646 : n=646
  · subst n; exact exclude_646 hQ hd
  by_cases hn647 : n=647
  · subst n; exact exclude_647 hQ hd
  by_cases hn648 : n=648
  · subst n; exact exclude_648 hQ hd
  omega

private noncomputable def F649 : Nat := 0x40743d30a103bf5b4d412593359e98d3f5b1b6647db90d1db13986625eb19d3203a546d2ac65384f00626c08675b7289dd1a57aeb3a3a8058de528aff068e88252fc4452785c92000dcdcd1c993d301d2334ac25385f1c422803c4d3dc48e9073e2145f2dd148eb4c59afb3f2d96598f068ebf82a6c4ec60fecb66116444d9aeb4e577f46ee4cf582413bf855d84310b0856db1f9d999fac4422317bd3fe57f3b8b94800d45cdeec275791a6cf69317bff728c74449fa3c8ca1ece701a2e135608eeda2e7e6a072f78c57f8bf5fbcaf2796062eec7514e0397820a3151f16cc1a158cc4a08db29b9a3d5fadf8a08f7b5dbe5e6cfa2584f6f03e31cd904a134a26c9a132d2a6ad04c5b7ab62b109105adc95aeb4077bb1da626d999a9f0b39d96716de0ff259d3f9d946dfc5b5e0fa66a4e513be4cd87069ead0d80744c6ecd4ed5ee866270b7c87346559be6d8880290961a968cc54e9401799408ba09a88fa02ae1e3cb3a039777ead31a6e4b53394f05f95b21dc57a9fbc2c93e46a13dae6e948f7642cdf815aa1d25c92c7f8dceedfbc6e402450b20231326fb9a886c7a386bca471a9bf92a6a844a24e3c2dc75b0fc6b87181dd0662a526d2bb8066e6b46eed6cb8f931b18996a35c9b6adea243d2533799354355574b810c73149a4397422ce62afb19f9b22cdca3468fa5732dc67ecd0d78372176dd08975072f36aef42cd75e4001fe6cca3d17aae85aa870cb0a6787d4336e64d428fad62c68de5d40ecc51dcdffc1d5f7c41ac1cf444c7e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T649 : Nat := 421201
private noncomputable def S649 : Nat := 649
private noncomputable def exps649 : List (Nat × Nat) := [(11, 2), (59, 2)]
private noncomputable def certs649 : List (Nat × Gap) := [(1,⟨rootShift (F649*1) 0xff18c06f76a4997b87280 2558 5, 96, 613, 13, 83⟩), (59,⟨rootShift (F649*59) 0x84d7d169f7e9a7d4a9eda 2560 5, 161, 380, 186, 439⟩), (11,⟨rootShift (F649*11) 0x99d43f3a6cddfe2c48773 2559 5, 41, 433, 25, 264⟩), (649,⟨rootShift (F649*649) 0xa036f8c4d3672e6b788a1 2562 5, 205, 642, 38, 119⟩)]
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
private noncomputable def F650 : Nat := 0x3ecec42ff44c3ac7e492bdcca34f4d763505d2e4979847c6ddd4b303271a5b8d458fa95a5bdd8cf6e65d3ba155d6db85647ceeba9fba07e2e63cb3bb96d5cedb79561ac052e6dfdcda1cac37e1271496c5f1f736b5df5d0e728a1b2b4e09f1dfc72520fd1145981b7b3e78127b6dde36316d3e9016d8c689af4c0a64328aaface0f444a1f858f8391a9743adc6ecb8625221be4538119866b5cc636c179b8332d37b2aa0660ec28da519e6f46183fbf9862e56dd7a8d50385361172168bcd7926241ff0271a4e947b602335a8b27a2964c3a94571b1d3f95227a41fb84f5482ade5a8dbcc2bd831aa3a2d72a3034bbee5814c0d71190cc1db849320d8e6e620ed4e2c963aea5232bae488e2633c2934a9156aa0af7fd4b28614cfc4ef20b6ac5b2d04cf64e45831a1ffca5b3a72d4fbadfae8b9427c9f7a4eb6bc31531e13bd887187cc721aca7ec03492dad403003430543904ccbe174ae42c5d6fcfdac0c85178290a46056c5f79d79961433170dcbf5383ccc639fa9ff4cbc49dbecc41c1b9a1a78d5368b1e1a2917410abedadc8ff9386f0a782ad6be4bb4ef13ef4d5ac5ba11d8f9fc21ab38f4bb9815a9938e72ec1e917be2e3142d62d09bf37deb1273a17962d9f2a3d73ba3d765b09cfe6544fa5ee83245fad982ffc2723da58d2996eb66125933086db4ee38851cb58b971722ffb3996edca4bf3c80e8f008ae52d74808550e44b47d09ee1c4b6602557e6b19483879f9bb39450c745a85806a9ff2c48704e2ab6c15c5d0b709530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T650 : Nat := 75418890625000000
private noncomputable def S650 : Nat := 274625000
private noncomputable def exps650 : List (Nat × Nat) := [(2, 6), (5, 12), (13, 6)]
private noncomputable def certs650 : List (Nat × Gap) := [(1,⟨rootShift (F650*1) 0x813590d9fead1e4e37e39 2543 5, 56689237, 213298614, 47441703, 178503893⟩), (13,⟨rootShift (F650*13) 0x8f5843b6dd5e97c11a821 2545 5, 65835891, 160952788, 110986840, 271335909⟩), (5,⟨rootShift (F650*5) 0xe722f2d5c4719b17b0de7 2545 5, 33500330, 39073739, 210466959, 245482090⟩), (65,⟨rootShift (F650*65) 0x8036230457bb4761e2a6d 2546 5, 18741741, 246808703, 11479619, 151174316⟩), (2,⟨rootShift (F650*2) 0xb6babe00f18104c26c3c3 2544 5, 9409871, 14670199, 168794619, 263154580⟩), (26,⟨rootShift (F650*26) 0xcab85ade78499209ed3c7 2546 5, 2465837, 11706098, 55819012, 264990275⟩), (10,⟨rootShift (F650*10) 0xa3702dd2094c77bdcc658 2545 5, 30033587, 30294970, 254086883, 256298207⟩), (130,⟨rootShift (F650*130) 0xb55182d01285d5c52eb6a 2547 5, 32236384, 225253727, 12588447, 87962552⟩)]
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
private noncomputable def F651 : Nat := 0x3ff5d1ffc69a8f2a1224b61e1435c416e1782663293fb5c07817da1dc45e06098f0ae41c3579028efe1a964558763da6fac3527c19b090ed33ee9a0ed0cfe12a9da907ad46423ee20b7853253bdaea8bb9d1c2c43e5bab7db73aefc5af7940d5cec35b0ab878d7969c5d1b62b2ea3d02ee234a9bc796492a43d0ca8bb9e5118fcfbe5cab4a6c39c19d8589799663b77fa09e58661547e3712f320c98455db6c95c46e19502c40864725e7be21ba8ede4c4ef762e5ae7bba706fcbdcbcfbddbffdbcea9db5c2cc72ab0419706d773019928f031ed8e76a47168c80153419ccf7e950460e7bf7ef6360296faa8cd9877ddea769be54a21df7382879def70c2bfe269cd7802d893c510774c2f27eb415335dfb8874e13dfe2ed33171eb85a630eb433dda1f04220913fb30c1c40eb5f5d73178821ab670c1f530cc9adae728a2c886919b97b67d9470a1c6ad5a4e6f2e47eb75f504db6def779370ffba409acd6539a0bf222300195b06078281577eca53860f89778fafa2fbf7bf0bb4f2667349b43ac49a9162d8e868745342131f33735b2c4d2e909f0485514c8d08084d7fa775b11ec33af382faa10b4741a019271a975e66fedd501dce39c216aaa64d3aef99463a2598dcbec8f0f979399b4eb47b402b9c313031c9a48740473226c132182bc23cf37dcf0c3cd57201c72f1c1b06899d5614f50ca4b5314f0ec410bfbfede3ba20db7b7dda3c90bcf00d911f99b8a3d3f86d07fdcbc421d5cc7dbc8a3a533d8f07ee88ca23e1bac53b56db819a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T651 : Nat := 179607287601
private noncomputable def S651 : Nat := 423801
private noncomputable def exps651 : List (Nat × Nat) := [(3, 4), (7, 4), (31, 4)]
private noncomputable def certs651 : List (Nat × Gap) := [(1,⟨rootShift (F651*1) 0x800a2f374379b0b6521f8 2557 5, 211159, 213179, 227989, 230170⟩), (31,⟨rootShift (F651*31) 0xb7f915f21c9800a7c17c6 2560 5, 96472, 168933, 240053, 420359⟩), (7,⟨rootShift (F651*7) 0xc193f4f2a976a2edee7a7 2559 5, 186916, 320085, 115877, 198434⟩), (217,⟨rootShift (F651*217) 0x8b120ce54008d4c5d69fb 2561 5, 67450, 172281, 132271, 337847⟩), (3,⟨rootShift (F651*3) 0x93d8fcba38884991900d3 2558 5, 42278, 400709, 23203, 219917⟩), (93,⟨rootShift (F651*93) 0xd46f07be086e61b340c54 2561 5, 102013, 380759, 27801, 103766⟩), (21,⟨rootShift (F651*21) 0xdf864a3f551a2249bd3c1 2560 5, 15015, 342572, 6698, 152817⟩), (651,⟨rootShift (F651*651) 0xa095b4ec778d4ebe58b0b 2562 5, 229949, 326050, 149762, 212351⟩)]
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
private noncomputable def F652 : Nat := 0x19c57df0fcfe548d967842e63769eed41685d0ee5412b5ffc2ce3e1634bfab2f9bd71c63dbe877faddef6c94cd3bc7ffc0567912bb9095d0b7c3a72f38137fe1d3b1a031e1bdc06b04cda582b55b98931e2971d327675c9e0d5787754c472dc23bbc582c0bb00405d30cff409e2ebd9777f9f2c6fc3c9b347e98c6ec29fcd87da61c15ec045a30df54df2b1c48c9d2441586af0bcbf55813eda7bc30c51c12bb68b009ee66a2654b7cfcaac09c855d047a206824724738a1940dcc49fe79dfbd8eb09eb136460ef2b06d5add904bac27a7fe6750dfd435b59c442d0e6f31d7cb6c182c2834ba8c164da59aa35ff83913594254d334e2a87c21094e997071c166f4b2f641f4b22b91a20b43946146adb7684d9f3d812f123f249974f4ec481fae25716ead4a89191e49c54ac220e413568f9ae4e4bf59511ae84438732028d2461ae026868e34299d5b3796e75b4fe0653a51edf6478f0f3bb70edb1685f40d518f081cad98a7d01cce01a420c07af68b071fccf14b3c51b6e1ae38036511e5b082921f4fbe097eb30d6f7aaf20b237ccfea024c817833b688434d1b9de9dba42cbea6bf85733dc14eecc81a0502161057f7d80470b1121bf114e0b4f4619c8b31b621762e6f1f5b68cacfce3bc7d2b5f0cb7bd63abd4070f107efb42eccc43c48b9f0b3e45704e12d9a141e9fa063bbd48b8dee2269f943f4e9766d83bd2ee00475d954491e273df74aeb0a39d278cbda13f1f39bca6571bcc7ce5dfc1abe1ec062af118bdf49e6f8133e8d83a0f8a0c7b440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T652 : Nat := 277167808
private noncomputable def S652 : Nat := 16648
private noncomputable def exps652 : List (Nat × Nat) := [(2, 6), (163, 3)]
private noncomputable def certs652 : List (Nat × Gap) := [(1,⟨rootShift (F652*1) 0x1936c405377295183d45f2 2567 5, 120, 323, 6107, 16438⟩), (163,⟨rootShift (F652*163) 0x1f993865e136e7d0fa9f4a 2571 5, 1527, 1891, 12388, 15341⟩), (2,⟨rootShift (F652*2) 0x11d43566dadf0dedc4212b 2567 5, 1024, 9897, 1433, 13850⟩), (326,⟨rootShift (F652*326) 0x1657f149c4b9c2f78cee6f 2571 5, 2211, 5425, 6331, 15534⟩)]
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
private noncomputable def F653 : Nat := 0x1a9c1caa6a2276e1e30654b1f77570b8ce28d19be09443420298a07b28d53b4e4af53faf7d5416d3e9d021325ffd5dd4b2a44e344a1d2f491a49c2404442d1e5526afef220a5db0ead0949c908fbc13a9f75249fdd0706594e624b5e92914495c1c2a80fa39de8fd933e330160630e7ec29d4b015671b83c53a6fd60e14012f0db9da6d86437ffa74cfc8b0de0f9cd5f701ca3071487036648bd668af091d12137fd3fd35b4a85ba65bfad3aeb45d774b825247d39ac18d7a5462fa242bf66d75fde267505b83629b467b3cdc268131778ce60e56d49f788548b64a057e2c234b15c8106101e898e647283be487eb4cf49f02e44753697fd95a2bd874c2a37fcbf04cd8ed6bee0468f7d68ba4fb936bc9e2bf1899cf6202b6d09541af6e4c5e05947a86e29144d10c40d4c114fc6d435cafc17a6e68105ff62047673ea87a7ba1a4a7f2de3c9f0ebda72f6bbc24a427bc7d3b7b9a803c50f672eb881f469df596938ed0fcc2595c0e1a309b3806b678ea9b4453998c00a2eb25b6d4c44f75ad7fe9fbe0917b1eaed7ab5620c2598d577c97cae95e7076a7d05fdaf485e2d2e71ada7705536fab129bfef9e1fe11c30bee5b2d3818cb3bf8ec5e73beb5d6b65f48b54262a00c992bdf9c64a905159231278ea3a9a931b3f6d49672f7d8a871e68f72e78df7b29bbf048843be25176301e506fb8d3e89f9239763cf998e89c41f9e717e71061480a66c498fa5d09f391d6a5833050db0cedac4131ba106b2f52401a27de3d452ca8cfdd73370f54a22eecf46d98aeb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T653 : Nat := 653
private noncomputable def S653 : Nat := 25
private noncomputable def exps653 : List (Nat × Nat) := [(653, 1)]
private noncomputable def certs653 : List (Nat × Gap) := [(1,⟨rootShift (F653*1) 0x18d0456ab3ff23fa7c8fee 2581 5, 24, 25, 1, 1⟩), (653,⟨rootShift (F653*653) 0x1f12acaf8a2862e534eae8 2586 5, 7, 17, 5, 12⟩)]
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
private noncomputable def F654 : Nat := 0x4122d69236b825f43dfd345ad82fae67d4887cf8d4ec572e0b6ad037d9709919a1d3ee334660e25bdb2b581eb5b8390b886e8c8276f2cbf09f77c064ee3313b8cc8210a39bdbfc106e9ed6ec74391bbeb8e109fd97c3675a2b63f767c939320c85a8c6dd8342f9444e64f8608e0ae16f74aed22e6a479d10f0e8b002781271562f965ce75d3b13cecfa1b3bae188d5d834d8cd0d675339e2df1651b7fd58c06c50df51924443018d3da5c8ff93a84235bf05f8377644889cfe03d9a2ce736f1b56324d1a0a3cf929c1db47cfc296e1d28891f09b681c2dce441c67c27be5202e97c5a59d51bacbdc3d1f8efe43342816440ce8f3b6548d92a4d437f604433d99e283576d901d33abccd1c3c742096e985b794b7328fd48788e47618ac80cc3538059ff4f619298b46b89e2091bc351ee3ec3ff1a92642378f954c1d16b196b51fc7312840435d79937bf1c1218012341902cb07867311506af461976a8279bad840f70fe6e8b27a931f276c0cb4f283099482c129e2ec542fb5b33f7e08bfccf076ea4121465667f10b680bba4a7f7ff2e22cd0911ee6e7df6fb88200e7056397e0701ebdc7fa13c26a9b44ccca9bb897e06f66044460877dae12447204e64fec876b14f99734dddf7930cb4b4aae62d017bf6a2137d5d8807559e66c8082e7cd16de330d244ae69d0c32e4004e204d803fe46d4ec83c6763372456ec7e0e53b905061e329452cd453b7421d337d12f1e81640b57caaf4624810780a9606cec2e2f8fe9e78a898cd5608c881bce9402a872d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T654 : Nat := 182940976656
private noncomputable def S654 : Nat := 427716
private noncomputable def exps654 : List (Nat × Nat) := [(2, 4), (3, 4), (109, 4)]
private noncomputable def certs654 : List (Nat × Gap) := [(1,⟨rootShift (F654*1) 0x1fb83e8f77a4632684dfdc 2572 5, 147222, 408245, 53993, 149722⟩), (109,⟨rootShift (F654*109) 0x184e3a0fe5fe73ff081974 2575 5, 85535, 130904, 200579, 306969⟩), (3,⟨rootShift (F654*3) 0x125039abbc7c3e4f6eade9 2572 5, 98579, 135385, 248933, 341876⟩), (327,⟨rootShift (F654*327) 0x1c10cf0325679ad20f81ca 2576 5, 9291, 27497, 137660, 407409⟩), (2,⟨rootShift (F654*2) 0x166de13ebde180e5d2b938 2572 5, 33949, 216573, 46354, 295709⟩), (218,⟨rootShift (F654*218) 0x112fc75d56485c536a8385 2575 5, 295779, 409517, 184739, 255778⟩), (6,⟨rootShift (F654*6) 0x19e626da631877f4f3e4fc 2573 5, 33927, 82078, 149659, 362063⟩), (654,⟨rootShift (F654*654) 0x13d86d4a1cbccb29634c07 2576 5, 69905, 95561, 276631, 378158⟩)]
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
private noncomputable def F655 : Nat := 0x43c5adcee984dd2960df3921c7ace7db38c3fc39c957b3fb6bcf25d841ac574f96d485ef236a0be929179cce0fa8188c90ef492b118f5b29ee4bdfa5fe8fbd7058de34416c2eb896041e1a13520d615ce975fe2ddbfc3eddb1a8d61b65970804c759f6a7066561dc91bb56f16ebab8fffdf505d14f2728697fb72e90e05fc10bdb28da3a48296e6eff2e661ff494f04c4696f4c52fc6f291109e72f054b8cd55cf76616e0dd61bc415fe93662de038802cba5f33d514836300874be393c9be83b5c47697dfee978d8ba088900e1a3b8b1fb0558b41753fe02496e3e0b7df2ca2b412cfff7fec9a4450b6a5edddcbf6f0455d9d8e9494b097c58dd7d4d295bfc8bd229f999e076a86dc5bff89fa0a01737f2b427516f42f7eeb2122c58ae2f3b4c49b72ba8b7d0b7ed36b7a80863b88a56d03441de127faa4a39277e2650e34f1857e9bb28bde516e6ea3d10cab00b73e59ef701224b1714075db54d3b35d2b395434cdd23f1c8330fc088e1bfd1b51730e64333a303bfc6ccfe9115d68eb5f015e6cdc6493133f03dcaca30503557de53bd4921bf56a543019904a19351bd8f8c333d3257d899499c13a22b75499a9d76403c22cd56ef0c53dfaad372ea3f24db969ca39bcc595f0aa36fb9105445fe16b6066e3472b9ac71d0c09d8ea24958d38f0574cd860e3fe23a28b2b15b25240bfb3bfd6749efbdbbf528eb68023a34ea1f9efce8ba6125b6000ddd17f346a27997afe3bce179f95e12b4967a92bbfdc708a13b68ee7fe2d5451106f95f4802e0b2c0702e4e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T655 : Nat := 429025
private noncomputable def S655 : Nat := 655
private noncomputable def exps655 : List (Nat × Nat) := [(5, 2), (131, 2)]
private noncomputable def certs655 : List (Nat × Gap) := [(1,⟨rootShift (F655*1) 0x1f18c0f81ec652aece4db7 2586 5, 389, 408, 430, 451⟩), (131,⟨rootShift (F655*131) 0x15bc4638a01ee11450e38a 2589 5, 199, 209, 617, 648⟩), (5,⟨rootShift (F655*5) 0x1bd0508cb5cc2f0872d048 2587 5, 535, 622, 123, 143⟩), (655,⟨rootShift (F655*655) 0x1370d6967815b530a5e6ec 2590 5, 365, 549, 244, 367⟩)]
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
private noncomputable def F656 : Nat := 0xa4a23788e2d05baa9b4160d22d89a6b0a12876cf1701b06710da06be7932b220b89741c8375f5604e133757e011a4a57b1e4b0808e0475497086dad134cdaa875049ce97f6117afb371cb0f7f0bac2a672d6eac7101243371ae8752efc46886caaf2ac658813df701851e0af3c2c92ee2ee1338685b6ecac8ec36e6f84aa08dcff275460acaea31ddecbba391c5b59d265a36eeef892e1d05f8d2c79a6996da1d492cf30e7e618fa6902794926924e17dc18214f794eee52d336459b4493bfc46fb5ce43cdcef345b6e3dcb69cbfcf84cd9e91f74a67201054562ee9a283119622c4a7d2553b1fe051c9abad2743fd36bdd1bd2caf13bb8bde7ad1bf1b275fdbec3b413fefd3ac467bdacbf63473616734873e1d11ab15a39f18d05c5c707151b31cdb1363e0ede828db04dc8f8091fdfa2cc0fd19fd4aa0cf720919d29a484718afecbc0905e21187c0e4235b990b6d001ce4f3d80a237c398df76772c10305b4fd89162b51259001588a9f11ad62be60fe0abe01fa85c66e258b7e4ee6fda268b3b69ec49957e50d95116e7d6e98dab866e862bed64bdd3377603f06af04876571ee3903c23021cecab21d076597a8700832bbe58fd0a5556a3a897782a29f507fdbac3f90d773fea631ab8ecfc611f5c373edc5c3f579d25c81bed42e0aaf6d493fe2d9be80f91af4a839bebb332bde4b46878c3f53f4e2780b972506ef6db087fc264d88ea94c0451d02e1edd637e37fed31eb9c44d3ee051c378f7c05b2c83adb2a980869e89417dd9e0fea4fc7d672190ece00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T656 : Nat := 121484031819776
private noncomputable def S656 : Nat := 11021979
private noncomputable def exps656 : List (Nat × Nat) := [(2, 20), (41, 5)]
private noncomputable def certs656 : List (Nat × Gap) := [(1,⟨rootShift (F656*1) 0x13f3a4d909f961ccfafc1f 2576 5, 3306816, 10726703, 570959, 1852086⟩), (41,⟨rootShift (F656*41) 0x18ed70930ebca5bf05dca0 2579 5, 1395970, 1944609, 7406359, 10317179⟩), (2,⟨rootShift (F656*2) 0x1c374ca0b3dd4c6b6a2b6f 2577 5, 8748617, 10590755, 501830, 607497⟩), (82,⟨rootShift (F656*82) 0x11a05bfc2d353a9bf304f4 2579 5, 9227675, 10246069, 3527604, 3916921⟩)]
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
private noncomputable def F657 : Nat := 0xac9c49c43abf8de1f9d01f11ca13ab0a22a55b4347c5e8ece7dcaa26f2b4a9fde807fc40f4b444755cbfa811da24514ceb91ba69fb4650ba11b7c208edf4046d917e3eed56da9682df745a52b7893142febe35bba6fc7010058103de653daa2d331b3a0824252489d83fa9c3e66ddbffc4c1890fdf6cecf05251438107d097933ae43e471004974dba7261cbcb4197d3044eb224d3730850a7f976a6c3794ab647e18b2ece3284cf2f032f2e3c26ae1a2aa0142f440eae1ed9c0b81d47459b54e23214302be3b85725f462d4d160e81c503511c3bd00f437e2ecfcb619628a2e83e8beea86dff3e1a2d5b219ff242870ed03d38cbc9848bdaf5d70b8667ce0d5d3251429f7896b3c2210dab14d537da980fedfdbf21274026f6d94ef2a05cdf668a52417d5e8222c60a402ab808ac94a69db3cbdcc014e5ded9024f46217912ae85333d40a8afa851e7c1b63b0fb294320adea8d075436f8a2938ebd322e9754f0cc089412b760b369ead7e6481e46d9655b0cd2c60589f9b4a783474ce05829d713a3116733d7fb7ed02ef39e94ed7135e9f08cf96d166a381a9ba0fff71ec1c7d65f94cf3634be3169580b549f1484b299cd726ce22690bb78a6ee8493efc6e97a9084fb2cc62118f8638480a40308aa97a725307adb78d41746b925a625ed76086c79d4560c558d884ecaae2602e1eed6a06e293fee268ac6f030c067cf565a0b81e07443b3d61542620242797c6ac24da63026d8ae2da6767fc88a13cad80e4d0b9b2af7cc94e6c74476880df6363bec31744efe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T657 : Nat := 283593393
private noncomputable def S657 : Nat := 16840
private noncomputable def exps657 : List (Nat × Nat) := [(3, 6), (73, 3)]
private noncomputable def certs657 : List (Nat × Gap) := [(1,⟨rootShift (F657*1) 0x137c3a73dd87203f1f3b9c 2590 5, 1879, 2675, 10927, 15556⟩), (73,⟨rootShift (F657*73) 0x123e9facc822c4344119a1 2593 5, 10699, 13382, 7457, 9327⟩), (3,⟨rootShift (F657*3) 0x167fe8f1bee50a8d07e278 2591 5, 7893, 11023, 7951, 11104⟩), (219,⟨rootShift (F657*219) 0x15112bf6e0ea8aa6154320 2594 5, 533, 7983, 755, 11308⟩)]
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
private noncomputable def F658 : Nat := 0xabd320b88ae885d3d2d0b9640e84e88a5b1f5f716bba1e55f5efd113387f663f32e182452338d1cc04f3ab65887d0aaa264ef19d70fcf8ba07e78bbbe0c7873261d6c18b94ff2f66a02b586995f346426cb8116eb1c49ab9a0b330ef6c32664757de960ea3b83ff4e19e87f645378ac1d5b9516644e9e10107e0e9031a8bf6fd5874891b19bdef43f02c0ec64f0824000b3a34e940bc5ecc189213e9ab0b1267ba4329613497de5f976ad660e1d368727c5ec0f2a6800614d0716eafe993176eb757425f7b2a546a89eabc3b92875e753962457714e677669df68a39e9da17326a9f54d7a9afd52d691f86ecf2599f5d1a6123990d7a8fccf7ce1a22bdd44bc09d86ca587ecb5d5e6a799f8ba4a751e9077ad6236239386fe9d3711f2aabd7338d3bfc3cf29ae770cc4059ad4c3bd86d7e3832b81c53dfce4df4e988799d456ee76cbcd43b602062fd8596d7fd23bbe989efef8f05dbd51d93d105ffd85c39c285da84c9f3b9984382b929171914f437446c6bd7aa4c04471dfc30f1fccc36fce04b8d9a482b397d320b57d5920c8eddda3464026016cb1da80b9b75bfebb2333cd2529bd81db3c03b502e97bbeeea6038482abf5758619a8a17bc4ad8bc966aec1488999e11aa6817b1de2e55c276b10f56a20534fcd3545eaf9c7a4a2471f9a5722c6cee911ff1f04116283c31c0960df5ca2819d92676e45403146220e1fb93f084f17450d28f9e4a2e3ae1fb51bb32ae54c6beba7e7ea0642e96072fc7c8021a76594d8ac36407fe2c3de4f5a2fcb1c5dbcc0ae9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T658 : Nat := 187457825296
private noncomputable def S658 : Nat := 432964
private noncomputable def exps658 : List (Nat × Nat) := [(2, 4), (7, 4), (47, 4)]
private noncomputable def certs658 : List (Nat × Gap) := [(1,⟨rootShift (F658*1) 0x13879f0e4f5a0f9b5f53de 2590 5, 13283, 19111, 295410, 425023⟩), (47,⟨rootShift (F658*47) 0x16ca28630e197f2ef619f3 2593 5, 159979, 167262, 297289, 310823⟩), (7,⟨rootShift (F658*7) 0x1d86b7893dfb659ddc40e2 2592 5, 36103, 378419, 13869, 145370⟩), (329,⟨rootShift (F658*329) 0x113a356f2acaf4d5de23fa 2594 5, 67917, 410681, 15425, 93272⟩), (2,⟨rootShift (F658*2) 0x1b9e88429ac62132a2203c 2591 5, 211084, 394813, 215629, 403314⟩), (94,⟨rootShift (F658*94) 0x101d5f5d2f5ebefa52221b 2593 5, 90524, 257729, 63425, 180576⟩), (14,⟨rootShift (F658*14) 0x14e0d1ebc5d73be2b7833c 2592 5, 41202, 132817, 94723, 305345⟩), (658,⟨rootShift (F658*658) 0x30b9f438bc7fa90948af7a 2595 5, 147206, 182817, 280965, 348934⟩)]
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

private noncomputable def F659 : Nat := 0x1d4b72ee5310ee2e8a782dae056e0ee6a114c67718cf7e46d84b8b996fde346565e86fdfc156db2697a21030f17f43a7c332aa33bb6c42481b73ea17d3e381bd57a17e0430d4134aeadf922ddca05c259b26e61b6d69abd25127035e981fc55195bae1d623eeb8228dfd179c136db02dc97ab50520845777421e0163fae842fbaf8ea8ebce4f2e8c7e6f4a562f98ab6c390571a99fd2d33bb969f2a9f06f8a06a5f5848c7aa54ac43843162c1847f19742753b9f73f4e341080151cbd1f4b486b1fd13deab695eed5110ca5388bbf7a215fabbd8cb3b6aad36d98b3946b296356491a42bd84ca70e451d737a560352395e580079ec6f7d89d370662c5c65100d6a4d465975eb8c1e5c0efcf7826387ec5123a96849c0d74f654cf3441ea1800c10444707d65c3df47195105067c9f1628e401178b29c4e1ff41ea133acaf515d2bc16d53c35fd72e856972922682be705c1b435c6d4abac2d609e0d732296f5d4319cde1c426b0c0fdad002e878b7b92f72b63770f1c9f49b7837d23b32048fa4e90ad5ab732f8e6f8f12b49103b3ceda1c13debb28d4a32eefc544d89b33d8a122c4268920007d9ed90506b97d57fe673749430a9975e4e688cdd1a35096c9e5dabafc594604c57a5d6d022876085d4c5c4ad3c83adf8918466d2454c872567b0ef065a9fb0649667a6153fc6e2b2db74e179818fb174d9292f09763ec58aaa8113ce3bb8417417d1bcc57892f3934fb5680a3cad9ee6d67ca93fbf29f889f0b2839afc0ebdb031c092fab9d2d2097a7baf7a74ac8334031cb81c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T659 : Nat := 659
private noncomputable def S659 : Nat := 25
private noncomputable def exps659 : List (Nat × Nat) := [(659, 1)]
private noncomputable def certs659 : List (Nat × Gap) := [(1,⟨rootShift (F659*1) 0x2f4c5b88327b2a636adb22 2609 5, 7, 20, 6, 17⟩), (659,⟨rootShift (F659*659) 0x3af596acf62622122bdc44 2614 5, 16, 19, 11, 13⟩)]
private theorem check659 : (certs659.all fun (r,w) => w.check (F659*r) S659) = true := by decide +kernel
private theorem sBound659 : T659 < (S659+1)^2 := by decide +kernel
private theorem matches659 : (certs659.map Prod.fst) = cores (exps659.map Prod.fst) := by decide +kernel
private theorem T_eq_659 : divProd 659 = T659 := by decide +kernel
private theorem fact_659_checked : F659*T659 = factorial 659 := by
  change F659*T659 = factFrom 1 0 (600+59)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_659 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 659) : factorial 659/Q+1 ≠ y^2 := by
  rw [T_eq_659] at hd
  exact exclude exps659 certs659 fact_659_checked (by decide +kernel) (by decide +kernel)
    sBound659 matches659 check659 hQ hd
private noncomputable def F660 : Nat := 0x93c3cc455a278c2fc13211c0a95c117b43b1e06ca4ef6738c53e4712e1fdd14eb9320df80be615270f5e4e44af4d5219ea420738eb53a73e2cf92eb4eb9e8fecacdc1a18ec76621738f0253ae5f508df9f0d9e2457a271f48c934269dc35bfe657b20112d6d90d29900aa6ae770e5a0c0233316d5039afceca7508f576e97eedaa5a62f88d18a9edd69c8265f1a66b877843415261e6a7cbd9977606d31cb7ea23ffb05982f03ed529fedb9ceef6d31cad7c066b872a41465c9b32858e9a5aee4f90fe84be3537110b644f5467c94012421c28b105f728def53e5b18de4ea5547cd45215627223606769a44ad9724dc4ea31636b46da632078faa93dfbd27840fb8770200d2dd738d1373830fb7db8fc2fe5434d7221dadfc5ea2037604fe3c7fb949f9a72d75943dd577c9126f5e77be96fc655b163633a5e40d5d0ce1f86efcd0e83de2c0285f410a8036fe0ca01725a5569ff3242e59bfeba63db1f1a31ae22a98e60bad61dc76098c5203c1da6b1bba80198f226e935d650f08e25c9c427bbad1d90d8075e3ee817c4a9fb99750a1566fe7103ee33f84d0c3e7e8dc9fdbb0577895d5146d04ec98c955310769f72ccf2b7ab926a829d650e9ac10fa25687cfa9b2af42562f41ca93fc5a019956bf26d5dbe633ebb0ea9b42f8715746891adc099b1c3919ef8f84fd32d9f63da0aacd94a4a8ec5dab91d8290d765e92f1663c36f73ef1d1beffe473f913015f2386105056cc4388a5d760f3fa595a25dd9844486eea549bbd63344d2e36af86d968ee900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T660 : Nat := 6831675453247426400256000000000000
private noncomputable def S660 : Nat := 82653950016000000
private noncomputable def exps660 : List (Nat × Nat) := [(2, 24), (3, 12), (5, 12), (11, 12)]
private noncomputable def certs660 : List (Nat × Gap) := [(1,⟨rootShift (F660*1) 0xa87a7ce0c54fc0e90244b 2562 5, 33294411717698179, 38566983907400874, 65450177517434366, 75815003564385977⟩), (11,⟨rootShift (F660*11) 0x19662a6a578a1f8ff6071c 2564 5, 35418304452492057, 74423688306274217, 6422780234213939, 13496043969355066⟩), (5,⟨rootShift (F660*5) 0x12d62297fdcdc6a2f15018 2563 5, 65417419641838383, 70239012974605892, 61764402966410930, 66316750570087273⟩), (55,⟨rootShift (F660*55) 0x16b7b6bae3527c0978a0cd 2565 5, 19596977584079461, 81438113921890991, 4187009761021566, 17399733017358605⟩), (3,⟨rootShift (F660*3) 0x1851598506fb61a87bf8e6 2563 5, 39392330130574575, 73315844164082738, 17166769024713302, 31950284698691045⟩), (33,⟨rootShift (F660*33) 0x1d540de12ee6e4ad54922f 2565 5, 4315325874647693, 59767265784389196, 3005726928475057, 41629319645328247⟩), (15,⟨rootShift (F660*15) 0x15c01f3d8941df678bb06b 2564 5, 17616012077048006, 24555241775376221, 58644501568414781, 81745511328587100⟩), (165,⟨rootShift (F660*165) 0x1a3b68686d54944d66d6fa 2566 5, 21645953741576587, 22949732169053013, 73630749069679045, 78065674108421432⟩), (2,⟨rootShift (F660*2) 0x1dc87710d6198d22e8ba93 2563 5, 62639637574639330, 80802864868857601, 10578851032112461, 13646334868987782⟩), (22,⟨rootShift (F660*22) 0x11f5b9b6fbf5da94152a74 2564 5, 11796252187389947, 75419695433995023, 8377387778945254, 53561082349183003⟩), (10,⟨rootShift (F660*10) 0x1aa387662d68872ed5c58d 2564 5, 38954320979569987, 73379157660989686, 31252544681946681, 58871143068478295⟩), (110,⟨rootShift (F660*110) 0x101054a5fcde18f6f6d3de 2565 5, 32471060726728357, 81017918022484951, 30181847968820807, 75306147374859808⟩), (6,⟨rootShift (F660*6) 0x1131fcaa9bee334506a131 2563 5, 3073663424328577, 52711708838164397, 2774703999586098, 47584712164840265⟩), (66,⟨rootShift (F660*66) 0x14bcfefd2b39ba93b179bd 2565 5, 14731088043334887, 21583605223044664, 47942045976361135, 70243432860820897⟩), (30,⟨rootShift (F660*30) 0x1ec283818e543c1f9e9ad4 2565 5, 47217695993280715, 47741836115569894, 48446641546674044, 48984423581366869⟩), (330,⟨rootShift (F660*330) 0x128c82ab2e7a0120fd06d7 2566 5, 21333360359990247, 41707861181170555, 21464322285252517, 41963898753624522⟩)]
private theorem check660 : (certs660.all fun (r,w) => w.check (F660*r) S660) = true := by decide +kernel
private theorem sBound660 : T660 < (S660+1)^2 := by decide +kernel
private theorem matches660 : (certs660.map Prod.fst) = cores (exps660.map Prod.fst) := by decide +kernel
private theorem T_eq_660 : divProd 660 = T660 := by decide +kernel
private theorem fact_660_checked : F660*T660 = factorial 660 := by
  change F660*T660 = factFrom 1 0 (600+60)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_660 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 660) : factorial 660/Q+1 ≠ y^2 := by
  rw [T_eq_660] at hd
  exact exclude exps660 certs660 fact_660_checked (by decide +kernel) (by decide +kernel)
    sBound660 matches660 check660 hQ hd
private noncomputable def F661 : Nat := 0xc26b4695e590107b28416d493751572c63725cd54fccafd23461fe4d2309f64421c006d840a46b15b3be32ec91fbd80555da32caac108e338511dccc7adf967d959f68cfd7feb8b9e79e1ba81684d10c241cbc8c6eb699ae214ca6c0be207a0d5f70f1e4a920c05273cc7bbc7680aa891f72397632b9ce6b1df01ac284a388eb52310cda568848b1b0eaa09cd4897b4c90be3d42f90db09a129b3fd60c0c7f4bf751d6da3fc5149f16545b1a4c75173f17b300de501470650b1ca1d66b3bc2471d27d2ea7c21a35b854d2a853b295988d956b4c4dd68280de850eb96f34e201a019d02486bd55781187960ef1aeeb2a5743c91c92a403c6bc01ba856d08147f4c84930aea0346b3f4c7e08a2b27c85873ece68c07bd9adf090101d494a395a4a0fc4e257e786d5bc55fe84f15f8f9dd95088faf3c380900cd8a7775f6e40d64013f0098d3456039a62b0bdba2b4d1bd8b9877fa15be540502778370cae8c357236df34fa2145b676108f3180ccd896f2701918719b6eb8b3bfc6c975f94077d41380f43e586c6d19028cae813994e47024cef6ee4a50e93adf48e78d47aa6a9e6073740af753ec1b343d0f78ceff908070a4e5aca4c4f084e6a53d317994b7b95530f8dd88a4c92880420ff9e7eb7ab1053532a5e8f989f5df7053e6a1cfbb2295a3936f58652cd09f89a06deff36d7bad4695e0f6a07bb768ee870f9cc00c336bfc6d671eeb847444988b9c21643edbb3b2a6508b52df85e1fd4f6cb48fd39648fca38869e4ad63704873b35740a99fbcf3aaf66b181023d78d6ef3900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T661 : Nat := 661
private noncomputable def S661 : Nat := 25
private noncomputable def exps661 : List (Nat × Nat) := [(661, 1)]
private noncomputable def certs661 : List (Nat × Gap) := [(1,⟨rootShift (F661*1) 0x24b846330c87d4b94e78f5 2618 5, 16, 19, 11, 13⟩), (661,⟨rootShift (F661*661) 0x2db41af66a655e9243aa6d 2623 5, 16, 19, 11, 13⟩)]
private theorem check661 : (certs661.all fun (r,w) => w.check (F661*r) S661) = true := by decide +kernel
private theorem sBound661 : T661 < (S661+1)^2 := by decide +kernel
private theorem matches661 : (certs661.map Prod.fst) = cores (exps661.map Prod.fst) := by decide +kernel
private theorem T_eq_661 : divProd 661 = T661 := by decide +kernel
private theorem fact_661_checked : F661*T661 = factorial 661 := by
  change F661*T661 = factFrom 1 0 (600+61)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_661 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 661) : factorial 661/Q+1 ≠ y^2 := by
  rw [T_eq_661] at hd
  exact exclude exps661 certs661 fact_661_checked (by decide +kernel) (by decide +kernel)
    sBound661 matches661 check661 hQ hd
private noncomputable def F662 : Nat := 0xc22017aff764261c9d5df1c2eb0d8b3f4522243bda81be40193bf2b3e267eaadfc9343ef20d5ab1dca4983483fc808086bc3d395c619cfba041868d6ffb708577f5ab8b3afd68188e61b8c8882c34332681e3d6c82a7a12ea3f4c0cc0d8054be76e2da534cd6113d7213b71a25e37801917a2c3a147c6d0b0d43a841106d261a24d29e9f3a8f09f011b67449108ad21f347cfc33ca45bddeac7cda0927df9ed07de825078d03d0eaa4379cb48e1502b7435c7f51fd341e3e3856fb4f225edbe4c86c35fb25524ff7ffafa8e8ccdc55254231d686b1c2e010fae9ef19d0e84daf3c63ed02b45f12eccab585865548d3a21c474e4750789923a9008bdaefe6672bb631e08f6ceadd8cee6830110cb4caef10b17b27d49b173f796a945908c2290a879fd97e713b392ee74420f8be28ec1ca8f8251c62eab680d6c7b25bce6072edffcc7c009dd3f35b1e7b1bcc102a934c05d127a7b0720d8eadfbe68805ae06f5e8ac990ddc636245294898add9af4582b3373880e76104fdb9afabc44c046e5dcf69f18de9b118a17acfc1939776e417ce21683fe986ed84a4f1030b850b38f58885d74050ab93f795ff1857c1899e9772cb519afb248b9cad107e744ced0c859eec737655c75729999643c552aff5179df2fd97bcecc98f06289e059b6134aa4434580bcb1d184073fc454f9bac4ae69b9cb6e8be918bc570e4e2e4aa0c535625d437193ca653ea6cb5b463d273f2f7fc839698599d61e46c79d57df1638650106adaf8bd431337972bb9e80c7c81267520286252f4d61c0dc0a6db380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T662 : Nat := 438244
private noncomputable def S662 : Nat := 662
private noncomputable def exps662 : List (Nat × Nat) := [(2, 2), (331, 2)]
private noncomputable def certs662 : List (Nat × Gap) := [(1,⟨rootShift (F662*1) 0x24bf61d63d3a79b549dbfc 2618 5, 400, 653, 117, 191⟩), (331,⟨rootShift (F662*331) 0x2051394be2287de359a448 2622 5, 201, 244, 388, 471⟩), (2,⟨rootShift (F662*2) 0x33f80c26410072a386a15e 2619 5, 176, 425, 217, 524⟩), (662,⟨rootShift (F662*662) 0x2db41af66a655e9243aa6d 2623 5, 163, 193, 451, 534⟩)]
private theorem check662 : (certs662.all fun (r,w) => w.check (F662*r) S662) = true := by decide +kernel
private theorem sBound662 : T662 < (S662+1)^2 := by decide +kernel
private theorem matches662 : (certs662.map Prod.fst) = cores (exps662.map Prod.fst) := by decide +kernel
private theorem T_eq_662 : divProd 662 = T662 := by decide +kernel
private theorem fact_662_checked : F662*T662 = factorial 662 := by
  change F662*T662 = factFrom 1 0 (600+62)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_662 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 662) : factorial 662/Q+1 ≠ y^2 := by
  rw [T_eq_662] at hd
  exact exclude exps662 certs662 fact_662_checked (by decide +kernel) (by decide +kernel)
    sBound662 matches662 check662 hQ hd
private noncomputable def F663 : Nat := 0x4abaff35b60369fd885475bf191a6223d892a1d7e0e4788d7a171b366f8605769ed0b5aa3b1b8cfdef2a0c719b7a9d5f5c8e26ffe51419a43466661ceabdacc148162dcf683dbdf947bddb3d97701388a99c41fbbe3f3c7a5cbaf542a506c91e075a228a9f4982b33f01c3b64d540077bea426fa65acdc18b0558bfba9dba6031733ec1d3ad0a360db8307f7a4dd195700c9b382dbf3d02de92ceb828cbe8a11c7f6eebd6d3831efd4414044b9437daf473f37873e72bf6fc21fdafae633deafd3aaccdd432295eb258ce9e08399ea2da96ec3082149c9a9e778789b53d51cd6cf4ee5d82de19df50cef034248c322baea84c3283891f3db8e600ea9a9255ef6851e6fe42618df0b97b937cb3bfd3dea1c0e051618db18f2bcac6f07a5cf6e2701768a8de36437bf074a10735c25b25f14a014627b8f889ac92079450ed0f0c638b70df5d6a12b5a732c81b6336d578410a27cba397c6939b29f55fea9eb1323c88fa32fb71099d79e586637db5e41f7e5db65ba2645a75deae99435acf45551b3f2f671f1d86f65eec03753330cb37ba4b5d2110a05df001978657341ef2cb74e0225a410e298dc38e725f9dd20d05f696423a634225bca8ee419470f116ffff3eafe2bc304581492ff8e7673f5e0389afd34c87b681d0bd4a014459bdd9acc6d40a98e93e1ad9e59f0dc6480c7020018e41e3218d6a76d1bfb00e04183a87e55e8d16469bcd12d6f7cb6d0f148a1d7e9002b6cfd0bc5fd732f029caf398a10f1a161cb5c028e86a6f0793a7c711d4fe5d716a7cb030f785293f3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T663 : Nat := 193220905761
private noncomputable def S663 : Nat := 439569
private noncomputable def exps663 : List (Nat × Nat) := [(3, 4), (13, 4), (17, 4)]
private noncomputable def certs663 : List (Nat × Gap) := [(1,⟨rootShift (F663*1) 0x3b3a2940f64f4e5a613a59 2614 5, 288741, 425020, 68764, 101219⟩), (17,⟨rootShift (F663*17) 0x397574f8ebd33ac0c10699 2616 5, 37072, 38019, 412059, 422585⟩), (13,⟨rootShift (F663*13) 0x20da7429dbd4c155673882 2615 5, 226748, 262413, 218057, 252355⟩), (221,⟨rootShift (F663*221) 0x3fbead627168edec88e542 2618 5, 117035, 422709, 12829, 46336⟩), (3,⟨rootShift (F663*3) 0x2231e0b8cfc8442bd27036 2614 5, 35604, 45845, 327869, 422176⟩), (51,⟨rootShift (F663*51) 0x212c82483486239946aeab 2616 5, 65345, 239948, 73007, 268083⟩), (39,⟨rootShift (F663*39) 0x25ef8e34867eb55e7cd25b 2616 5, 65178, 198523, 109117, 332355⟩), (663,⟨rootShift (F663*663) 0x24cd97bca7475338a7f0d0 2618 5, 281874, 428125, 12757, 19376⟩)]
private theorem check663 : (certs663.all fun (r,w) => w.check (F663*r) S663) = true := by decide +kernel
private theorem sBound663 : T663 < (S663+1)^2 := by decide +kernel
private theorem matches663 : (certs663.map Prod.fst) = cores (exps663.map Prod.fst) := by decide +kernel
private theorem T_eq_663 : divProd 663 = T663 := by decide +kernel
private theorem fact_663_checked : F663*T663 = factorial 663 := by
  change F663*T663 = factFrom 1 0 (600+63)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_663 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 663) : factorial 663/Q+1 ≠ y^2 := by
  rw [T_eq_663] at hd
  exact exclude exps663 certs663 fact_663_checked (by decide +kernel) (by decide +kernel)
    sBound663 matches663 check663 hQ hd
private noncomputable def F664 : Nat := 0xc0aac6a8e4dfdd0ff0408766e81ed45d7dc9fc7ac76589e28f2071eb17c4e944b4c3f13eb623c988ed5bad333cbbc220390f881c53a37da7e14b3920caf47b51b32d0d2ece8bfa0f25d6ef70b68363a3a2c25594b3211d1bfc782786dd6581000d88ccf108cbe7c3d18a88b4d1a38928da18515bf01e8a69014756e93b4510ed71d7da782118a5c825b4a108b72283be281adb82596589892404740738fb4b00af500448a195fd8ac460fd24031dbd7c4a8b3d19edf654cc53873e2406d9bec43d15e594e502dd9d7423ce289d843f86864f0dc68c4be76f819f9f85dbdd1fafc7a5812b37d033d377f38a4baf033706b93aa4a2bbdc223db4ef91df3379f284e7ca5c320bdf542e1f1ebe9dfb83954e50373f964638bc497d8084f26d9c98a9dbea7e8a9e2a8488f2e59ca2a87de7366df62c2355179c479c04d4a4aa0e8c0c86d38edcb0317e236aebfd1ec9012a839632fe4df2d6a5293310a5b7e42502a109dfb84c13e664dde575943400ab5aff15179fdabf2330ebe2e86804015bf7fff886cada0b1b5198194fcc08c3bfa8cb89d3dd7865ef9948003ab916f9f2f7addf673c212cd471465bc91fe35c7dd558db99eb5a171e64ea34d6681f0a5f69282103902cff4d9faecd527113959463ac2640d38ce97dd089ed6c48a3354d8030e60c361cf61e5833f1e2d4abb2a938c72bb1875e8fcc6053b9067646601c6720f15492d492d2f16407f94688a96175b74c4c5b3b1cd3c0016c52e258e34c49da2eb2555213927d011e378bb46f87f55d99fd315b5d799c898862cf59e4b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T664 : Nat := 194389282816
private noncomputable def S664 : Nat := 440896
private noncomputable def exps664 : List (Nat × Nat) := [(2, 12), (83, 4)]
private noncomputable def certs664 : List (Nat × Gap) := [(1,⟨rootShift (F664*1) 0x24e2eaa4e5b152d43f102f 2618 5, 99300, 310873, 91837, 287509⟩), (83,⟨rootShift (F664*83) 0x2063f53fb25696908889cd 2621 5, 204562, 439561, 1613, 3466⟩), (2,⟨rootShift (F664*2) 0x342a4cfa45d3f96807a2e1 2619 5, 255589, 333986, 162553, 212413⟩), (166,⟨rootShift (F664*166) 0x2dce9976a6d161715ea732 2622 5, 15600, 20431, 333871, 437264⟩)]
private theorem check664 : (certs664.all fun (r,w) => w.check (F664*r) S664) = true := by decide +kernel
private theorem sBound664 : T664 < (S664+1)^2 := by decide +kernel
private theorem matches664 : (certs664.map Prod.fst) = cores (exps664.map Prod.fst) := by decide +kernel
private theorem T_eq_664 : divProd 664 = T664 := by decide +kernel
private theorem fact_664_checked : F664*T664 = factorial 664 := by
  change F664*T664 = factFrom 1 0 (600+64)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_664 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 664) : factorial 664/Q+1 ≠ y^2 := by
  rw [T_eq_664] at hd
  exact exclude exps664 certs664 fact_664_checked (by decide +kernel) (by decide +kernel)
    sBound664 matches664 check664 hQ hd
private noncomputable def F665 : Nat := 0x1f17aaf8468e6c057d040da0cacc4122cd5a00d17bc36334d51210bcbe96f159ff2d4d877dc24472363b105687097144fe03bed9c273a6b71443717245bc133e5061e1f0e103aeb6d232b1d21a239114e148f67896b9b91dc19b7489339e5f9b948a0ccd836935d24225817df1150333ba01fa4069b5aacc93c60267cb703b792f25f341c3d17967dcdc815e72431d5453e0aad2afd40f2906f7cd37ee3b219c8a183ef077549e822db97aa4273f127c7b93ad3eda9d2f26fcdc59e609e96b65b216b8272c28e3f74d714821af7dfc6002c49fa861eb9bc6e6e504f8d084da371b722e6eb699212f23077838d54f588ca44803691c29b678e56aec925ee2a1a649ccf652fd095ef823816dbea92028fdab9ab05adb1552cf902c81a0d01bccc23589f49e51d77160c1aec36f61421bf60ed309874c19b2b0adb68da06807cfd3a284b0ad464e4f351a238f9035ff847ab5ef61f1ee016da7c0b0921f29906ea4272831591913e3d48b3a326ee86069465b222337c49ab67b1276f5b1847d5c692a15fb1aedc692f211a50dad971dc013f4efc997057b782967faafb3935650c342b59bc79c3b70868222edab0d6bff328473e29d5330c2fde60a6260821236f10194232ef8eadabad79c25b01cb4d5e454687e5c56925fb0155c148f21ec3db9fa9bea98396bc1afd024d9692f55ab56c29c6136e02bdd5d1fa4f8bf58dff2f5a0863ef8e1487d7a95a206179843db2fcdb8a5cdc31fbc581a09bafdbf9b283d15fcea0ecda1e895dd4f4dc0dba890a1498cd1bdc6f70a8f7fb4c1b1263000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T665 : Nat := 195562950625
private noncomputable def S665 : Nat := 442225
private noncomputable def exps665 : List (Nat × Nat) := [(5, 4), (7, 4), (19, 4)]
private noncomputable def certs665 : List (Nat × Gap) := [(1,⟨rootShift (F665*1) 0x2de919a9ffb5832cb42840 2623 5, 269689, 294932, 232296, 254039⟩), (19,⟨rootShift (F665*19) 0x2a21626d0fa3f94bc49752 2625 5, 350977, 429001, 344279, 420814⟩), (7,⟨rootShift (F665*7) 0x22b4823927769f1f648f05 2624 5, 56157, 80728, 295963, 425459⟩), (133,⟨rootShift (F665*133) 0x7f63eff189a2aa2bb18f90 2627 5, 46191, 398915, 12125, 104714⟩), (5,⟨rootShift (F665*5) 0x29104add807c7e190b6d1b 2624 5, 142475, 337796, 44881, 106409⟩), (95,⟨rootShift (F665*95) 0x25aebdbb6f99a3137b3869 2626 5, 182438, 416131, 115585, 263643⟩), (35,⟨rootShift (F665*35) 0x3e1517a078fe07b399a57b 2626 5, 46226, 358273, 20963, 162473⟩), (665,⟨rootShift (F665*665) 0x71f100e2594e0044306359 2628 5, 385597, 435838, 10814, 12223⟩)]
private theorem check665 : (certs665.all fun (r,w) => w.check (F665*r) S665) = true := by decide +kernel
private theorem sBound665 : T665 < (S665+1)^2 := by decide +kernel
private theorem matches665 : (certs665.map Prod.fst) = cores (exps665.map Prod.fst) := by decide +kernel
private theorem T_eq_665 : divProd 665 = T665 := by decide +kernel
private theorem fact_665_checked : F665*T665 = factorial 665 := by
  change F665*T665 = factFrom 1 0 (600+65)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_665 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 665) : factorial 665/Q+1 ≠ y^2 := by
  rw [T_eq_665] at hd
  exact exclude exps665 certs665 fact_665_checked (by decide +kernel) (by decide +kernel)
    sBound665 matches665 check665 hQ hd
private noncomputable def F666 : Nat := 0xbe13cd1043fab07ffa8b27001cc2b3483521aaba3d4a5a6c8129c0e21e1105ad04ad8b66d20becf6c6f882510c0f58cb536ff0ac13277305c36bedcc4516772437a8ed7301106021a54afe79b2d88c041fa05134706c8d0c76427567c35674c8a785e003ec4e55914658deb29c57fbfd672f1fa4567530335f0b1f493ee4627c335e95878539b15166658114285b918b8c629c3e2e5df46480187414ae0f54e637978bc35c3219b2be91353c6b137d60cbb57355bdc6283ea5aa62cbb02c455db14e66bdac067e6d69f6e26fb36a6ea6342eb0a2b261c128785caf3e50aab8ff44ecc0b1711ee39a700a0ca5fa4810ae3c8664e1588efaf50661127f97337020f87f3f253592fe45969eaa3a4c331f55797e5adf32527adef36049dbf40d20d61f6e99e5cd3a6a7243ad387154898f297a5045eb9d9e31a5a036eedf73e94d819653ac4ec2022c9af66ebe7f3fb0e5c0826a4c271a0d80c36f8a814005a535f64a7f5a2f26a9218f2e4055f70c39b7e3cc84a93ca5e969aa516b640f48bebd2ce7fbca133978126257d9367d0557f49fff5a92adaec75fc898b998dccea5aae27c372b990a098d7f1202a10b73ce285a202bf6d2ee42c48bc97c4b700239859e8299971c63c7a277039be5aed676ab5be3539c2b3d495c7a782759a6abd125f6dbe629d40b9a32644938cf2d8ce3d5a2e15f409a273daee4ed2a994f38469bffb14461b75d78b0157162a6c15ad62e95ddf911b3ed1b2dd91c0224949de314f3ee7e4d411adc00500985677a9c54b75150149c80742f92f4810ce318f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T666 : Nat := 87266061345623616
private noncomputable def S666 : Nat := 295408296
private noncomputable def exps666 : List (Nat × Nat) := [(2, 6), (3, 12), (37, 6)]
private noncomputable def certs666 : List (Nat × Gap) := [(1,⟨rootShift (F666*1) 0x2523070238fdeb9dab82b6 2618 5, 33382862, 39459163, 219245293, 259152009⟩), (37,⟨rootShift (F666*37) 0x30d790bd189fece73b418d 2621 5, 94952626, 114023177, 222483199, 267167347⟩), (3,⟨rootShift (F666*3) 0x2ae1c5068fd3f631f657c5 2619 5, 49643068, 243219127, 11047715, 54126703⟩), (111,⟨rootShift (F666*111) 0x3865dfa9a244209b0b38f6 2622 5, 196653168, 198701437, 153111733, 154706490⟩), (2,⟨rootShift (F666*2) 0x3484f790f06a83bd5235f1 2619 5, 93748063, 137613212, 176986430, 259799193⟩), (74,⟨rootShift (F666*74) 0x22895b1a7e5ee2efcbf041 2621 5, 131873407, 232601142, 93869141, 165568403⟩), (6,⟨rootShift (F666*6) 0x3ca4e923754ae0f13fa5e2 2620 5, 129896413, 287132417, 17613799, 38934814⟩), (222,⟨rootShift (F666*222) 0x27e11e4e95065cf9076cc2 2622 5, 4761780, 22397969, 58473809, 275043064⟩)]
private theorem check666 : (certs666.all fun (r,w) => w.check (F666*r) S666) = true := by decide +kernel
private theorem sBound666 : T666 < (S666+1)^2 := by decide +kernel
private theorem matches666 : (certs666.map Prod.fst) = cores (exps666.map Prod.fst) := by decide +kernel
private theorem T_eq_666 : divProd 666 = T666 := by decide +kernel
private theorem fact_666_checked : F666*T666 = factorial 666 := by
  change F666*T666 = factFrom 1 0 (600+66)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_666 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 666) : factorial 666/Q+1 ≠ y^2 := by
  rw [T_eq_666] at hd
  exact exclude exps666 certs666 fact_666_checked (by decide +kernel) (by decide +kernel)
    sBound666 matches666 check666 hQ hd
private noncomputable def F667 : Nat := 0x5859c90c244b8b0039ca9bb09a0710c4ae27e8cc2bbecf6b715aa3cbd997cee734b3f4f3d51f9547f4bf3425e0786c59720b4fa578f99898b55181ef618ed995df5cafaec4adaa19f604ff4f3f7b4e863081a689d5591578d3a9669fce75aae3bf78e489bf5c16c1daac3df6215f0f882dcf051971938ee4b695dcfe779317d0d5c51610f976ec79bbdbe0297670eda57ea4943d3c10c50c5edc22b8a2b85ef5838a88ffcf079d5f01131c2757bdb78518dc9007df91593cbca7f4ed5687c99a0e25947671a7716e4ca64f640ed86b870cb33150c5299a82ec80f86b6644883297493cbc6634d7c47ba985c32f91ab2229f52523e16de4d563c12f7a69df216763724da676fe4068fe467b7ac8f73e88cd837e50249a4c792d37f5c5a8945981f4ad75fa7844e23140e6f7ffaf93d777fbfaac326217a824eaa90860dbd22dc08adf80ee779a7961ce1357b350d81474c0889e9291c6c6bb749860f912b15122fd163f71c5528c16f1b4ef8bff4ffb46b976006d72ad334092d6448144a95fc79723a36b9a4df848e89fc6968485c0d580a1ccaf8ca3277ffa64e092fbc8d04409f4e53f3e230dcac5e084c09912a1e6945155a7b8dd455579335fd29261b63c87da71a6d896afc76ed97ea660d9c05d509a3b86b19c29af517356f8b35f674769abf145a705b80474ebb922aecc796bda50448f852d4cb284edbbfdab9dfe4b86c430ecefd6d83e8532246ee499035b229c0afcb8944bd76c73599d1649b3d04f0ed7fdbf73bfa48b9fa132952d2bf31f19ac0a1cd0bd5c9c6b333e31ed6c69f94a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T667 : Nat := 444889
private noncomputable def S667 : Nat := 667
private noncomputable def exps667 : List (Nat × Nat) := [(23, 2), (29, 2)]
private noncomputable def certs667 : List (Nat × Gap) := [(1,⟨rootShift (F667*1) 0x6cf11f9e4ecfb159f83633 2642 5, 1, 352, 1, 351⟩), (29,⟨rootShift (F667*29) 0x50eb8558cacbb61c608b80 2644 5, 39, 40, 625, 641⟩), (23,⟨rootShift (F667*23) 0x5add2311acf52e0ac25c4d 2644 5, 189, 233, 494, 609⟩), (667,⟨rootShift (F667*667) 0x437df0550dc664485de7e7 2646 5, 379, 615, 53, 86⟩)]
private theorem check667 : (certs667.all fun (r,w) => w.check (F667*r) S667) = true := by decide +kernel
private theorem sBound667 : T667 < (S667+1)^2 := by decide +kernel
private theorem matches667 : (certs667.map Prod.fst) = cores (exps667.map Prod.fst) := by decide +kernel
private theorem T_eq_667 : divProd 667 = T667 := by decide +kernel
private theorem fact_667_checked : F667*T667 = factorial 667 := by
  change F667*T667 = factFrom 1 0 (600+67)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_667 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 667) : factorial 667/Q+1 ≠ y^2 := by
  rw [T_eq_667] at hd
  exact exclude exps667 certs667 fact_667_checked (by decide +kernel) (by decide +kernel)
    sBound667 matches667 check667 hQ hd
private noncomputable def F668 : Nat := 0x58161e3c5a2624b01c3eb51fdc227a49bde00feb89342ab80e7eecf2a97f0794969696b78a8b475ff4329ac44cf291b5ec35b474781d9b8e23f5a4d8808fec87f0bd0d5577beb9b6d1461ccfdf8757cf52620ff94d163f6bf6226f0058e7022d17ffdd5c2aa732870b6620514caa4c9175ab4642c3a3a75914e1a48edadb3deb0a65c17e92bef71942b806bbfc7b0ee86a324a587d90f13073c015c39d0f95507cee797a162b25adfeaba50302b7833d4fb47476b51fa2fcda119c257c8aed8a673d9df08651d1a816a0f9097e735050b36bb78ef6346ff8d9649a99482ae9c0dc361bbad53001bbfdc70ad8f14310f4f4e327be8fa740adb93049dc3222e51086261c414aac09a9fd4edcb2be45eb382f21687d5484dfbe0f5ee3d0e368770c12bce82abc6465783a65dc2e75aae6fa066ebfa95259f65a454d9f1ac89f0c23c1c3360f69ffb09f92e68d97bef16b7dfcfbcbb6e22c86b40f3d5cde6c8c4a793f593ab6ddc2887ee21de0d7e3ba829553dd486c2a767d28f1626ff5bea7ce0ec511b6d8f5f5589fe389308389b384900e5bcab8520889000a32f9fdf33d3690a359de94200328fdf0ac00314001ef6e90823631d342ce54de00364cc145e914f24f3141686a8e6e7d786a37058af9b39184bb759871eab77a50c793910f9d1a9fc757bc627bfe7c278f359d2412fdcbfc784675225cd6e01bcc01f49b202245bef21e6c474b94badab46d7be1f069854df3fde17ab771f30d8d415b769fe1623860d1e431eaa2b3e1d52a1d42915f871bdb1b5fde86f44d58db7cf747adb89eaed5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T668 : Nat := 298077632
private noncomputable def S668 : Nat := 17264
private noncomputable def exps668 : List (Nat × Nat) := [(2, 6), (167, 3)]
private noncomputable def certs668 : List (Nat × Gap) := [(1,⟨rootShift (F668*1) 0x6d1aefb0958cd676819a74 2642 5, 93, 2399, 602, 15529⟩), (167,⟨rootShift (F668*167) 0x438ae2cbfb0fc825c02c97 2645 5, 358, 8973, 467, 11705⟩), (2,⟨rootShift (F668*2) 0x4d26278a50df434d285d8e 2642 5, 1058, 14979, 1039, 14710⟩), (334,⟨rootShift (F668*334) 0x5f8501609f234c8620fcab 2646 5, 7174, 13671, 6517, 12419⟩)]
private theorem check668 : (certs668.all fun (r,w) => w.check (F668*r) S668) = true := by decide +kernel
private theorem sBound668 : T668 < (S668+1)^2 := by decide +kernel
private theorem matches668 : (certs668.map Prod.fst) = cores (exps668.map Prod.fst) := by decide +kernel
private theorem T_eq_668 : divProd 668 = T668 := by decide +kernel
private theorem fact_668_checked : F668*T668 = factorial 668 := by
  change F668*T668 = factFrom 1 0 (600+68)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_668 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 668) : factorial 668/Q+1 ≠ y^2 := by
  rw [T_eq_668] at hd
  exact exclude exps668 certs668 fact_668_checked (by decide +kernel) (by decide +kernel)
    sBound668 matches668 check668 hQ hd
theorem band_659_669 {n Q y : Nat} (lo : 659 ≤ n) (hi : n < 669) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn659 : n=659
  · subst n; exact exclude_659 hQ hd
  by_cases hn660 : n=660
  · subst n; exact exclude_660 hQ hd
  by_cases hn661 : n=661
  · subst n; exact exclude_661 hQ hd
  by_cases hn662 : n=662
  · subst n; exact exclude_662 hQ hd
  by_cases hn663 : n=663
  · subst n; exact exclude_663 hQ hd
  by_cases hn664 : n=664
  · subst n; exact exclude_664 hQ hd
  by_cases hn665 : n=665
  · subst n; exact exclude_665 hQ hd
  by_cases hn666 : n=666
  · subst n; exact exclude_666 hQ hd
  by_cases hn667 : n=667
  · subst n; exact exclude_667 hQ hd
  by_cases hn668 : n=668
  · subst n; exact exclude_668 hQ hd
  omega

private noncomputable def F669 : Nat := 0x256de977c514544d42103ae0c0fc984c805080b56967fb15f3a22f14bf603b9f93b91cef2fd27aece7ca390395d0a3dba40104c3a6f1660a1f1f13e8af2e40b6a702deaafb68c9e3b397557f9f8d43862c5c28c765f75a1f46e1e833d5f30fc1acc2c3fbc38d359e643bd6f82bc892f738a00dfdac41651e32c1c9d46a708c7059fe546c64868ba7e664192301d7df2b115b5a58724c9b5a11d059c99c169eb647496fead1798f9e1517f39149b5571f380e8fbd4de4269971535389734cb15867ddd60605991ee68b42993f876483c9a58062e4cd6ec0c1f5dbb9fe4dec4b48ad1e54549e6841020431a92249b30e24b14a732281646f988af8c00fd747463540b198f83a578d6d704cdc35d5fe5c3c09b36a7e1684ffabfe660caf2e20d6004d69958f46bddaef0369eef953d6f840e59d0ec25d00d646c05065489564ed4bfc832913378a8ba7194f2e846ee6b9c4fd82cbaf67ea0cdea1ac24e5a7b97154e50436d3aaaf35108767cbd704abc9b479460fc34f3d7cad26bbb29f8d959da942d2ba5212fd4ec6208c118695c55d66aab5ef03e857e1ac7deb111505cab79c56af063079bd2694fa22cfae4d65341875a5a2f954a2a626682341d8e008bf0a0971bbda628ce105bb7b8c4cd02f0a98ab531f19c2909e4a27d9a672d9fa2217fcaf6ff6aa2ab556d24bcbc5b2a3a95dc3aecbfcf2863b25af449c3853b4a3ba642f2a8918df695ce4180b399de7328b7c953746822f672a4de112a00934fd7dfb8825e3b9bafdfacd289503c377cfb51252e06ef1057028d21b62d71c296e0953547db38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T669 : Nat := 447561
private noncomputable def S669 : Nat := 669
private noncomputable def exps669 : List (Nat × Nat) := [(3, 2), (223, 2)]
private noncomputable def certs669 : List (Nat × Gap) := [(1,⟨rootShift (F669*1) 0x53b0292d7aa0ea018b6db9 2651 5, 267, 494, 287, 531⟩), (223,⟨rootShift (F669*223) 0x59aaafd1e75ef22e42dac5 2655 5, 97, 141, 377, 548⟩), (3,⟨rootShift (F669*3) 0x60a27d75199d746010e9f4 2652 5, 184, 551, 183, 548⟩), (669,⟨rootShift (F669*669) 0x6789ca092b0443acd6e0b7 2656 5, 193, 637, 10, 33⟩)]
private theorem check669 : (certs669.all fun (r,w) => w.check (F669*r) S669) = true := by decide +kernel
private theorem sBound669 : T669 < (S669+1)^2 := by decide +kernel
private theorem matches669 : (certs669.map Prod.fst) = cores (exps669.map Prod.fst) := by decide +kernel
private theorem T_eq_669 : divProd 669 = T669 := by decide +kernel
private theorem fact_669_checked : F669*T669 = factorial 669 := by
  change F669*T669 = factFrom 1 0 (600+69)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_669 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 669) : factorial 669/Q+1 ≠ y^2 := by
  rw [T_eq_669] at hd
  exact exclude exps669 certs669 fact_669_checked (by decide +kernel) (by decide +kernel)
    sBound669 matches669 check669 hQ hd
private noncomputable def F670 : Nat := 0xe423a5203802c31f0db6e00d738f0ac822a22a5e8a31a8b1c622bf83d352e881ac17528923ef0914a6da0885490fc5864901dc6028e7111f7a794032c3227214353bb4bf7d47ab08babfd4f52ca7f44922f6010eb6155e2c2109a529834b3d95c1dff1ee9ca6cd175d87714d3d33bae2f4c542bca54675ca6136c9f5d2cde5b2e69f9046eb2c4f33768964c2cbd4da5ee4802cdf8091c9b8929fe77fe1670828c028d3cbee933f1a49bd8333cfb9c19b460069b75afb2f1df3b3017d5d80fa7e45c01f4ecdef4296145f5a544a67ce9d701a68e0f337d97c21564499d9a62393ddc0b67adcefa20af7eedad8b99f1944d1394e1c330cc0a98906b9935873f0b41487338d339b20c1d5a8a70ff2df8db6302fca812ab84911b18b3ead1554f261c1da456ff25e0a5259057ef76266bda9f8e09e52b14ccebf39b10239c0d18c8f7a8f51dffa338d8162401b86fe8a82711d31972cb28d01579ff7a0ed72ff16a4d80f66e59cc323d1ab58af023651482222fe42e0b0c09b983fad159859f6ea44dc571c08a6c5b713274e7ee31ff7ce3ace4587328107832a88f81ce1480e51ed7eb37c525f2bdaf9aaefd18c714607ca7f105e23a7db5d690f233b0284dfae40b5a29a8f82dbe994c88ac66d8e5f5a4435eb589ca9684f4e6c8fa9219f2db9b1216c65bcb7ee4e091b7ea64ae7608d91a78bb8a551eb238409053d7f5b3f5c1bc84049fff5a22c774f1ca6cca161207b9ecc3ed873dceb54d3e6731c563352920eb2230d08ed0419dcac8fcc94c660646a2893a24d036bf48e329168b1484486548391000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T670 : Nat := 201511210000
private noncomputable def S670 : Nat := 448900
private noncomputable def exps670 : List (Nat × Nat) := [(2, 4), (5, 4), (67, 4)]
private noncomputable def certs670 : List (Nat × Gap) := [(1,⟨rootShift (F670*1) 0x43cb9ca0e58bcad0b8d863 2646 5, 105480, 110833, 328657, 345336⟩), (67,⟨rootShift (F670*67) 0x42429a877e4db859ed7337 2649 5, 283889, 414526, 216077, 315509⟩), (5,⟨rootShift (F670*5) 0x7946a98ad308be16cab984 2648 5, 102489, 188090, 243290, 446491⟩), (335,⟨rootShift (F670*335) 0x7687a0b9b3bb32130e8a99 2651 5, 291877, 338259, 202348, 234503⟩), (2,⟨rootShift (F670*2) 0x5fe08aa87c70961e25f829 2647 5, 207909, 407951, 32480, 63731⟩), (134,⟨rootShift (F670*134) 0x5db4be7dc6155508edf546 2650 5, 56913, 108587, 224393, 428130⟩), (10,⟨rootShift (F670*10) 0x55c14e307fc21d4fc79308 2648 5, 192386, 338065, 124369, 218544⟩), (670,⟨rootShift (F670*670) 0x53d02f5c9d40576a0368ea 2651 5, 118011, 205057, 188749, 327972⟩)]
private theorem check670 : (certs670.all fun (r,w) => w.check (F670*r) S670) = true := by decide +kernel
private theorem sBound670 : T670 < (S670+1)^2 := by decide +kernel
private theorem matches670 : (certs670.map Prod.fst) = cores (exps670.map Prod.fst) := by decide +kernel
private theorem T_eq_670 : divProd 670 = T670 := by decide +kernel
private theorem fact_670_checked : F670*T670 = factorial 670 := by
  change F670*T670 = factFrom 1 0 (600+70)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_670 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 670) : factorial 670/Q+1 ≠ y^2 := by
  rw [T_eq_670] at hd
  exact exclude exps670 certs670 fact_670_checked (by decide +kernel) (by decide +kernel)
    sBound670 matches670 check670 hQ hd
private noncomputable def F671 : Nat := 0xff3ba4e4f702b5bb24eeec5033616411db97ab8e7075a3c6ce47766a393185d2b18b446d63b0f2ddf59f54430e5770c4f88a178b66ac889ce89f35ba79536a9522b2d9e7407911602d56f1842fcfc95bb5730650551d2fb63a6b7beeb58575606f9a94529ded2f01e64d84f749192202336f2040a2d3cdaba4fa952c8ab0ef988bb9901732618dcbd7903129ef94bde12367133b1aff5a5295eda4fefc4c6ebb15cfb4f45c02fc798036fc9aae13243a751e24077fa077a98f66c4f505068704d91aeac6014268dc64e04f96d6f960dc787fd42b9bea9ed8b7c7adf4b707e612beaf289b84ef499a2a3b8baf974c057e9d7d8cdada3dd8f455b5e406dc8f4c1dc19526299a4b0637b365687d36f9d7f752b8cb8a17e6713dba7dfa3241630b303c05f200306c2776a221a98bd44b186578acbe5d01b996acc4387d22107a60b2b8d5ae713f0358b488037bc44a3d08cc59fd3d758134e2e6d7aae5f820c5751817ac14891323a2257e172ae8ed18a0b947422f8f451f00a675913cabb051a8d97d02856b469132727b2a0c0e90f1d15f3f8134b1511ceb3cddcf03be9e452fc55f2599986e1548c44952b70393c40675a7650a8d296596a489a6935ceca42c0fd860c76fb5b6a588eb185af876d33d3bf884b8bb6bf6b6a74da9db0f7da5f6bfb33a9b5bdf11972b121089ab144f5a71e4641887906ab9fa2916599c3daefee76166b440612bca3d34f87cdb39cce4433cd7780c865b7be69db693377087e35d0a0ad2abdfccc8cffa5d765a2e6435ea423e1d48b3b49e413a02e48a82b276d2ea253d5a470f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T671 : Nat := 450241
private noncomputable def S671 : Nat := 671
private noncomputable def exps671 : List (Nat × Nat) := [(11, 2), (61, 2)]
private noncomputable def certs671 : List (Nat × Gap) := [(1,⟨rootShift (F671*1) 0x80313316097a6a31774e75 2660 5, 361, 661, 71, 130⟩), (61,⟨rootShift (F671*61) 0x834e7ea5875a7395f75fca 2663 5, 379, 512, 436, 589⟩), (11,⟨rootShift (F671*11) 0x9a9b08277b16640723e804 2662 5, 248, 647, 23, 60⟩), (671,⟨rootShift (F671*671) 0x9e5c9b225ec774b6291f8a 2665 5, 14, 181, 41, 530⟩)]
private theorem check671 : (certs671.all fun (r,w) => w.check (F671*r) S671) = true := by decide +kernel
private theorem sBound671 : T671 < (S671+1)^2 := by decide +kernel
private theorem matches671 : (certs671.map Prod.fst) = cores (exps671.map Prod.fst) := by decide +kernel
private theorem T_eq_671 : divProd 671 = T671 := by decide +kernel
private theorem fact_671_checked : F671*T671 = factorial 671 := by
  change F671*T671 = factFrom 1 0 (600+71)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_671 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 671) : factorial 671/Q+1 ≠ y^2 := by
  rw [T_eq_671] at hd
  exact exclude exps671 certs671 fact_671_checked (by decide +kernel) (by decide +kernel)
    sBound671 matches671 check671 hQ hd
private noncomputable def F672 : Nat := 0xb021eac9b1ab2b6635dddf0a612e1be0515ffd915331ae4673550cf2f1208d8cbf4985c5b1749caaa6912984a8231872427a06f954ef13a97a786be7ee3091f240a9d25c7517e8e0a9f083b3cf2c9a41780965956f9378d5dbf448ba8f1a9ab41d7f25bc29f79964723e6d1fcff4b426471f8772655e1a7587d616bc270df6b95af866f4ead056f811c0acbc726dad8d6c839d89ab6e14000c05c89a8f68c9bcb516f595883be3d963afab791b49bf9683b17ec25914a6b40d4a682def43e57a1bd6c00760a8935724e26972c2ca7171201117040ac9e27dd9f16de144b3991fa876651601554f7ffa0d01c747e26c1abc71e2ebff8497b36faa108f7604a5be8a136c61358312a5623e8a738bf2cc826b16ed4b6bb7b3a8addc2566abeaaa052e499fdd2533c5025712db88c5c404d7c9b2861e546ae15e5e6e39f666271dcda8595154fd09e7b18cf12990334f28e204675e02288cabf4999b5e798b45543b891df098e790deadf27c9bffd7cfd22ca7b351677ea5e3d9ac7d4aa3bc08a59b4230a403bfd7df0b1bf317669448f032f2b3386928b64d151821a54f81957ca72305167a6fab3d67e385a7d8e5ba7d9afdfd4fa5710a7b4f289536702f9512ca4a8933050a6e39e7433a53fd84ce46c5a13d5521798417f22428016e0a9effb21ab9a23e694ca2e54ab60244ce115d25df074ead4c69d5321ef1b565c9756db7c3978abf3e2febb1c27fd0ff8743cb8a1f4771a1c597d242cb572e25da88ebbc7b8ec129c9a26941ffd8cb1e1c808f884c56c815533a10eee43e7610b7ef52101ef9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T672 : Nat := 8480691722056324948490652657647616
private noncomputable def S672 : Nat := 92090671199944704
private noncomputable def exps672 : List (Nat × Nat) := [(2, 60), (3, 12), (7, 12)]
private noncomputable def certs672 : List (Nat × Gap) := [(1,⟨rootShift (F672*1) 0x269435077cb16db05bb976 2618 5, 20678291342050358, 87514546376243341, 12309168423701921, 52094792217113570⟩), (7,⟨rootShift (F672*7) 0x3a536bf5998f03c6baefad 2620 5, 27461539044462643, 89104943624348208, 25843126026648463, 83853650152421621⟩), (3,⟨rootShift (F672*3) 0x2c8c0fcc193a88e3540268 2619 5, 15397283202662849, 40210751884028374, 20850533596452536, 54452179781401487⟩), (21,⟨rootShift (F672*21) 0x21aca90c852c28365f7d83 2620 5, 67199059662589287, 78884686672661219, 30938951119497869, 36319101447205130⟩), (2,⟨rootShift (F672*2) 0x368f10eb459778db8af079 2619 5, 18473310091806566, 87257743289463755, 1031562681786221, 4872534008629869⟩), (14,⟨rootShift (F672*14) 0x293e1c0b5c6ef5d828443f 2620 5, 10815901135758083, 78818938040805106, 2505848883323516, 18260923929983165⟩), (6,⟨rootShift (F672*6) 0x3effc75b16cf2f3ed41495 2620 5, 4378145634734662, 60401412678276497, 2618143492200373, 36120215889739990⟩), (42,⟨rootShift (F672*42) 0x2f9f746c722a1cce4b1bc6 2621 5, 27488355835531164, 90177931149405271, 8747340328259311, 28696407256288770⟩)]
private theorem check672 : (certs672.all fun (r,w) => w.check (F672*r) S672) = true := by decide +kernel
private theorem sBound672 : T672 < (S672+1)^2 := by decide +kernel
private theorem matches672 : (certs672.map Prod.fst) = cores (exps672.map Prod.fst) := by decide +kernel
private theorem T_eq_672 : divProd 672 = T672 := by decide +kernel
private theorem fact_672_checked : F672*T672 = factorial 672 := by
  change F672*T672 = factFrom 1 0 (600+72)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_672 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 672) : factorial 672/Q+1 ≠ y^2 := by
  rw [T_eq_672] at hd
  exact exclude exps672 certs672 fact_672_checked (by decide +kernel) (by decide +kernel)
    sBound672 matches672 check672 hQ hd
private noncomputable def F673 : Nat := 0x11fae5861b9b536f302d81e1b3246b8941930b82d1cc7fecdb3c46b0040a74e6b9400fd7fb2fcd681141f0169fe7fafdde3711a834fd56b8d459d9d5dae6b8cc40aca154b3dcbc61907c44c0594f180197ca3d30d2f90650b4b59a694371f380dd8dc89e82105718a2a56849cdecd2d72a1a467c705b19c826c60776f8245efb7341feca48ef581f218599fbf9ff244792729b01c623c2e30857d993741da4d9d59a6bfd6165b96c1c1df292daf90c4bf258e51ac0393cd8049db139ad57bc7c7198961e81ad4e1dcfac97a51dd9971213997a41e25fa90a1dbe857295b4cc5aa417b096a52f5a7014d184b85ed4f46ede892d6370fe36894bf296b35514785e6f67ba9779182ce30dc317abdf139132069c40c409607ed63f584f9b70afe4cc91c254f568f481746b604aeaeb8579b32450e3e16b4da7c6c6a9cd1bfc7213e2cd5316f0304382e747bf1a7735749525634097566baf8aec804a4a7b97f4eb4b4ce787141a1988178e1e26c95b9b31ea20f7f2fc2f4228c773513c42f89de9d6194da237acd3be6739a38332edafa6b186b32169ae485533567cbbee8f30a5a68ecee0764d99af0857763367e52b622d40a7db0e4a239811f5c3b66a32b88e3dac549e29a3a85531133bff8af16ff287dfdcf12eb49e5a22339815b3e2a3c3824d9938c9ea100eabf371803da3228e852eed73f9c4c5d8113488d933b44bc1dbeea7b143a7ff8c6d2bf1ff48f6ef8776da48916735bac304877ec2c7b8b75ca4b5bcc698ceeff08b8fff03226c7bfcfdf5c8568a8f0170c713fc51133d601b75e4ed716ba9ab36854f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T673 : Nat := 673
private noncomputable def S673 : Nat := 25
private noncomputable def exps673 : List (Nat × Nat) := [(673, 1)]
private noncomputable def certs673 : List (Nat × Gap) := [(1,⟨rootShift (F673*1) 0xf17e2d626453e1594324bd 2675 5, 0, 1, 1, 25⟩), (673,⟨rootShift (F673*673) 0x94f11decca982ad997b0a1 2679 5, 6, 23, 5, 19⟩)]
private theorem check673 : (certs673.all fun (r,w) => w.check (F673*r) S673) = true := by decide +kernel
private theorem sBound673 : T673 < (S673+1)^2 := by decide +kernel
private theorem matches673 : (certs673.map Prod.fst) = cores (exps673.map Prod.fst) := by decide +kernel
private theorem T_eq_673 : divProd 673 = T673 := by decide +kernel
private theorem fact_673_checked : F673*T673 = factorial 673 := by
  change F673*T673 = factFrom 1 0 (600+73)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_673 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 673) : factorial 673/Q+1 ≠ y^2 := by
  rw [T_eq_673] at hd
  exact exclude exps673 certs673 fact_673_checked (by decide +kernel) (by decide +kernel)
    sBound673 matches673 check673 hQ hd
private noncomputable def F674 : Nat := 0x11f4113e1f5d2f3a3a5c89aa4a6ce97a3d4c8f4acaa6980b4542a4c74db8664b69f8f0acbda9a77fd77fc04121916aaab0afc54961badfb58445f784a2be1e50e32465d6db18ccd053e11de853196be9482e977f5ff418eacb3b07f35ccb0a4fad5e1876c57aaa872081756d65ed9c97cb76e9b477c91d2977ff77e185d3cb786b1c4b8418f81ad6eb2858ce6764ef6e352c8c57fdadf6a220427314c10c20cee04d16bfda6a82d528fd3d09e6cd60fa8d55b97702070428fabbd815822a68440ba29d7e2d2a026a7db450037281874615d970949674075d483d7a9d55ac8dc293e584a59d57ec88fbb823ab2ed566045ac98b231a9b1507f418973c8fd37d81ff927eaecc1884f063f61437c54c21b13123ff571ddf97b78b3722ab8aba448df99d33688301d1067a68e2bc3bb1b76e20d7fc9c5641018b9bd416decb12f3f38ebaa860426c6e9422cc1d15cc2a58273b394759b5f8967e007acc4579b9aeeee456da0f226ac68f8b3f87f6a341b4e10ba64ca4738e67c4e027b6daccf2c25e23241e2db795e60085234517e2b2cf164ba0a21f756e352b4910adfabd50dc1965935150e7b1626dbde24652175884984b9318a44c4ed746594b04c4702d44582b50b1adc16bb0fb728a8847822bcb0c9c4d6be30d3a9a91d18601eb73c676dfed023486c41cf28b07f8edd1ad25ec812fff5509bafc3eadaa94ccb9b46882e69eeb0d4c4ab14e4e9fb9cde8c2e9db34351deb95c65cab2dec53a724dc8678fe1a801a9f6b1dec029e987637434d774c9615250936acbcf45c80800d838d29da5f45359ec76c49cf8eb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T674 : Nat := 454276
private noncomputable def S674 : Nat := 674
private noncomputable def exps674 : List (Nat × Nat) := [(2, 2), (337, 2)]
private noncomputable def certs674 : List (Nat × Gap) := [(1,⟨rootShift (F674*1) 0xf1ac172ce28a5b897431b8 2675 5, 143, 593, 109, 452⟩), (337,⟨rootShift (F674*337) 0xd2a2b6d7ff82c9ab8a3ba2 2679 5, 338, 489, 291, 421⟩), (2,⟨rootShift (F674*2) 0xaae358aa8409ea86ff4a87 2675 5, 379, 492, 161, 209⟩), (674,⟨rootShift (F674*674) 0x94f11decca982ad997b0a1 2679 5, 65, 248, 157, 599⟩)]
private theorem check674 : (certs674.all fun (r,w) => w.check (F674*r) S674) = true := by decide +kernel
private theorem sBound674 : T674 < (S674+1)^2 := by decide +kernel
private theorem matches674 : (certs674.map Prod.fst) = cores (exps674.map Prod.fst) := by decide +kernel
private theorem T_eq_674 : divProd 674 = T674 := by decide +kernel
private theorem fact_674_checked : F674*T674 = factorial 674 := by
  change F674*T674 = factFrom 1 0 (600+74)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_674 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 674) : factorial 674/Q+1 ≠ y^2 := by
  rw [T_eq_674] at hd
  exact exclude exps674 certs674 fact_674_checked (by decide +kernel) (by decide +kernel)
    sBound674 matches674 check674 hQ hd
private noncomputable def F675 : Nat := 0xf9fb2aacec377291b48cf3ed6c10b62e56c44f8fe53bf266b035b3aebbbb6c99d923f6bfbb310f9ef71f4abddac18ef20fa83fbd99ec2f80901d0ff76ba81ce11784c23f0620ba299d536f3a84ad680fff157ef2d00bbec5f7e1cc6a31e679d18e5c2b438efbf01c5205418fa66392e86600da5c713f22fa5169d1d7d5080a6e4e372922c864be9fbcda6f87fda3e1a3c6c10effae99674c847a79fb7e037b212c886b8195101534075239577599cb7dd703a373ab850c6fa248225c3b75d54716dba650d2d090039f5ef61d53a791c389cd993f3ba05e92b398b0cc5d2c957564f0adbac13a42e3eb1b4e5491979a27d95415e8adbb8dd8a8942b419cedd26e785cda74ae4627400fa3cd105dca9980ee7309a791eb9c565e1a6055d389e06762ef646ec8977afcbcb40603419d2a72e006295bf2079465258b9b24c3cdf32b10727d67dfbd182d2cdf9046f531aad6e9fa1d14939ec6b3333dd5647e9e8e041aaa25bf0a2909414166e10d110710e342e06a839f5951817ac98d7ed0eb1b4ad66114a75008acad6c7b39a3628d02111bd42638dcc996aaadb19d6db6396070259606ad5f6e5f8e58b4e890b511a13706491285ca07a9acb89cc7bc3c65f36809ca55181492023bf1f7f08cf5b45206ee003f322470c84f0f69d7e9188e543d2ccbd8bffbd0f1698f3d0682148a3c7701c53d339079effb95048d324d74c5a991abf128ac9eb42875d584aee7816a539748788fdca00b4d362b90ad3d41265c90ce3f9c94fa7f73816dfd68302c2553adeb9c0f38f81f9c04a00d99d179fcbe624c1537da400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T675 : Nat := 94585080322265625
private noncomputable def S675 : Nat := 307546875
private noncomputable def exps675 : List (Nat × Nat) := [(3, 18), (5, 12)]
private noncomputable def certs675 : List (Nat × Gap) := [(1,⟨rootShift (F675*1) 0x8188230241d1f63d1542b8 2660 5, 57914805, 63036208, 244838647, 266489715⟩), (5,⟨rootShift (F675*5) 0xe7b6a7eb98907a51fab294 2662 5, 100855592, 126853069, 206130717, 259264891⟩), (3,⟨rootShift (F675*3) 0x9592071b630383b8cd21c5 2661 5, 12019338, 164950933, 11974165, 164330988⟩), (15,⟨rootShift (F675*15) 0x85c7a4586b01cafdbc5efe 2662 5, 20559959, 24746195, 246067741, 296169866⟩)]
private theorem check675 : (certs675.all fun (r,w) => w.check (F675*r) S675) = true := by decide +kernel
private theorem sBound675 : T675 < (S675+1)^2 := by decide +kernel
private theorem matches675 : (certs675.map Prod.fst) = cores (exps675.map Prod.fst) := by decide +kernel
private theorem T_eq_675 : divProd 675 = T675 := by decide +kernel
private theorem fact_675_checked : F675*T675 = factorial 675 := by
  change F675*T675 = factFrom 1 0 (600+75)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_675 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 675) : factorial 675/Q+1 ≠ y^2 := by
  rw [T_eq_675] at hd
  exact exclude exps675 certs675 fact_675_checked (by decide +kernel) (by decide +kernel)
    sBound675 matches675 check675 hQ hd
private noncomputable def F676 : Nat := 0xaf77a97a5142cf1f4cf7378f7472523fa1c8faa2715619812d616391224f46d4f15277789bc6d7f5a322df7e4b6e39fd568364f4c98d79db53895639e8480836a257fdc45b5c1727513aa99e40ae9791f8276f046f4942f4204efb83d8e54da25d1c80840484604452aaef77b834915b7a65d94abfef05c40866240d7f5132eb0c7b226653b022043922c834b1bee347d1646559ba62f0170403ad12161d557bf9d5ef228e0354bf73cc32921d9fbfccb32e1b5f29ced8316867ea879b483f2b6b0be59fbdfe1dacd84f2ca429174a70922cff5e103a9cc7e63c0fb1abe1c5bdf53c83f0949c61ea29914c003deab326adcd3f966b650242e72e55bf55c4a1e341dcf9f0d4ca4fa2defa8f61ad011d1f2aefbfbe8ba525d9275572bffef01ce1913a753903ae83a9b899d2cfd29e17d8d9cd7db05c61576301378d4e5154ffc635b4cd7c6fed091a384f57fb6809df73214f9833617c5d7d3cb59d3d3d4d80b2b77a88068e83cf6985264140eabd6c24e261e5d1bb7332ffb0bbf50b6c7b08d1666a21461c48f11d0541a49ff5e433dab34ee95dc114dae7e136c63212cd89c4e96f77e2daca6130bc58197288b4053b63a04c8c6448bc127d817fc8714caabea9079a32ed157cb9fcc14174cae682ad619d3ae0a25a9daac6500631ead2a92b226983f0febfa7fd968acf39abdfef68ab9028851f1d9b451de531c8ac9fa05888c05bfdba262cc05087cb60d5f10d2c4c75a698c3016b6ce857cddd3a6959ee6f50a1e7ee1737c76e8e9e7327557a51dd5e46bdf99482ffb33438d9bf61558e55a95975c90c471a568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T676 : Nat := 5429503678976
private noncomputable def S676 : Nat := 2330129
private noncomputable def exps676 : List (Nat × Nat) := [(2, 9), (13, 9)]
private noncomputable def certs676 : List (Nat × Gap) := [(1,⟨rootShift (F676*1) 0x9a9b9fa75d173bb539aa23 2672 5, 631808, 701475, 1837963, 2040628⟩), (13,⟨rootShift (F676*13) 0xab85a666e5d79ba7df8e15 2674 5, 33953, 47464, 1656829, 2316135⟩), (2,⟨rootShift (F676*2) 0xdaa60a61dfc676773e7c1c 2673 5, 861651, 1859302, 824581, 1779311⟩), (26,⟨rootShift (F676*26) 0xf2919f601435b661ae19d1 2675 5, 548997, 1173734, 566444, 1211035⟩)]
private theorem check676 : (certs676.all fun (r,w) => w.check (F676*r) S676) = true := by decide +kernel
private theorem sBound676 : T676 < (S676+1)^2 := by decide +kernel
private theorem matches676 : (certs676.map Prod.fst) = cores (exps676.map Prod.fst) := by decide +kernel
private theorem T_eq_676 : divProd 676 = T676 := by decide +kernel
private theorem fact_676_checked : F676*T676 = factorial 676 := by
  change F676*T676 = factFrom 1 0 (600+76)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_676 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 676) : factorial 676/Q+1 ≠ y^2 := by
  rw [T_eq_676] at hd
  exact exclude exps676 certs676 fact_676_checked (by decide +kernel) (by decide +kernel)
    sBound676 matches676 check676 hQ hd
private noncomputable def F677 : Nat := 0x36279fffda3d6b69635271b003d191318711169821695ed515d40fcc1bb2611adbbf06df80d95512e1b515d0a2f3db88b646da1a317ee989c6d3350f5dde53ac88872dcf44583da8d692d31f81f194bcbb862bc7a28b389295819e048f5eb99b4c08496414c4388c5e269ef117f5208160c4edf7d0f38665e750971d61f8c9596c566703044fda70c9a5516ade95985fa41a33c4902c7a9bcbcfad2be6b6f90fc9b3159fb17ed2785410c8fd6e08416940e2bb739638fe10a496774ab283a2b7397c6e700ead0145d89975cf8cd2779f86f7a4a6161e08a6fe9ab0682d3d794a639129f99b6b3587ae93c412de63922d2799e807e2bd238d0bf9964278e83e9271906b794092b8a2dee99cf5a0b787473dbae628ec6e66cf0357376fbb21bfc00a63b8976a50dbd0f7781fa8614e41bff0a333fcf57442d1f9af43bbe05029e27571c0502b6fde3111f273b9209e79a6a5bc1ef4d450e20af0f1493b84dfa47d0eb57fcf29e5a8539a1e745e4a2ea4f1ab9d55cc17c3bb0717d8cb1f68b776e5ebb710c48d1d5cc44688a2862875aef987ae56c52bef41fec6a085bda7beb451fb890bfc7665c2bc53767e21fb2988c90b6924eb0efa2b4e583d26a11bad75a570b4cb62b3436d8f85847f9f38b3b6e9614a087c4879be0a1fe6e7f16151edf6d6f41299c4ba3f1944646d453a1296fe84a33bb109064edc4b568cc0edb2cba7ce3e959b558f6bd801ed4efc0e252f1076d6662c06e8c8d7f8eaf0a0e440e4e0d963d83654b578114adef9d9462c8108118695761a16e2121c76502a70aab5fab1154eb17231db25c5fb1f1d5e9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T677 : Nat := 677
private noncomputable def S677 : Nat := 26
private noncomputable def exps677 : List (Nat × Nat) := [(677, 1)]
private noncomputable def certs677 : List (Nat × Gap) := [(1,⟨rootShift (F677*1) 0x1164c868e96b2bd01cf9fd9 2693 5, 20, 23, 7, 8⟩), (677,⟨rootShift (F677*677) 0x15644c9212417af34ee4854 2698 5, 6, 25, 1, 4⟩)]
private theorem check677 : (certs677.all fun (r,w) => w.check (F677*r) S677) = true := by decide +kernel
private theorem sBound677 : T677 < (S677+1)^2 := by decide +kernel
private theorem matches677 : (certs677.map Prod.fst) = cores (exps677.map Prod.fst) := by decide +kernel
private theorem T_eq_677 : divProd 677 = T677 := by decide +kernel
private theorem fact_677_checked : F677*T677 = factorial 677 := by
  change F677*T677 = factFrom 1 0 (600+77)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_677 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 677) : factorial 677/Q+1 ≠ y^2 := by
  rw [T_eq_677] at hd
  exact exclude exps677 certs677 fact_677_checked (by decide +kernel) (by decide +kernel)
    sBound677 matches677 check677 hQ hd
private noncomputable def F678 : Nat := 0x7b59652d9cbccb9e0239dbbe7a36912d0e47bc02cb940f7e1b89c3bd37cc78855aabe63d6590003e4e2fa0e750751b50a4810a3dfd0abe76c3d242d161f82a32b6d36eda9919467b674ec2bde7a5593427fa0e065be33c7da12cf45029f0b0a2c225b4016bf08bd81ba1cab458c05e327dc1956384b7f5d67e9ae647f42a4bf12b4f0c489b40e52019abaa3117f740968e13295d4d0fce36bb21930103df70770b8c3464bec9884ef82bb8ab17c71b82a2ee85208b6c6dde8ac872f7719de8068e4346d85edce77d3bfa9b2539a0424769ce7907f817bfe95379d0612820d76bbed92052989591e2d431a983e34ee1637f9075df9db2a31ba06eed311329629a7623884512a2f050313555e2ceb640134fb5d60bf30327626974d39d25c5d7eda961acdc019f3c28bc3b71e828c669088f03c45b526a0349ebe162b68dd44cda5b94ef993fdf78c7502cbb96c81f4dd2cfa53fd496655fa8b803873f9caacf188089a8ddb61049b86d46002f3d9072007beea5a647b75bdfd16111f40e03a8c45afb00ab170c0cca080094aeed09809f2d1b3f64fded4688ef47a50df77eabef970ae9590d6dcdf92785d40ceb7eafec1aa7949fd9adff93002393e00422048f4b4b1fcdeeffcae71e4aceb8640838a06d17b71f3d84c4c515cd4faf03f2dc68a569a6a7d398980140eae9439e8961f4712a62b849890ace5eda63fbeac7c124df5bb45783dc5b581bdf1a844d58b0288e71856f84fb6ed21ff5ac66c48e611ab11e50034b760269b71285e42e2405a326a9409250009365255ae6ccf139e340023ee3c50757392323da04e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T678 : Nat := 211309379856
private noncomputable def S678 : Nat := 459684
private noncomputable def exps678 : List (Nat × Nat) := [(2, 4), (3, 4), (113, 4)]
private noncomputable def certs678 : List (Nat × Gap) := [(1,⟨rootShift (F678*1) 0xb8667e8543437ba4bdfe7a 2684 5, 31345, 69474, 201594, 446819⟩), (113,⟨rootShift (F678*113) 0x8ac681e446fe58d0de7cef 2687 5, 408359, 433232, 117387, 124537⟩), (3,⟨rootShift (F678*3) 0xd4ed5d423bf0a5c1c4c0fd 2685 5, 52583, 448592, 2201, 18777⟩), (339,⟨rootShift (F678*339) 0xa03e7a2a64bbb418760c57 2688 5, 12927, 106486, 54685, 450467⟩), (2,⟨rootShift (F678*2) 0x8264083ced235937926f38 2684 5, 153965, 297324, 110284, 212971⟩), (226,⟨rootShift (F678*226) 0xc442118e101c47373453de 2688 5, 4595, 5156, 407366, 457101⟩), (6,⟨rootShift (F678*6) 0x968ff0edd40d61330e696a 2685 5, 42961, 50605, 384148, 452499⟩), (678,⟨rootShift (F678*678) 0xe29e8b2b7165ae818bc4e4 2689 5, 348787, 428987, 83835, 103112⟩)]
private theorem check678 : (certs678.all fun (r,w) => w.check (F678*r) S678) = true := by decide +kernel
private theorem sBound678 : T678 < (S678+1)^2 := by decide +kernel
private theorem matches678 : (certs678.map Prod.fst) = cores (exps678.map Prod.fst) := by decide +kernel
private theorem T_eq_678 : divProd 678 = T678 := by decide +kernel
private theorem fact_678_checked : F678*T678 = factorial 678 := by
  change F678*T678 = factFrom 1 0 (600+78)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_678 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 678) : factorial 678/Q+1 ≠ y^2 := by
  rw [T_eq_678] at hd
  exact exclude exps678 certs678 fact_678_checked (by decide +kernel) (by decide +kernel)
    sBound678 matches678 check678 hQ hd
theorem band_669_679 {n Q y : Nat} (lo : 669 ≤ n) (hi : n < 679) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn669 : n=669
  · subst n; exact exclude_669 hQ hd
  by_cases hn670 : n=670
  · subst n; exact exclude_670 hQ hd
  by_cases hn671 : n=671
  · subst n; exact exclude_671 hQ hd
  by_cases hn672 : n=672
  · subst n; exact exclude_672 hQ hd
  by_cases hn673 : n=673
  · subst n; exact exclude_673 hQ hd
  by_cases hn674 : n=674
  · subst n; exact exclude_674 hQ hd
  by_cases hn675 : n=675
  · subst n; exact exclude_675 hQ hd
  by_cases hn676 : n=676
  · subst n; exact exclude_676 hQ hd
  by_cases hn677 : n=677
  · subst n; exact exclude_677 hQ hd
  by_cases hn678 : n=678
  · subst n; exact exclude_678 hQ hd
  omega

private noncomputable def F679 : Nat := 0x8f00cb557a5b6b01fe6c73fa4ef012f559958a08cbe7658f876f4198db9377c9d79c2b99f4937af78c228358a38193ad5b759007726960669b837a25c852ba5dc949697cea884b17647d6cc9576b735092421372923dc3bab5b83c995661c5a5fad6b1f0aff1bad36408f568f264ea09c3951efaa79a336df7d29f04005c43381403e2e5bb123121a60d4ec76577857b8a38a485f58902c96a6b0eccc5c5d56304bc67b39483e84b132bb2ee1077809770f7e546ea99d3228736208cb8a255d1414c8eb6789d71b2671d74da93acacbf4b6cbd5c5bd8db90fbd28b9f94f0fee11bd0d91c9d70fb81a74596dba9d421f15718bf1f12d98548fe0728e3deefaa33b93686129ffa638b9bb4c4ff4b4d59bf7e9a6844ee23365dea6d45f8e1c1618cd51eac54da166e72301d8f30a9bd04dc7d8345b0ef78c8fd687be29ab532c99b3f43c899125302c40869eee3fdbe47ef1f19bee7b07eff138deeae32414a05c62a9ec2d37e9d48d2770ebd90f621f98c626f74c275f3d1c665c8a883bb730c8fcd8719a4315265fc37fae1ed48e3b22d5ce114e0104707aca4d368fbf596f2995eaac0fdc96f255e71853011b9d139f391a9c93cb741ff00e5c2c5f7bcbc642601eb68d7ebee9a83b73e32134b5d3931112f6a4404030e5a45218da6308943200a6678089bf5c9e3e70c01b5ba52d9b21f4a5cac19f2d884d3dd8a0c1f68f7b35a2fc732d082c482180ebb2297fad7c9b02536a437d16139569b2a6ab1bba7fa5b8cdba2d071fc6d676698625581c12dcf3ec3f693b863fca3543d48ffea6b8a2450401773877692fb9b109336522000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T679 : Nat := 461041
private noncomputable def S679 : Nat := 679
private noncomputable def exps679 : List (Nat × Nat) := [(7, 2), (97, 2)]
private noncomputable def certs679 : List (Nat × Gap) := [(1,⟨rootShift (F679*1) 0x156856102fa93e9cc9218e3 2698 5, 173, 325, 313, 588⟩), (97,⟨rootShift (F679*97) 0x11638cf83d7e64885d6f5ad 2701 5, 603, 643, 196, 209⟩), (7,⟨rootShift (F679*7) 0x102ebea85048b1d70ec7563 2699 5, 97, 137, 405, 572⟩), (679,⟨rootShift (F679*679) 0x1a4a1cac2016aa7250d499d 2703 5, 36, 95, 227, 599⟩)]
private theorem check679 : (certs679.all fun (r,w) => w.check (F679*r) S679) = true := by decide +kernel
private theorem sBound679 : T679 < (S679+1)^2 := by decide +kernel
private theorem matches679 : (certs679.map Prod.fst) = cores (exps679.map Prod.fst) := by decide +kernel
private theorem T_eq_679 : divProd 679 = T679 := by decide +kernel
private theorem fact_679_checked : F679*T679 = factorial 679 := by
  change F679*T679 = factFrom 1 0 (600+79)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_679 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 679) : factorial 679/Q+1 ≠ y^2 := by
  rw [T_eq_679] at hd
  exact exclude exps679 certs679 fact_679_checked (by decide +kernel) (by decide +kernel)
    sBound679 matches679 check679 hQ hd
private noncomputable def F680 : Nat := 0x11408ad425fa177da931053f9a1b7ad9356611b677e818701118478aad9af4acc4517fe1dc80a924c783674c0914e1cf741e244bcb0911420d8e5030ebc027ff395e6816ad429ad09e5d6fafce25f92fa20bc4ba3bd3cbd1075762dd340afcb005002c4a15e63c9b8d9032279da25a25476c8b2a1fe369eb265e60fdfa42fd1b24154a84dee939a476fcf062e9708bf164fde46171e5999d3ef28d539293c6bdfa5fdc5dc90e4a5cdc33b4feed0e09da4701f20bff15eaee630efd6d31ebfcbaa7e654ccf12606780f29837569fe9231f45e3f4905331e56481a6dddc96c8fb6f899e2e9a819a53154040391596aebd776cc5080b730dc9799725529a06dbdac5bfadc15866a8b07495d41a02a6c73b1f2d72763f33400cb11b8bdddf0355abc3cf3db3c39c9541489f4c542dae8750d02e3653e51656c515e78cce8dd8e033ab30504bf188fddce27381523b6a351954f500f13c3a285b3ff112f06d6f5b88295103c1923a68b926a1e5183609f3b9b82047aef79de6eeb80f2a04b369ef5b26335bbe04dc76769eb3de0662035f8628db17f774a6d4546abdf3db76ce3a248641ae716e41de0c7ea402747d474636fbbd17006979bc4c73ead62574870ce7593f9f358a58893d461f06d7b462b684039abdec7fab48d7c43da00a6f4415a7b97c39f01dabf991ad9fd305a14124b5587d6e1da985250e45a1105b1f0db5107c460645e5b7faaba77e7d99a189b807453cb127c34217b19715577d140ea0c57b6f05be85c7ec8d62def5d3c5996e0f4a9c323b28e43e05319afbc9ccf9a0682e29ff9e6a0110e83eef6ef50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T680 : Nat := 45716323965337600000000
private noncomputable def S680 : Nat := 213813760000
private noncomputable def exps680 : List (Nat × Nat) := [(2, 24), (5, 8), (17, 8)]
private noncomputable def certs680 : List (Nat × Gap) := [(1,⟨rootShift (F680*1) 0xf688fba719827118864210 2675 5, 98533377211, 167800351712, 31715842744, 54011439757⟩), (17,⟨rootShift (F680*17) 0xef2c964e9f6476d2f6887d 2677 5, 66905150845, 130760266898, 103811331482, 202890169743⟩), (5,⟨rootShift (F680*5) 0xdc81f7d68189634cbbbd4c 2676 5, 13550661177, 52993137271, 43775279446, 171193815745⟩), (85,⟨rootShift (F680*85) 0xd5ec836134ebfa4c5ab34d 2678 5, 39323232768, 108754343837, 62750680757, 173546492256⟩), (2,⟨rootShift (F680*2) 0xae539e472870c7ddbb7b2a 2675 5, 66471406201, 108380905851, 117710876021, 191926304870⟩), (34,⟨rootShift (F680*34) 0xa91f262fd1ed3d5103ef37 2677 5, 104388809063, 106475786457, 184582611419, 188272851214⟩), (10,⟨rootShift (F680*10) 0x9bec27beac4f1f655a7c41 2676 5, 15301654695, 113802029531, 13487599736, 100310473217⟩), (170,⟨rootShift (F680*170) 0x97445bd0b7900023e5becb 2678 5, 71805639079, 84658709466, 123536340080, 145649105801⟩)]
private theorem check680 : (certs680.all fun (r,w) => w.check (F680*r) S680) = true := by decide +kernel
private theorem sBound680 : T680 < (S680+1)^2 := by decide +kernel
private theorem matches680 : (certs680.map Prod.fst) = cores (exps680.map Prod.fst) := by decide +kernel
private theorem T_eq_680 : divProd 680 = T680 := by decide +kernel
private theorem fact_680_checked : F680*T680 = factorial 680 := by
  change F680*T680 = factFrom 1 0 (600+80)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_680 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 680) : factorial 680/Q+1 ≠ y^2 := by
  rw [T_eq_680] at hd
  exact exclude exps680 certs680 fact_680_checked (by decide +kernel) (by decide +kernel)
    sBound680 matches680 check680 hQ hd
private noncomputable def F681 : Nat := 0x3ec8a077faf28a6e59b8a7f0d00a30ee2f5bf833e7e3de2a684ab4b419a433680f2a4ad775eabc6980009403500551f874ee5c042bc39cf83e344d7cce6813dc73938d8ae39eba678ebff671c8ef7f31f1091698ae80bddd457227594291fc1d37f0926428068dc6ccd2802d0b9a5a45d1f9b0073a820aa303788e9b2890d6ad0d97990d764561e6240cb28860dc45be2a9882dd94f90b48311f54a3847ccb65c77332a503a26532808f06c32b84304cb3701de46ec26bb2023c20234a57ffcfc0083f63ab93479def2e404ae7141d22ed8072eb80d1db24a929afa55061d0f7165a1ab92a502cee5f080e6060f29028f1d2a9fc424f881106e6aa56ad91baba1d333c2a5ccd4ca7d3e2e3e994d202932d34875ee073cffc4f74ddb812689aec3571aa9f17b62d66f30719a7fe441350beda39baf644a097aff18a6ea8024133908405650cf528d44a8a877f4809f69c339c29ddeeaa3a53dd66577174391ca780d7799ab31dfe9f180cef965d40303e8d3cb6eb18324f134b4ea5486f1794f0bb5df95cec5fb2ad68ab75d9de076024ffa0d901b7e786955218a25e3e90530923ea5e0a8d0a3464dca7bcc66443e7d711d0997d878a1425ab8addf3171e738bb74ead3884f76493147a32acde9f594f40cb67c4e25cea7b03bfb6eb3800a1eb378fb996cf9461ebac7556ac7cba810c32b50b0b92cdf83c61ec5a8975cab46e319a5e770dfa89c6eaf1607343f6c47436640ff5f79a3b549460962a475ca44657458e8e53198c9fbef9b707820010b428df4d38c7d5e20e36ce4e233221d60ff596bf5384c598ffdd806b48d02f8e84d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T681 : Nat := 463761
private noncomputable def S681 : Nat := 681
private noncomputable def exps681 : List (Nat × Nat) := [(3, 2), (227, 2)]
private noncomputable def certs681 : List (Nat × Gap) := [(1,⟨rootShift (F681*1) 0x10277c40040c6bcaca1d955 2707 5, 191, 235, 369, 454⟩), (227,⟨rootShift (F681*227) 0x1127b5775a6d9fdfa40da1e 2711 5, 5, 473, 7, 662⟩), (3,⟨rootShift (F681*3) 0x12a73f4605678e359574410 2708 5, 21, 233, 53, 588⟩), (681,⟨rootShift (F681*681) 0x13cf1bcba83fb18f9c387f5 2712 5, 63, 592, 58, 545⟩)]
private theorem check681 : (certs681.all fun (r,w) => w.check (F681*r) S681) = true := by decide +kernel
private theorem sBound681 : T681 < (S681+1)^2 := by decide +kernel
private theorem matches681 : (certs681.map Prod.fst) = cores (exps681.map Prod.fst) := by decide +kernel
private theorem T_eq_681 : divProd 681 = T681 := by decide +kernel
private theorem fact_681_checked : F681*T681 = factorial 681 := by
  change F681*T681 = factFrom 1 0 (600+81)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_681 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 681) : factorial 681/Q+1 ≠ y^2 := by
  rw [T_eq_681] at hd
  exact exclude exps681 certs681 fact_681_checked (by decide +kernel) (by decide +kernel)
    sBound681 matches681 check681 hQ hd
private noncomputable def F682 : Nat := 0x177f728283c70c18d4a9621d47f214930a7bcb145a9bab0c27c08c2b6bf4f4376606710791c4fcec29ecc8e6e153d0afd8f57a1445155ef8f7b567265c83dd0c1c9c971c44cd5561d1dba0beed19d4443fe6af1e946222abc1fbfe39b36ed7c0ffbd42d54fea5a11e998cb79402fa047425f5b69fdae36daa1dbb7d4b3dcea569fe82d53f911d0fcde3998c28eb9203690d379208c2beffe36147169ce5756269103fe1d9e8fb45e99bca777999221b24211d2b44ad38eee73843c705103f79c1d52996ce91cb6fb3935864ed0ba0ffd40ced399b1937ae50ee85c290d0539e7afa8b6c74dd436a57ba9f768b413ed606bba11470775bd796666c2074d1c7b27576be6f90d6cabfbe5e438a5c7fb7f8a5f22776feb9c344fb6e917c5b28e4814740f82b8c7203f57147755eae4c956db29c84d20f58e6062161e06de5adbdc568d9c3dc9f69c37ded905f60e52e672604e24965a198e9819c84da6d5be736cb29adf4f348700163bf80d05ffe89770a1750d0026509436c414e346401b607d4ebacbf816f70105952577dbda937b2ac22aa22613ce31e5734739041351af4e1da3ab4e6bf5a97d444480c74adf8e44c04de34fc59b44c7bebf4e04639d5716500e64ad7d7ce71514af239363947ab728e0f6ef379d032552af2799edce25de9776bff2ed2c2a61c8cb77a9ff7bb948ff57ea9c2b31861a82f7a127fcdface716547f938483fe4ad0b4847330c01e4fed673d3750088089c85e22be4f4d468b49e438f7b9eab584f7966e00387d9649d3e4bff4a8e1ebf306c1b08dd415fa4728625408c7950513af50e9edff3a1adae2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T682 : Nat := 216340335376
private noncomputable def S682 : Nat := 465124
private noncomputable def exps682 : List (Nat × Nat) := [(2, 4), (11, 4), (31, 4)]
private noncomputable def certs682 : List (Nat × Gap) := [(1,⟨rootShift (F682*1) 0x1a67d53292ff045399bb7c9 2703 5, 118653, 178294, 207124, 311235⟩), (31,⟨rootShift (F682*31) 0x12f8684176bad322c128338 2705 5, 33692, 328093, 15741, 153286⟩), (11,⟨rootShift (F682*11) 0x1fd8aa44a8ba6ea9e3a73e3 2705 5, 256699, 283517, 339314, 374763⟩), (341,⟨rootShift (F682*341) 0x16e10c2a1f37e5e9dfa9114 2707 5, 66709, 93597, 310112, 435107⟩), (2,⟨rootShift (F682*2) 0x12abec72028d036dcfcb6d7 2703 5, 302373, 322402, 268828, 286635⟩), (62,⟨rootShift (F682*62) 0x1ad3ff3b1ddde66b92e0532 2706 5, 8885, 182973, 18107, 372886⟩), (22,⟨rootShift (F682*22) 0x1684ce06553cf2fff5d0524 2705 5, 10853, 113860, 40038, 420043⟩), (682,⟨rootShift (F682*682) 0x102d8eda3c712f6d7bd8753 2707 5, 54322, 81513, 261651, 392621⟩)]
private theorem check682 : (certs682.all fun (r,w) => w.check (F682*r) S682) = true := by decide +kernel
private theorem sBound682 : T682 < (S682+1)^2 := by decide +kernel
private theorem matches682 : (certs682.map Prod.fst) = cores (exps682.map Prod.fst) := by decide +kernel
private theorem T_eq_682 : divProd 682 = T682 := by decide +kernel
private theorem fact_682_checked : F682*T682 = factorial 682 := by
  change F682*T682 = factFrom 1 0 (600+82)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_682 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 682) : factorial 682/Q+1 ≠ y^2 := by
  rw [T_eq_682] at hd
  exact exclude exps682 certs682 fact_682_checked (by decide +kernel) (by decide +kernel)
    sBound682 matches682 check682 hQ hd
private noncomputable def F683 : Nat := 0x49f9a0c4fde22527fb1322af61085bbd338b68a321db9a7af15959e075a20b50791c1408d597c294a3eb165591db741119515e23f08244a39ef0d85479915e7166c17c6269f44dfa767e2931f5168e5d89ae7e4c9bd44edc641b49e209b7c2a3c871497f1f16181194f0d55d60b6a426e1f2f6e5072c0e3affae23e6ba7585acf05eb9428bb84a468cea865a0eea0024b52ed5e659be58ae05451a3b032806642317602c867c78f13a318f08572b3d1a02e3c2d66752f028b67833202ad326aefd40589873f3eb618d55f74ef7023b693e6113f21191c4aa92ae9974e6ec3d2c860a8d3800a8a3f467646a77f03d0abfc018768b99eba802cfb8e2ff9fc1ffa7c01b54f0eee260f90bd863c1d729323cf89547194ae44ba35eb89f9538a217aee81cfc023543547871771fccc31b9ac22458b16c0d2988f2f743142b72b137dfedfa3c5f9cc767815fd8e2d326f1f9f0e59bd87b2250d0bd57b13373b4c71f8e9ca16909bd1208d89aae0db2a49f92c75c84e4cb6506761fa26ed9570e31760d19b4e90ca15b676a30683815d6ee3c593a168e0ea03d41b34ad35d1b41223cd7a6835528067530dc0e772d9741386020501bcd2c1e9303a3e9260310a845f36b51c7e7a4ddfc2b358c57cb2808509c5e54533845d57e6d15f2fd4255a8602eab0a1a060abc3b2c881f2dfb27467f1581dfebccf81e4228bd0df4f549cf9e9c2c879062672cbb532ab8dbb3252c383c3f4acaab91dc90d8f5274ddcdcfb5f9950b597c7f52f78f2c326ccd90ce988da67a65dac57a9aa16c000a4c22a4e60e4e21659b22a1f2b3c35bb3dc8c8f2cbd96d348ec6420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T683 : Nat := 683
private noncomputable def S683 : Nat := 26
private noncomputable def exps683 : List (Nat × Nat) := [(683, 1)]
private noncomputable def certs683 : List (Nat × Gap) := [(1,⟨rootShift (F683*1) 0x1dc3afd494abf18c13e41cf 2722 5, 16, 23, 7, 10⟩), (683,⟨rootShift (F683*683) 0x2471e514b8aa55cdc6e7b16 2726 5, 1, 18, 1, 17⟩)]
private theorem check683 : (certs683.all fun (r,w) => w.check (F683*r) S683) = true := by decide +kernel
private theorem sBound683 : T683 < (S683+1)^2 := by decide +kernel
private theorem matches683 : (certs683.map Prod.fst) = cores (exps683.map Prod.fst) := by decide +kernel
private theorem T_eq_683 : divProd 683 = T683 := by decide +kernel
private theorem fact_683_checked : F683*T683 = factorial 683 := by
  change F683*T683 = factFrom 1 0 (600+83)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_683 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 683) : factorial 683/Q+1 ≠ y^2 := by
  rw [T_eq_683] at hd
  exact exclude exps683 certs683 fact_683_checked (by decide +kernel) (by decide +kernel)
    sBound683 matches683 check683 hQ hd
private noncomputable def F684 : Nat := 0x1373dc5647db843ec55c483f92378731b1874297b2632f17c6d95846ce919182ba649fc47686386aab85f570504d06c33f5b600a8a71ac0e0396077e38c1110f3c6a818d29cbb2ba5106ed7486c86fa8257a9a823bd88a9392cc017401581ca3746c5bec5a031e7aa1a642894e0f8273c8ecaed0c73ab2afccd2d2a37324225e0bad841c8aaf2ab0dc638de4945bf1e4c9b39708ff05b9178186227a48a7874e078ee7ee23a8db501cc38a7e54b2e471aa1fe1afc7df85bb321eab4b4d1fedc7a712557c32e3c89d3d007773fcdc8cddf9b2043640645cdd62f8e255d705636114ead076ce9d77c2575e8bc4bc13eefc3207bdd932ea59a740d3939cf4075ed0734d4ec362c15160eaed12d0338426a68bad63bbe795d6274b59ccc039828c4c4e788eed186cc6edbd20a167cb0d79f08cfc4d2406656f341445db7f415bbd363bd180f5b3d77f76f9fed42f5561271bf4484d7cb258a62d9c8a719a29bed8331b196c27b3632ce429b0a8f15856e2ec0d3605b0474dca90b9651e97044253a3546d50bc08b38428c85c1c9838e2110bdc200bf1a706775ea5a0beee6340141ccfec5d7989a780a3ebccc760c8ca4b55fe6cef75e4bc18a88a559ea26e818e74800aad50b3e5dd1e0a83354db7b403207988b7de81703fcd9626fe8cbfeda6d9366c35f23880e71ef1e52d7d64bced461baf440e872f54dc059a6d1aa8808d40ca73def124247f54b3fae83c9cba0306b86d3a388de5e4fb013cc47e42eaa61898a94b689652e96fe85d1e2fbe4b59e14cce400d27b5e12c802e08ef69f6d4553628b85b31b2f368058e1f6905d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T684 : Nat := 32772148603866157922648064
private noncomputable def S684 : Nat := 5724696376565
private noncomputable def exps684 : List (Nat × Nat) := [(2, 18), (3, 18), (19, 9)]
private noncomputable def certs684 : List (Nat × Gap) := [(1,⟨rootShift (F684*1) 0xe82c3cbd5b5e39d7025d05 2689 5, 1461885379905, 1944082206014, 2970562952909, 3950390815845⟩), (19,⟨rootShift (F684*19) 0x1aa1cdd2a20898262a91cf7 2691 5, 670339696754, 5146305712781, 181235947281, 1391377528990⟩), (3,⟨rootShift (F684*3) 0x860b870fc1ff8f1fa3645b 2689 5, 613407786704, 2530634352835, 1188746003051, 4904211419096⟩), (57,⟨rootShift (F684*57) 0x1ec0859e1d467301561205d 2692 5, 293650266307, 668786583001, 2332654243603, 5312604958686⟩), (2,⟨rootShift (F684*2) 0xa42bc433f5a39c6bba7ad2 2689 5, 383151762921, 1541267963521, 1369418759650, 5508629914169⟩), (38,⟨rootShift (F684*38) 0x12d4ea5a22741071223ae33 2691 5, 103156803398, 122488115681, 4739571111249, 5627754209416⟩), (6,⟨rootShift (F684*6) 0xbd917c08d17c7cf02d68ca 2690 5, 1490742811948, 3511466052819, 1357509248099, 3197632484210⟩), (114,⟨rootShift (F684*114) 0x15beb6b1de5ef1b135e0d94 2692 5, 3848151856140, 3899254342301, 2036060132021, 2063098497088⟩)]
private theorem check684 : (certs684.all fun (r,w) => w.check (F684*r) S684) = true := by decide +kernel
private theorem sBound684 : T684 < (S684+1)^2 := by decide +kernel
private theorem matches684 : (certs684.map Prod.fst) = cores (exps684.map Prod.fst) := by decide +kernel
private theorem T_eq_684 : divProd 684 = T684 := by decide +kernel
private theorem fact_684_checked : F684*T684 = factorial 684 := by
  change F684*T684 = factFrom 1 0 (600+84)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_684 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 684) : factorial 684/Q+1 ≠ y^2 := by
  rw [T_eq_684] at hd
  exact exclude exps684 certs684 fact_684_checked (by decide +kernel) (by decide +kernel)
    sBound684 matches684 check684 hQ hd
private noncomputable def F685 : Nat := 0xc5133d97a37400cd87da9c47ede514f5d2512b9d27700d8cb9c7c8aba890c130c04f331b9383becdaea40f23585d3f518c00db74f149c25d07ea2a8cb9e45a94c73e7351170300d089478a9af570dca963e44d7815de2bb6f20098001eda3bf8a3b2e5acbbdf869a3cdd76bcdbd76f1682ff032e9bdf37eb75d29453ae888fec48bfb6e0a876a8adb7127f1d45508d0db45dd48dec09061e39c0dbe982d2072b6a373cf043f804b2cf97b4f93423058d8c0df76dee7c6efede1fbdf8cbf7ffe11328be0e9fee822dda9720c06c7a8ac2a005b1bb6c4b95841b4a9e0a5083dff56dc2eb49eb48ee9305bbd02bde8f17e68299be620120909d960f11936e39bfd73b7ba3e5342efa99887c32a2ed8f90de6cec90d4197635e8989fe126fd89a8f6657f27c147edbfa6d36b3075d119f480f81b0606aee853feeabf6750ec25ae81c793f2ee1085309c351e86466ff215cd8b96f1e226edd39e72e5b62872c47ce4cc6db4909b64dce767267415505e0533a3995388c42fd7687e228e7d82ad0d841a784b57a824fbfa484e5c18801fb61040c87aac2f5cbed97eff1b24aa8c808f05c7f56d22a0f9d52d9d58f00a3df2f5d9b689c25ddae44be7c521e4df679f14590c04ac47eef6142fb33552a7c35dc63560cf705f6d19b991b1d9347794173c40650f683852b064baa1f73007f2a498ab942f3e8ef9c565040b1ef60b987b543962d72845bced76a4df7c7abbac4efc1e5e6a7cd94c0b85662b44c3885a1340813521f6ab648b8c650068fd204d630b384f139228b5ffd7be121df5ab95edb883c6d106a687377f9c921dc16e94fda6f450c0bee80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T685 : Nat := 469225
private noncomputable def S685 : Nat := 685
private noncomputable def exps685 : List (Nat × Nat) := [(5, 2), (137, 2)]
private noncomputable def certs685 : List (Nat × Gap) := [(1,⟨rootShift (F685*1) 0x2478b6637519807c10ccb68 2726 5, 2, 15, 91, 682⟩), (137,⟨rootShift (F685*137) 0x31db06dfebc2936492378ff 2730 5, 25, 224, 74, 663⟩), (5,⟨rootShift (F685*5) 0x209f026e396991093c4d153 2727 5, 179, 232, 510, 661⟩), (685,⟨rootShift (F685*685) 0x2c9799276e40cc7ca487bcc 2731 5, 79, 176, 259, 577⟩)]
private theorem check685 : (certs685.all fun (r,w) => w.check (F685*r) S685) = true := by decide +kernel
private theorem sBound685 : T685 < (S685+1)^2 := by decide +kernel
private theorem matches685 : (certs685.map Prod.fst) = cores (exps685.map Prod.fst) := by decide +kernel
private theorem T_eq_685 : divProd 685 = T685 := by decide +kernel
private theorem fact_685_checked : F685*T685 = factorial 685 := by
  change F685*T685 = factFrom 1 0 (600+85)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_685 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 685) : factorial 685/Q+1 ≠ y^2 := by
  rw [T_eq_685] at hd
  exact exclude exps685 certs685 fact_685_checked (by decide +kernel) (by decide +kernel)
    sBound685 matches685 check685 hQ hd
private noncomputable def F686 : Nat := 0x49546f619dea7f99452b1765f80ec7a4c7181c02f27fa05f10685fb6b25a09d75222da18f692fd15038a1b72147c6d5d85522ccc88bd0f2702bff283df12b1dff24241fb56bbbce845dd1035a32405b74f6992e12445667829dfa24465645d55c1a7e99a082b4b9c67aea3f26563a1d7bc0dffcba27097d331b188f5d35b60ab9c81d5980c9f4feebb00870c116118052f73d1afbe0716e5b2362f6cd91f189e243830bc0fbcdac18492ef9c0a3f0c4f122689a16673aa093adbc2d070bd733f9a19dd71c4f72be1bb7d5fd2d23c9f061bd668dfdc4a7438471dd6e4e17043dfca61937fce0ba347d995c19d79eacbb984601f79ad5444c95b198af9554dbf96ad2bcfda766c1433d8ac36774d7f4a212e61ccdb42cf7f90891d8d53f8b85a49c9c6277b94362acf2beddfa3c711c49c629d1e575793bc119b4b4fffc49a69cb79163aa11e3cfe3a66121b387cf6e636ae17ecc3585bb5faaf1c5c3eca21225c390da1b8702e3a371a2876e70f96561bb8851d28eab19a72351821e397d1567907edf2edfe425813f46f00b3c163d1f1c408e7a947ded0f38b36ae44174cb974ba08d642a60868c8795c2b262cf707045892afb5b3c7e4017c829cc7cfe639aaca7ac61ac29e1a5436c5ba96681eadac066a1da8674b9ff048d14df7125b4f35f463df1c1344c5888585acc27eb82eaf82106251f9f25b691df3bbdc4c7231cd714e3a4b93e3f55c8f66b78420d4202949a045d3e01c0143328f066e93893fc01c01afe1627938267bcceeaa07c2a25b15a90a900f67bf6ec66eb291e4d02a2bed4770c01f512bedb509bd17adc38c138c2b33330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T686 : Nat := 221460595216
private noncomputable def S686 : Nat := 470596
private noncomputable def exps686 : List (Nat × Nat) := [(2, 4), (7, 12)]
private noncomputable def certs686 : List (Nat × Gap) := [(1,⟨rootShift (F686*1) 0x1de5239cecced969f74e1c0 2722 5, 162537, 446857, 29182, 80229⟩), (7,⟨rootShift (F686*7) 0x2d327571c4719852baa9010 2723 5, 145393, 386747, 44875, 119368⟩), (2,⟨rootShift (F686*2) 0x152396291483d8145204858 2722 5, 232923, 419941, 156493, 282144⟩), (14,⟨rootShift (F686*14) 0x3feb1986b0a23aaed3d1a7c 2724 5, 20281, 335369, 13816, 228463⟩)]
private theorem check686 : (certs686.all fun (r,w) => w.check (F686*r) S686) = true := by decide +kernel
private theorem sBound686 : T686 < (S686+1)^2 := by decide +kernel
private theorem matches686 : (certs686.map Prod.fst) = cores (exps686.map Prod.fst) := by decide +kernel
private theorem T_eq_686 : divProd 686 = T686 := by decide +kernel
private theorem fact_686_checked : F686*T686 = factorial 686 := by
  change F686*T686 = factFrom 1 0 (600+86)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_686 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 686) : factorial 686/Q+1 ≠ y^2 := by
  rw [T_eq_686] at hd
  exact exclude exps686 certs686 fact_686_checked (by decide +kernel) (by decide +kernel)
    sBound686 matches686 check686 hQ hd
private noncomputable def F687 : Nat := 0x580f743cd25a3a8c635a1050c39c3e5c639bf7a7552466703713b027ba434a71bfdfc0f7afb7a1a02bd3e331348962e5b5c684bfc380f8b196c90ad77b19e2f31c54bb65c439f66d46f19a27e8873aa33007045dece116ff9164eee2b0cf2e65bd272365e9be69d31f25fd261d2e7fb51613260b5617009decb11ccb1dfeeb24484b2dd439c9e076883b936837305b61c2f7cbe938431771f4a8c1508e24cfc36f2596dc1f7375e509441182212661395b118c1ac66b0d0e9656cef8220161e66006f7e804c6309b96a806c11a4125a4e00e4518dd51b615abab21df94f0413de5094ab57715b6779f73c8d966935617fff576da7e0fd8aa0037369b6219501077743d894f97a98c0b94afd1110a77744423dd4d776321e544377904870d61cdb738ecb9a084a73bad6ca379f09f760af4d1d0097ff28dce2f203c62a9193418eebcea810cd49b509481a811a9859c3e1ac45146a93ebc7efae58f12ba68028905a6042851c945b9abba22353acc85ded24bde137376b2c0f8e0543381399b95bbee80cc273e9eda060279db7d5e4f3249a3094740ae52d4a0a28a61cb3d78782a7dedb3453554373ce72dfab1c613cdceea161890bc0b626746e16ecaf959cb26c931234480af02411272868fdf711606636853a785e37cab898061ec43069288538aa6eb11a5c7f0d0bd14f82840cb6dd1ad51f509380afdb8cd726ed96d1f63beb191799e5cc3caabdffb1ddf6a1a7c056bf273a616ecbe79eb31fa16a9135dc3ede8908c84b9357c73097e672a826375e61d4d1fc771fd704ae5628ae9f8168eb2e06ca888ed6689baae705a82d57f3744fa53885d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T687 : Nat := 471969
private noncomputable def S687 : Nat := 687
private noncomputable def exps687 : List (Nat × Nat) := [(3, 2), (229, 2)]
private noncomputable def certs687 : List (Nat × Gap) := [(1,⟨rootShift (F687*1) 0x368f883b2c73bb5935d4fe8 2736 5, 583, 589, 486, 491⟩), (229,⟨rootShift (F687*229) 0x39b002116fd24d9b7bf7fb2 2740 5, 15, 41, 251, 686⟩), (3,⟨rootShift (F687*3) 0x3f0051202621913dd609a40 2737 5, 173, 407, 156, 367⟩), (687,⟨rootShift (F687*687) 0x214e503d9318c0de5cf40c3 2740 5, 285, 421, 241, 356⟩)]
private theorem check687 : (certs687.all fun (r,w) => w.check (F687*r) S687) = true := by decide +kernel
private theorem sBound687 : T687 < (S687+1)^2 := by decide +kernel
private theorem matches687 : (certs687.map Prod.fst) = cores (exps687.map Prod.fst) := by decide +kernel
private theorem T_eq_687 : divProd 687 = T687 := by decide +kernel
private theorem fact_687_checked : F687*T687 = factorial 687 := by
  change F687*T687 = factFrom 1 0 (600+87)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_687 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 687) : factorial 687/Q+1 ≠ y^2 := by
  rw [T_eq_687] at hd
  exact exclude exps687 certs687 fact_687_checked (by decide +kernel) (by decide +kernel)
    sBound687 matches687 check687 hQ hd
private noncomputable def F688 : Nat := 0xc2825a5703f21fb303fca12ebb788b0b080731a203a4d8b7ef04ac5af90f82dd6b5f738ed7882b79ec62ad2d3525ff49fc3bf9c5d0d49814e22789ce25e3a24afd6d89a3360a8ec40a9e457bb03d7de1d938544dff668396bacbc8476ee10ffabeb1ef04f74928e9756a87f0b1a8f216f025b9025544a5abb35838081e9f5857d3365e72dc5af5aee01f4a854af2a19f5b55d234536083c69ff51b5b728d8f663782785adf0b761b23fcaa00756dcb04c8ff178cf3ed7f8547fb1de3b8235532f2241b955bb79ffb807312d9379d678e02448736e6c7c8dd948c8e861e310a7af40948837de00c825434a0572fdcf1d8e2795633205bf2e77c3663af9379b0bfead90c1cb938995b203a78b051e8c647432027ee418e73735d51deb9f4f1e44380a344bd1f88007a7864684063e6b292d9fb9a150d04310e95d58d80bbbb0ad1243ae91d34a0bfe79d7fbc9300c8af31f8c3cc8272c9717edd66b64ffec01c0fbecafe1a8a4bf1039f2ecc781657c6673c15bfe8b7921b2806a4b4217fb76f5d9c212d86d5566dddd6f85f003fb09295257041ff4b254d260e6780704940962b70ad394f30f66c192d9e90285eb3936c2cfea27fc81baba893f8e59b28317e102d85f452f2b30454c8be1c1b0bd75335ea179dd4b4b4425f76004e51c3d42ad2a0ea0f23f4be0d9cc37ce0a7e8383fc12104211825934bfa9a3448f806fc93656853a918304a878f3fdcc42e9da60e4d7eba2dd111f87116a12596a0c42a76bdf0524c1eab7b6abc1bb13620fc7cc688e81d13e8d723ec2b4d868b149f60c82e2c38cfbf7eecf08486bc15f446e9c96ed9c7fb714a68d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T688 : Nat := 154149525127168
private noncomputable def S688 : Nat := 12415696
private noncomputable def exps688 : List (Nat × Nat) := [(2, 20), (43, 5)]
private noncomputable def certs688 : List (Nat × Gap) := [(1,⟨rootShift (F688*1) 0x24b6187f02fca2db0c17ca9 2726 5, 114311, 224493, 6305820, 12383869⟩), (43,⟨rootShift (F688*43) 0x2cc991ba61aa790693a6086 2729 5, 704652, 5622563, 1201895, 9590167⟩), (2,⟨rootShift (F688*2) 0x33eaea14f8ea3cc36c76801 2727 5, 4126788, 11835247, 1412179, 4049999⟩), (86,⟨rootShift (F688*86) 0x3f56c376f653f064baf315e 2730 5, 660791, 9874879, 300202, 4486227⟩)]
private theorem check688 : (certs688.all fun (r,w) => w.check (F688*r) S688) = true := by decide +kernel
private theorem sBound688 : T688 < (S688+1)^2 := by decide +kernel
private theorem matches688 : (certs688.map Prod.fst) = cores (exps688.map Prod.fst) := by decide +kernel
private theorem T_eq_688 : divProd 688 = T688 := by decide +kernel
private theorem fact_688_checked : F688*T688 = factorial 688 := by
  change F688*T688 = factFrom 1 0 (600+88)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_688 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 688) : factorial 688/Q+1 ≠ y^2 := by
  rw [T_eq_688] at hd
  exact exclude exps688 certs688 fact_688_checked (by decide +kernel) (by decide +kernel)
    sBound688 matches688 check688 hQ hd
theorem band_679_689 {n Q y : Nat} (lo : 679 ≤ n) (hi : n < 689) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn679 : n=679
  · subst n; exact exclude_679 hQ hd
  by_cases hn680 : n=680
  · subst n; exact exclude_680 hQ hd
  by_cases hn681 : n=681
  · subst n; exact exclude_681 hQ hd
  by_cases hn682 : n=682
  · subst n; exact exclude_682 hQ hd
  by_cases hn683 : n=683
  · subst n; exact exclude_683 hQ hd
  by_cases hn684 : n=684
  · subst n; exact exclude_684 hQ hd
  by_cases hn685 : n=685
  · subst n; exact exclude_685 hQ hd
  by_cases hn686 : n=686
  · subst n; exact exclude_686 hQ hd
  by_cases hn687 : n=687
  · subst n; exact exclude_687 hQ hd
  by_cases hn688 : n=688
  · subst n; exact exclude_688 hQ hd
  omega

private noncomputable def F689 : Nat := 0x2794301ad11877c3502a8a64cefb59c96df95e5f83d7408fbafe5c9922f540ad388f00ed81f853f9fc74b2e48ec386d9967a196c30de49a790e871eeea03cb78066c670c0847081b7ad9b932f308fb07de9bf59d646621dfe61029647d9479cb90c7c8b1c7927d1b2a5a9ab8ee0ea0bfdca0c7cc01eb3a4bce25bf5228d699983cd6b6095b848093b6b3497ed83b6bcf80e854570022da65808384bb070f619388225937fb4bc79be9c1a9e5e6cea7687b3869d2bf2a9bc2508ff21adc33b644b3cb2cf8e8b459edc8d05664a18599938b456c59ef3605a4f8ca101115b76cb486719b08c779e007074f85c9811e21edd8e7366340acd9f26b4cf2425d510cf4051605c31823d4e3318c8bee7cb08323af8eb3836e39aa0a50efe3dd21e7e179b7c2907ad16c1997a0bcd411b8107d91cad852558d78ced10621f8c7e954d0d7f073bd35ab03a30fe24cd093109c65ac47fce2553598e2413fa14bb056789a2d2ab96e472fece94cc3d131afd49acf85a455fe2a56314cb738bfd30f5fef7df9f5a4d05c3880747b331cc194f59b7e74a739bfaf76a72c8ae204ecbb433d49bb7ec64d6955e6f26bf43365f7fb8995f7e9a994eebe4ac8c047cea5c6205ec93f4232c43ca5e532c53ba9d4afcdd611c320763cee4aa481f247eda3019ed537089b6a29bdf23191abd5b0fc96f81a761f82cb187294b9828d4ec902fd6fa7e15e93f15679880d0bbd4a5f2202f6dc27ed5e64b1b39c789aa6f001f8ef7f466b65c92dd23c8dea58bc4a32f16c2875bae979ad6ab9cabe659559326d23ad3f703321cc60241d95c380d9c981c5fff07b313a312da60947e2d1af000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T689 : Nat := 474721
private noncomputable def S689 : Nat := 689
private noncomputable def exps689 : List (Nat × Nat) := [(13, 2), (53, 2)]
private noncomputable def certs689 : List (Nat × Gap) := [(1,⟨rootShift (F689*1) 0x28b12294438d9e8c94e592e 2745 5, 374, 689, 19, 35⟩), (53,⟨rootShift (F689*53) 0x2cb73a77b14ba8e9b21f698 2748 5, 115, 331, 156, 449⟩), (13,⟨rootShift (F689*13) 0x2d24c613d6d8892db1bfd52 2747 5, 29, 405, 28, 391⟩), (689,⟨rootShift (F689*689) 0x319b8f465768c766adc8ee8 2750 5, 233, 294, 424, 535⟩)]
private theorem check689 : (certs689.all fun (r,w) => w.check (F689*r) S689) = true := by decide +kernel
private theorem sBound689 : T689 < (S689+1)^2 := by decide +kernel
private theorem matches689 : (certs689.map Prod.fst) = cores (exps689.map Prod.fst) := by decide +kernel
private theorem T_eq_689 : divProd 689 = T689 := by decide +kernel
private theorem fact_689_checked : F689*T689 = factorial 689 := by
  change F689*T689 = factFrom 1 0 (600+89)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_689 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 689) : factorial 689/Q+1 ≠ y^2 := by
  rw [T_eq_689] at hd
  exact exclude exps689 certs689 fact_689_checked (by decide +kernel) (by decide +kernel)
    sBound689 matches689 check689 hQ hd
private noncomputable def F690 : Nat := 0x4705d71644b11b00ec2e2d400ecb11fd0098f5a6bb01cf1c1433c67b74c205ecf9752f0bc05ba7b8f7fdd733489b8a8855b4d1c12251e5a64f2136c2679cd33a3597ef51c5fddc551fb67ffada32d32d3f4e9ce6950ac8421c15f805e3f64221764d6e535e2d87a578674c49aa78aea3005311dcbe3bc4a1d039cb5ef658c5c0f0a073fdae41b3e5febb709cffe297454c13041b31433c758b6d78ff675c023cc64274d1f7225d50820d3120bd1af71e4f3a5b976f0ddd6cc6baa98ec10bcdce551b4b95c4a3b1ffd9a01718e230e8bcba1850427f89a785af9c931f2eeb09d53c9cfcf337883c80b7a85151f846709607cf81320d23d506e7e4be69e1636b0eb3196fb2655e530b4b9905122546eb207933ca7271a23f93ed75f4295329f59172c94f1b8475081ac848364cc3c4460065f20a5b4b427a1987b82d2317377027cb29faa63985160eaa383a2b1ba3b30a252bf1f2f033446b4b3aae5ad3279091f8bd2aeac66a30e79ff49e6df8d4b7a5c7bfb9a32bbb4cdb283a606d10be146bf6070db1a7e4e6187ec4dc792813b36d8ed8fb333793b48d554f87ca0cf6f3bf7aa8bdd622d81fe53f9023387ce06b9f20e5cdd48a68bbb58039c8cfad48a1edcd0df4b1852cb937071fd0d322856f6e852ffd1a63fda82532e0a1b682dbcf6026497fc08e2e45faebbd76e63c6ed8337e5d9eb2ad1adba7443d7cae2984da85f678e95474e099cb4701000b1abc0cd5f87d33b3247c3ae4451e13da41d7a42479f1c45b0ecf4b740d370ce2c9f677e8040d37ee609cfc183fcc9dbdef8b0db69c051c4a47b04f6c7279ec685e4c4b2bf590be6e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T690 : Nat := 51379837442864100000000
private noncomputable def S690 : Nat := 226671210000
private noncomputable def exps690 : List (Nat × Nat) := [(2, 8), (3, 8), (5, 8), (23, 8)]
private noncomputable def certs690 : List (Nat × Gap) := [(1,⟨rootShift (F690*1) 0x1e60716b0c9572670189b8c 2722 5, 27674215249, 209798017853, 22210150538, 168374984337⟩), (23,⟨rootShift (F690*23) 0x32ac00f3337b081e2614a12 2724 5, 12126482481, 224654683088, 3117977855, 57763521119⟩), (5,⟨rootShift (F690*5) 0x3656ec98e3f17358f494353 2723 5, 52399395356, 156120702039, 32265410703, 96132761386⟩), (115,⟨rootShift (F690*115) 0x2d528349895dc6ab7deabf9 2725 5, 17716958649, 33683766137, 107961310007, 205257775342⟩), (3,⟨rootShift (F690*3) 0x1189bb426c9960e5ac0a5ba 2722 5, 27917290751, 39712822874, 153134206129, 217836023495⟩), (69,⟨rootShift (F690*69) 0x3a82c798617c24229463ad1 2725 5, 101616441554, 126391892959, 125373020083, 155940643974⟩), (15,⟨rootShift (F690*15) 0x3ebef3a0cabf78cbc63ebd9 2724 5, 18631782413, 40399607538, 101890166239, 220930163137⟩), (345,⟨rootShift (F690*345) 0x34556d85dd457055bd32160 2726 5, 72189907, 26241327069, 568576110, 206679746327⟩), (2,⟨rootShift (F690*2) 0x157ac68e2c17435ed5c8f59 2722 5, 181078387488, 209663645227, 46781257315, 54166204333⟩), (46,⟨rootShift (F690*46) 0x23d4977f85d326f53e5bdd1 2724 5, 38571296369, 116660077667, 65988599014, 199584556673⟩), (10,⟨rootShift (F690*10) 0x266c8243567d49ff3a70213 2723 5, 34661644817, 201123628660, 10971061905, 63659407747⟩), (230,⟨rootShift (F690*230) 0x200c372b91910904c605f84 2725 5, 20605078928, 97747159435, 43415450915, 205955872208⟩), (6,⟨rootShift (F690*6) 0x319ae0d8c082cabff526aef 2723 5, 185556023505, 200931920056, 160016815981, 173276434087⟩), (138,⟨rootShift (F690*138) 0x295f98bfdfedbbe6e84db2d 2725 5, 4420081151, 6265274226, 158921525640, 225264402289⟩), (30,⟨rootShift (F690*30) 0x2c5e38d87c66f213cc5b971 2724 5, 81837278227, 105991952660, 95312477936, 123444423717⟩), (690,⟨rootShift (F690*690) 0x2501697d1298fe5efa00aee 2726 5, 95487421716, 195167388643, 101631831223, 207725988893⟩)]
private theorem check690 : (certs690.all fun (r,w) => w.check (F690*r) S690) = true := by decide +kernel
private theorem sBound690 : T690 < (S690+1)^2 := by decide +kernel
private theorem matches690 : (certs690.map Prod.fst) = cores (exps690.map Prod.fst) := by decide +kernel
private theorem T_eq_690 : divProd 690 = T690 := by decide +kernel
private theorem fact_690_checked : F690*T690 = factorial 690 := by
  change F690*T690 = factFrom 1 0 (600+90)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_690 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 690) : factorial 690/Q+1 ≠ y^2 := by
  rw [T_eq_690] at hd
  exact exclude exps690 certs690 fact_690_checked (by decide +kernel) (by decide +kernel)
    sBound690 matches690 check690 hQ hd
private noncomputable def F691 : Nat := 0x304bc4ee5bf24977384a0d91ae99ecd851a05689afe52fdeb4a091fe4f579dfe46b5959bbc47dbc65ff6d3a11425d898383ed1715e8584c67f2806cdc9f4ea51c387caaaa780b35202d9dc87e88eb595dffe6107af2cc01391e91e4a87423b1ec1e16c878b49fdb41b91b7740c26ea04709bbddb247bb8c513e7049e88217948b90cd88bfc501dd19753ca15ac1ac76c88a79e3f4e16e3667575e758a190d7d26c146d8e7c01bcdba6fb78b0d9c71b9cd70b3cb2d43845a92be433b26b65ff13ad4367544d54dea9846463cf892e7f67cdb76095bb61094af9a007e839b567c9d2a7bb150f9a10b535f65a07db75faacb6376f03ab9b23027ec2e0a6f284bf7e4de85469976028ba9ff748320b66c6692377b8a4aa9db8a4a013881a676eef40bacb974a718d02bd7bc17d23d5c4a91a3e5f169a939b5eb5752c61e2b27fbff2e9149c804b6f5f327bfd0eec44e240a9045ef2a735e2cabd91f714dd54da63e1b649addef9bf433b249cf9d396091242cd70a92729d6a767df5b8fa9dcbf5ec15f521b58ab7c83bd57fa3ded9f581c544042af545137e3e02a8692118b84d9c5a5914615acc27dbedb9820626814000a5b5a25696ce40e3bb281b5a178056f3ab2d30d73df60d21a246de33d65801310929d47d46c7217d722a62a61b78c2e2a914d888d70e86903ea8027464cfc5d410363303b99b45fcf74082855ed7e7da594be6ee46545b5b75ec9e33679f1557d37042c45c6023c290d629c935c692e38669a6d908bc1a82d3dc67ff016c5de05bc2e4593147bb1215aceb7fff0e97c0d9fc6a3d668111cc60809f8f9519212f1c0e508d7861ec98affea2eeee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T691 : Nat := 691
private noncomputable def S691 : Nat := 26
private noncomputable def exps691 : List (Nat × Nat) := [(691, 1)]
private noncomputable def certs691 : List (Nat × Gap) := [(1,⟨rootShift (F691*1) 0x49ac8e05d38e9e36f420ad0 2759 5, 7, 15, 8, 17⟩), (691,⟨rootShift (F691*691) 0x59afa87db4b9e02f8127ed9 2764 5, 1, 4, 6, 23⟩)]
private theorem check691 : (certs691.all fun (r,w) => w.check (F691*r) S691) = true := by decide +kernel
private theorem sBound691 : T691 < (S691+1)^2 := by decide +kernel
private theorem matches691 : (certs691.map Prod.fst) = cores (exps691.map Prod.fst) := by decide +kernel
private theorem T_eq_691 : divProd 691 = T691 := by decide +kernel
private theorem fact_691_checked : F691*T691 = factorial 691 := by
  change F691*T691 = factFrom 1 0 (600+91)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_691 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 691) : factorial 691/Q+1 ≠ y^2 := by
  rw [T_eq_691] at hd
  exact exclude exps691 certs691 fact_691_checked (by decide +kernel) (by decide +kernel)
    sBound691 matches691 check691 hQ hd
private noncomputable def F692 : Nat := 0x11d74532b71f7bd643f54674b813fa652c8c8eb82dbfa49bba2cff4842bd7620b47ed9deb53eb37794e9c02bc3de980405243b8b4bcfc71ee8b473a8fd2274c9a6ed54f3857ef21ef6748f046f7771c18386a8ae409755e167c6c1face2bc7ba6933c9a03b876ca560d72ef9ad5cc068d499fb762704a7b764265d1360ffb296fa0dd44ace70464641b42fcb1abc8ad8d3c47e2af919f6dadc1ff4b3f7157d7655dbb35aff6387a2fd8a90217137aefc27c8d2ce758dcb77cf8c7cec0ea9c3382b68634702929176cad1d9950de312a419bb7b841038a5f368b5cf2339c3c96143c004a65d06eacf223e855158ee660fb67c701299907a6b2c9c76e1071f8769a6dc2ab67be2d298f431295f8765e302c05e2dc7f8571266accf78b2fa5216ac59b4083a3976752717b0dd67a8580b5a010ecb63807908906cb3d640f163ce0739a4dab8fc616c94f8ba33d25b64ef43d9c145da7efac2f8101461b9b22f43c454695433adbb36a516093730e1f2c6311f9bf8732031ded84d83c5394cbf4c8c4e7e48efc07b522b83b2051175e885d77ecce458bae8d3864f4bed98771412247447f84a96802e2d79ff50be0af4bffdcddeab1615f8c605710bd861a02d8734361e496a4c22fab879a493d27dc033626818a398d3bf80392a3723824c459bfd6b8e120685a03177e352f76c17aef0067fa7f6c9cbc178fd1cb9576d1342c02695dfed4b6ebd96282dc2493dfe65360cf29d218e4cdbb1ce00fe2af09d08fa12d556161575120d863ae6378ee50b1f7da40a7d627e9d85aea8e9f45f0f4e40ddd0908b7d4c72560538c7bb5ef2d3776696db39298fb1bb481fc9aeda00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T692 : Nat := 331373888
private noncomputable def S692 : Nat := 18203
private noncomputable def exps692 : List (Nat × Nat) := [(2, 6), (173, 3)]
private noncomputable def certs692 : List (Nat × Gap) := [(1,⟨rootShift (F692*1) 0x793769b9e6433900348ff71 2755 5, 4733, 14102, 3074, 9159⟩), (173,⟨rootShift (F692*173) 0x49ba327745cc312b3f095f5 2758 5, 10115, 14996, 2321, 3441⟩), (2,⟨rootShift (F692*2) 0x55b685c64c6ad9708816107 2755 5, 451, 570, 14360, 18149⟩), (346,⟨rootShift (F692*346) 0x68442543a857c4f164d22f9 2759 5, 4028, 6567, 10515, 17143⟩)]
private theorem check692 : (certs692.all fun (r,w) => w.check (F692*r) S692) = true := by decide +kernel
private theorem sBound692 : T692 < (S692+1)^2 := by decide +kernel
private theorem matches692 : (certs692.map Prod.fst) = cores (exps692.map Prod.fst) := by decide +kernel
private theorem T_eq_692 : divProd 692 = T692 := by decide +kernel
private theorem fact_692_checked : F692*T692 = factorial 692 := by
  change F692*T692 = factFrom 1 0 (600+92)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_692 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 692) : factorial 692/Q+1 ≠ y^2 := by
  rw [T_eq_692] at hd
  exact exclude exps692 certs692 fact_692_checked (by decide +kernel) (by decide +kernel)
    sBound692 matches692 check692 hQ hd
private noncomputable def F693 : Nat := 0x26c912e4c67dedadd5032d83575f0271cb80b02720042650f101385b2074838d9efcc37405ae86af632bc8ff9b805bebb895b5d77a1dfdbc868dc80a7629e53b778eb1cff47a56690f31989280f154290ee5145b7ad2e876bf2236a3445e9f8d4b654f5b29dda0025d558b16db853a758d0bdd8d6dd277c4124813f2a6c6502ba5889dccb13889afb138f02a5c48d781e68eb71f802d9413e27ed7b401e3e79e0ef5e69458d45b1e2a3005c22d779a5ec1b783bd64b56e7adee73ee57b1a3b72246c5bb20f6f3ee625c501f98b23899f152505c8a6a2fe47fcd86f450529078d6bab39a04ef0676f9715005a858a3e6d64df2cfcb042312314c985a9d24a2855e1aa1e65ba197bd465eb44c44b47f15e94aa5aedb6332b637ed6a942a9f41d5f1206c63ca55aa2055b4aa220e0bf92926a86a730296dfaf94edb7e866eaef36da28613fdab0be227cf827cb829a79b95ad5e068d9e9a8b665cb65031f5009484d4408786682d1be6ef1878b6c8afa95cf4c31d7e52302da3c7502f0a2440342c6641a0a300427a71f3bb2c7a60747dd80350665b8e8535605d49a904aa7f228a4378401b9eacd46666b85d489fa2aecb92b56e95932afbf87a33131d791de9d9f7b605e3e34e63505b4151e7a6166baa973583f5736eed36d4f7c0c559b23cf41c63417bcb696b4ac25ab42a745eb651fc091b07463d85becf86bfb7ea4b04533359c50c26a5139d010174c74b8b99bfa485aa7c74d13640399df8adde5942eab2fa3467b0eacbcd9aab849f403f6cda0014ef5934acee362aa766efc4e87382cf07edb1b817857275a34868d162c5eb866ceeb0a8f3c4e5e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T693 : Nat := 110764198096878249
private noncomputable def S693 : Nat := 332812557
private noncomputable def exps693 : List (Nat × Nat) := [(3, 12), (7, 6), (11, 6)]
private noncomputable def certs693 : List (Nat × Gap) := [(1,⟨rootShift (F693*1) 0x291b250d96017748b3414d0 2745 5, 42349837, 81777975, 163382486, 315493277⟩), (11,⟨rootShift (F693*11) 0x319363dc19fe3d0d9fde991 2747 5, 116312485, 305005919, 35800724, 93880143⟩), (7,⟨rootShift (F693*7) 0x3e257fda1f4c301b92218a6 2747 5, 2241817, 19074428, 38001594, 323335343⟩), (77,⟨rootShift (F693*77) 0x2579ca0411b9fedf2344348 2748 5, 9341013, 47998328, 60681998, 311811411⟩), (3,⟨rootShift (F693*3) 0x2f7714b589c546441ddc67d 2746 5, 30593746, 165922529, 48732999, 264299195⟩), (33,⟨rootShift (F693*33) 0x393ec144ba776c16e41a555 2748 5, 68096673, 83046929, 253517591, 309176006⟩), (21,⟨rootShift (F693*21) 0x23e15a90ee8336de6d8ba49 2747 5, 56967223, 213084288, 50230103, 187884281⟩), (231,⟨rootShift (F693*231) 0x2b45f4166e38c8869c3cabf 2749 5, 6921450, 150085453, 11697667, 253653447⟩)]
private theorem check693 : (certs693.all fun (r,w) => w.check (F693*r) S693) = true := by decide +kernel
private theorem sBound693 : T693 < (S693+1)^2 := by decide +kernel
private theorem matches693 : (certs693.map Prod.fst) = cores (exps693.map Prod.fst) := by decide +kernel
private theorem T_eq_693 : divProd 693 = T693 := by decide +kernel
private theorem fact_693_checked : F693*T693 = factorial 693 := by
  change F693*T693 = factFrom 1 0 (600+93)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_693 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 693) : factorial 693/Q+1 ≠ y^2 := by
  rw [T_eq_693] at hd
  exact exclude exps693 certs693 fact_693_checked (by decide +kernel) (by decide +kernel)
    sBound693 matches693 check693 hQ hd
private noncomputable def F694 : Nat := 0x15fe019fbabb044063de601c5e5d07159e9044e3ff93c5720aecbd337faee1363617ef85a9fc3b6837dde736eeab5b8767a0742277ae879570ea82074ca684050d6e99fd8dfe925c85a735104beda97da57be98d0694d518968a256512dc98b0555af4131967cd58458bc2921fb404a93452f2f3696491a0fd383d439e67d4b180efd3ee6218034c65a441e057e992c52bceb4a29283b10322d161ad8435b73bd34982b89de7be1e3c5ddd6741b08ba13fccfca45d96ae49238f6c1033b102448537ff61d9121bd7e65d99e3b52f437318e0a9ecf1aa1a6c6dbade09fa1760e71806cdc3c4b32171ea1c9f73adb3dcd367c2853fb830838be7f77cbe208975cb1f4dc35a550c447ed180e0f9857e2ed2de7a336a9e2aff6f22c65d4a30bff2c904d05e61378d21bf5128d1bbee97b7f90585c51e095bdf716e3e0a3621ac66077d2270c65d9d54fe18ba6665cf06390b1438b22bcbb4a56ce514666178473db0e266bf6fa8937073e15a45493bc343d31b2df77c8dfc11f35c1101b2efada65985f4fffa996dd4dfc4a93174d5738dd2f4104502c08b374ca20f1ba6ff0573811fa4bc9542a08c6938df66fd48343a7bee4a787f1778f22fb1c231ab7a0483c9da5b76d11f0702da2b84755c766ba2eded237a9b968ac7fba8a533837f3ad9121ca1f97d76007cce9a1a3a366ab672d385df94168dfe8080383ac656c58142b7b0c0814126c1b07aafff835f44487615c9935f138c28ce0bbd0ab6e0e84428ad5182b1c2588d354d7a0120313a84218b319d2b00e3c9b219252a4d611ead5345674a40fdcde2c31dfc2133646771563a37a1b1894a453c24437d94ea61f97c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T694 : Nat := 481636
private noncomputable def S694 : Nat := 694
private noncomputable def exps694 : List (Nat × Nat) := [(2, 2), (347, 2)]
private noncomputable def certs694 : List (Nat × Gap) := [(1,⟨rootShift (F694*1) 0x6d2d9775363dee6588e5bc1 2769 5, 18, 523, 19, 552⟩), (347,⟨rootShift (F694*347) 0x5dc69a63df44e4e146ace80 2773 5, 29, 74, 252, 643⟩), (2,⟨rootShift (F694*2) 0x4d335884ae984214b53efc9 2769 5, 396, 515, 203, 264⟩), (694,⟨rootShift (F694*694) 0x424f3b59951064f1d0bd10e 2773 5, 467, 592, 269, 341⟩)]
private theorem check694 : (certs694.all fun (r,w) => w.check (F694*r) S694) = true := by decide +kernel
private theorem sBound694 : T694 < (S694+1)^2 := by decide +kernel
private theorem matches694 : (certs694.map Prod.fst) = cores (exps694.map Prod.fst) := by decide +kernel
private theorem T_eq_694 : divProd 694 = T694 := by decide +kernel
private theorem fact_694_checked : F694*T694 = factorial 694 := by
  change F694*T694 = factFrom 1 0 (600+94)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_694 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 694) : factorial 694/Q+1 ≠ y^2 := by
  rw [T_eq_694] at hd
  exact exclude exps694 certs694 fact_694_checked (by decide +kernel) (by decide +kernel)
    sBound694 matches694 check694 hQ hd
private noncomputable def F695 : Nat := 0x3b88a27f2dd4ee6d5104c515ba2c58ea7ee6938974032ba4ad6c915f24f0d60acad30ff0c7b81152dd7307f19cf56e4df6e77b64c96d72b3c1076ffb0004f3818b7afe67f108d47b649fc8d33c22f67edd01e19849d552d6b5dbd93930a5d7827f7679268e99181258362ca7d83a3be17499f05a6519d38be3ce5349f3f6b6d4a7203e9318a259bc1658fef7f1d9876cb0c50877be733d2b88ad2562620edaea52d118c196c82d1a4f5414cc21269f765dd840f9e1beb213b2f650ae528f9400dd99c7c438cae731d01be59600740c2d526afe461e496583dfcfb5c39b4043d3be5d548d606a7622481310dcbb4d23a8ebbb0bce5c8c1f7f36e814b754d81d8aad40aee056432bdc1d0fc35cecf7a2ee92411f226e6f22dc098cbe6a4ad6e5cdda057d2ff3e619d18e92d54589f2bb21bc89c7dda1e32922284595a549825983d2d4832977778fa3418c11625e43a011ef05b3dbadcf57514f18d14dc851ef18f7c1286c5ec22f76bed5042e7858cd66437837080d3a0beb6c1f47dfbe0e3281340672639136dc47f28556bce0b1552a83051ce2f77648d292dae98f97c60c74b826f78695dd42155bb6385b13b1e5863dfd26d82e15ac4aca7e74b268cdd8416d7ed649498bd643d4e4d667387121975537bcdd69ae6b6a88744b27e5ec831caf2201444136c3ad0bc914fc290368999e7e002918ba8d4b9ff3691561470efece13b531cce189e5a0a280f3f4ece1690e97f8526c784a5dd4c1975bb5c42855f647e0c06eb6039cf30057a870c84603ff3bbe91fd12c6506b851913d3ecab1da5098e030a48c8772c4d835855310d33bb4e03eb0b8b808844890f30604cc310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T695 : Nat := 483025
private noncomputable def S695 : Nat := 695
private noncomputable def exps695 : List (Nat × Nat) := [(5, 2), (139, 2)]
private noncomputable def certs695 : List (Nat × Gap) := [(1,⟨rootShift (F695*1) 0x425b7519f5446af03c7dccc 2773 5, 233, 277, 376, 447⟩), (139,⟨rootShift (F695*139) 0x5a0db7a326cea0fd6a381e6 2777 5, 361, 391, 349, 378⟩), (5,⟨rootShift (F695*5) 0x76b41670c0091f4775f7ba7 2775 5, 457, 597, 284, 371⟩), (695,⟨rootShift (F695*695) 0x508bdf23918401c4a2f7b06 2778 5, 290, 327, 533, 601⟩)]
private theorem check695 : (certs695.all fun (r,w) => w.check (F695*r) S695) = true := by decide +kernel
private theorem sBound695 : T695 < (S695+1)^2 := by decide +kernel
private theorem matches695 : (certs695.map Prod.fst) = cores (exps695.map Prod.fst) := by decide +kernel
private theorem T_eq_695 : divProd 695 = T695 := by decide +kernel
private theorem fact_695_checked : F695*T695 = factorial 695 := by
  change F695*T695 = factFrom 1 0 (600+95)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_695 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 695) : factorial 695/Q+1 ≠ y^2 := by
  rw [T_eq_695] at hd
  exact exclude exps695 certs695 fact_695_checked (by decide +kernel) (by decide +kernel)
    sBound695 matches695 check695 hQ hd
private noncomputable def F696 : Nat := 0x664ebd96fda5d70196e4dab4cb7b2e3e211c40350e5a028911c3e21b97409b890d84bab27f381cf5bfe6b4e1619f7449024c92082e4ac6a48fec18e84278afb90e0b6086f45af4dc9ed6ade1b73b871bb7866b09d9ce5e2d87a41f6ba5fb93258152469587205e7a43a18be1026392e31857aedea68421296f639140e52a3d9ee18370dcc221a962f696d521eae4d816293a464df07827428bbe3e3e08b260479dcc1c09881814ff4d98e0dbc1ba0d40fc9e2ce0672ba2175c59aee2c77a2216ba0c13301f0f0ac12238fb13136a53930143d9bc10c9856a124f70b5438bd41028427e336a1b10426b382c86d9a24a2dd563e67e5dce3fb0dfc88cb6c42f8709989f8984dce0d20dcbbe6d7d5a02de318a65ae91935ead69095847929cf9185934cdbf828275e0c45484367586871308e82e27ded876fce0a06525cb7d8ec093bf1f339d63684dc5bec25b4c021c3cf4d850156e59873147cc79f906670878fd8987a2772876e3ffcf512882447d1368111d180f3d84a1221577e169c5cfbffb8c328756fb94c47a3391942019cb5e1f1a8350477ff9ba9f13713b35936e9dd66a2e1fae1b97af55be622e4f4e8faa4c071d60df15616463a6195bcf35eaec0e16f75ac422f621d03a751dd918658ff2cd9fe0943569602dafecb9c942a59dd2c7a72430714f30ad11d5698aaaaf725b482d5445f3f41c4a0925a942bd00af15b395f4a724b76f2508019092a4365a84b41674298aaa549973e875d7fcd33d6c0293e696eb946ce348b7cfab4682eab62645785768a2d7c7406bb5e0b96ebba5553624312b474a7572e2a14b542b7a31d0348b4502ba5610f2528a4b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T696 : Nat := 55064781072099113435136
private noncomputable def S696 : Nat := 234658861056
private noncomputable def exps696 : List (Nat × Nat) := [(2, 24), (3, 8), (29, 8)]
private noncomputable def certs696 : List (Nat × Gap) := [(1,⟨rootShift (F696*1) 0x329e89d382aaa758a1c112e 2750 5, 14186648516, 63069288825, 43803222489, 194735076964⟩), (29,⟨rootShift (F696*29) 0x25995c54d9dadee7e7bbb86 2752 5, 12492234902, 47481041045, 56661712697, 215362353282⟩), (3,⟨rootShift (F696*3) 0x3a733b331502b61e576610a 2751 5, 13269825693, 15698533015, 190913918410, 225855901993⟩), (87,⟨rootShift (F696*87) 0x2b6a68bde2b5ec162e9815a 2753 5, 157417755501, 186098870297, 127411399517, 150625432548⟩), (2,⟨rootShift (F696*2) 0x23cb120376821a91a5636ef 2750 5, 151143948053, 200598712843, 26361506397, 34987072390⟩), (58,⟨rootShift (F696*58) 0x352c50cb487fd68f18d8645 2753 5, 86086385806, 232410158923, 27560106877, 74404898745⟩), (6,⟨rootShift (F696*6) 0x29549a2f49da62624f62abb 2751 5, 8714049752, 13471551073, 148562555081, 229671404831⟩), (174,⟨rootShift (F696*174) 0x3d6625ed6c82fbfb8388b7d 2754 5, 13720478846, 98317155093, 24382377607, 174717371575⟩)]
private theorem check696 : (certs696.all fun (r,w) => w.check (F696*r) S696) = true := by decide +kernel
private theorem sBound696 : T696 < (S696+1)^2 := by decide +kernel
private theorem matches696 : (certs696.map Prod.fst) = cores (exps696.map Prod.fst) := by decide +kernel
private theorem T_eq_696 : divProd 696 = T696 := by decide +kernel
private theorem fact_696_checked : F696*T696 = factorial 696 := by
  change F696*T696 = factFrom 1 0 (600+96)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_696 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 696) : factorial 696/Q+1 ≠ y^2 := by
  rw [T_eq_696] at hd
  exact exclude exps696 certs696 fact_696_checked (by decide +kernel) (by decide +kernel)
    sBound696 matches696 check696 hQ hd
private noncomputable def F697 : Nat := 0x1b6280e7a445f0830db8ecac55a636d628d73b8ae506e44c6c002d290ea0d89f44b3f59d9b04c38c5f921b772a3e169cbce580c833d1a86aa09826fde8dc3cefc9c75b7e367951a58eeb39254774be8e0c302f9fe15268d96a39a2ad7746166190bb0f191d5fb433e028bb00ad8b7c7a0578c28817a9706da67185d312a8c929ac0a6c9cdb1d33e1955b145b1802cf5c0d514bd3f1a1d508680d119c5acdd046dd05376ce4b255b178f8746c8b05fff5e37a9a5623ee7a09088383a0b91104017a53a26ebd090280525d3565a453b34ca59bd20b3900d0af586ea678a439a20b93f438dfbf36283e43d352e762b9d3d96fcf0ccaa48b96b2924da5a7d9f440e6ca196735e2c0017e7bf49b443e5312d6c15656f29493102b7a76eb516d22181ceb6fa3eda7145783fe98a1e6c55dea08390f67fe6303a74cbe8b0b129055febee92c320afd6ba270f24ce7da2b992908561a71562d2ece2682abb3eda4a8ee717db20ad5b1ad0b826cd21bef7e2065fd49265982551a89c1e050f4f5ea73b15dde78269dbddea76ff79b261b57c9dd73be3a9b8e4d1ef0a7cbf3fcfbb0bc882908b5c3abebfaaf594bb2bc1624c0e23921ad3d368483efeddc42cda9597f0385cdcce6fc44ed5d0ae76599a3e4ab180740d3218a76770f2f46c34d766aa1e160226e5b2f66c0bc970565b5ecd1cc21c076fc52f7fd7142a9db1ffbb81e85e850ac48c26d5fdee3ebc4e3281e7c2a1d89dd7e18fa4678c3c1b4d321680ed13240c01320f69ad95f3ced5c0d71ba7418ca34af4b608650af2258fc08b2d877faaa3383f1e69066c5213e6ddb84b0c545795ab267437ef6524fa26d1da4f5c5f67a0c780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T697 : Nat := 485809
private noncomputable def S697 : Nat := 697
private noncomputable def exps697 : List (Nat × Nat) := [(17, 2), (41, 2)]
private noncomputable def certs697 : List (Nat × Gap) := [(1,⟨rootShift (F697*1) 0x61d6f9e68067352544844e7 2783 5, 485, 693, 7, 10⟩), (41,⟨rootShift (F697*41) 0x7a3d71a64810b60f1037835 2786 5, 5, 66, 51, 673⟩), (17,⟨rootShift (F697*17) 0x5eeb22d687a9b49edb7f5b8 2785 5, 27, 227, 59, 496⟩), (697,⟨rootShift (F697*697) 0xed2e332c0eca77bffa9edc2 2788 5, 361, 542, 363, 545⟩)]
private theorem check697 : (certs697.all fun (r,w) => w.check (F697*r) S697) = true := by decide +kernel
private theorem sBound697 : T697 < (S697+1)^2 := by decide +kernel
private theorem matches697 : (certs697.map Prod.fst) = cores (exps697.map Prod.fst) := by decide +kernel
private theorem T_eq_697 : divProd 697 = T697 := by decide +kernel
private theorem fact_697_checked : F697*T697 = factorial 697 := by
  change F697*T697 = factFrom 1 0 (600+97)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_697 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 697) : factorial 697/Q+1 ≠ y^2 := by
  rw [T_eq_697] at hd
  exact exclude exps697 certs697 fact_697_checked (by decide +kernel) (by decide +kernel)
    sBound697 matches697 check697 hQ hd
private noncomputable def F698 : Nat := 0x4a73d880f6a0f360fa9b6fbb4ac19c56dffc04c7aa3c4d914a8117c1164b30907efae0441bc1d3bedc260dc4f584241f34dbc8f9f98c425dbbb0f73f4150affb3b6aa5b55e98d0485950449e59f52e1fab1af458444bb8747933e8a4a2646dc6375b6609bc28e3f154538ccaefaa6643f265d341a35e3b8307672bb33427d76aaf301e1742cb8388fa654ac037b6cd92e269db5cc72d939f05cfdfebc02cb4b0d213fa3f89861795665e866b64f1e8d74e5d1453ff32fa3318542528571aca4014b721eab08a129e4cac3ec32798e27a7976e3769b3325645ac903b2a3b3f075ab69a2961fc3ac9e277b2c2c59b19cb97a1462457c7c0479ecc7b6ba70a48c66592e33d95db61f7a3df9ddc555d43ce55f0b2c5ff8ea2c32032210dbb87a88e5373d44ec55f806718d84ca2d1b88f1044eac9a80b6ddb83436496142769b26efcb20e7335c3c13daafe3e8fadba8bdf7401c6a6823b88230606d8c798956cbcf88076b3c83cc5629f7c4a69c9ad93a019d67b400fac57fb060306952c1c7aaa80e76853798f33a90ac74f366ae00ef561c7acc5d88c0c478389b246f1f0d4b4dd4b0c06a168f520a3e98dce94f187775472ba647ff81937cdf3898a2e14a7a7846fa5ebce77e5ed5deb521482498ea7d32c04e4fab1f993f62ad88738bbfebd353d83aae52394ec231a9f759bad1500b3287b66132110ec76d5d57cccc18b64f025bcad5ca19a6861d553be8c2ced3fd71303ed0ffb97042a7eddb8419f237c17cb9c86e75596cef9db4e66cf16ed6e9155943c2e3c597ad55df686c4ceaff0dc3a2f8929e9b47d1a7d41232fe08d065b2f94a498e1ca17733f4f2d682aadc8919f5ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T698 : Nat := 487204
private noncomputable def S698 : Nat := 698
private noncomputable def exps698 : List (Nat × Nat) := [(2, 2), (349, 2)]
private noncomputable def certs698 : List (Nat × Gap) := [(1,⟨rootShift (F698*1) 0xed59bdb857c09cd6190191e 2788 5, 125, 358, 147, 421⟩), (349,⟨rootShift (F698*349) 0xcb4805dce37c3900335cb3b 2792 5, 237, 626, 92, 243⟩), (2,⟨rootShift (F698*2) 0xa7d50a06ac8dcf77b9d5d6f 2788 5, 212, 487, 175, 402⟩), (698,⟨rootShift (F698*698) 0x8fbdda63e79ddf286d7a05c 2792 5, 490, 599, 499, 610⟩)]
private theorem check698 : (certs698.all fun (r,w) => w.check (F698*r) S698) = true := by decide +kernel
private theorem sBound698 : T698 < (S698+1)^2 := by decide +kernel
private theorem matches698 : (certs698.map Prod.fst) = cores (exps698.map Prod.fst) := by decide +kernel
private theorem T_eq_698 : divProd 698 = T698 := by decide +kernel
private theorem fact_698_checked : F698*T698 = factorial 698 := by
  change F698*T698 = factFrom 1 0 (600+98)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_698 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 698) : factorial 698/Q+1 ≠ y^2 := by
  rw [T_eq_698] at hd
  exact exclude exps698 certs698 fact_698_checked (by decide +kernel) (by decide +kernel)
    sBound698 matches698 check698 hQ hd
theorem band_689_699 {n Q y : Nat} (lo : 689 ≤ n) (hi : n < 699) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn689 : n=689
  · subst n; exact exclude_689 hQ hd
  by_cases hn690 : n=690
  · subst n; exact exclude_690 hQ hd
  by_cases hn691 : n=691
  · subst n; exact exclude_691 hQ hd
  by_cases hn692 : n=692
  · subst n; exact exclude_692 hQ hd
  by_cases hn693 : n=693
  · subst n; exact exclude_693 hQ hd
  by_cases hn694 : n=694
  · subst n; exact exclude_694 hQ hd
  by_cases hn695 : n=695
  · subst n; exact exclude_695 hQ hd
  by_cases hn696 : n=696
  · subst n; exact exclude_696 hQ hd
  by_cases hn697 : n=697
  · subst n; exact exclude_697 hQ hd
  by_cases hn698 : n=698
  · subst n; exact exclude_698 hQ hd
  omega

private noncomputable def F699 : Nat := 0xcab583bb8d8a7bb84396c705d8d4522e10904302e4badb685b4a620dcbf2d6d408e06b14cffdb4a909a51cd356588f3c155ba465fcc608724e27e0cdd1a46f292154a5d5b5e905698383912a662c077353a43b62b37dcb8f1bf672258dd8f3f72c160c95afd20243c0edaa0f820e6c77331195afa9121d2a9fd8cd393ba9627d60c9ea30c321699f3785bdadbc507812f7797e8c75cd6387d386cd5ff0dfe62b26a35bf1e672ada86e3afc28bc6c9271fcff3e556d74092caeb5424e692c75a3ffa25549be900165f16df02b0ae94fdb7a0224791968052e9ae8920a0decd0ad0e31f00d7c9b4bb254de00406b4d3e42f2a8b916782d31b42d837038427e5c97184a57de57f67ae8f900c6c10ae70205b822371869c781d11dc893ffe26bf8fd1fcfbc9946ca757b0f5e201237ad89a92b605e0b2f0b5003ac171d0b9faf6f107b4f879c20e8c45117e59a869b556cb876c9854dad4ba8bb7c02e4c4034d19ba8c67617d9758714196c8934aeb8757cd84b1445c827ad522d0b1c54e5f43ef08273d8d595ec7139cffc022598c3c9527786cb68bea4a0c4ca79fc313d5510211a29bf284756c3ea107f85ab3f7209826ac54c6f13312bb5ca7550151078dda3a58d35dec0fe482a6b2356278d826c5416d751260681bd159a14eafb1aa5573017f1432c4559a06c832b861463e62f6a44142ff917467f40265166ee52a1b3f9c009a117866532bc1e01aa1ff26091bcf3750c667714adf3fd3f0291b6a5fa90760d26e41a9844e24159dd13dfb9e2c5e1337df8047423c2b8592c9abac224f7a64101aa0baa5c1ffd9ee12b7b5dbd4ec54dd504ed2dc0a5cf4a47f4e46dd6307c0bbd5900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T699 : Nat := 488601
private noncomputable def S699 : Nat := 699
private noncomputable def exps699 : List (Nat × Nat) := [(3, 2), (233, 2)]
private noncomputable def certs699 : List (Nat × Gap) := [(1,⟨rootShift (F699*1) 0x8fd8340163fc1e5f696f6d8 2792 5, 541, 582, 607, 653⟩), (233,⟨rootShift (F699*233) 0x96c6f0ad27df39f283a6e08 2796 5, 241, 435, 282, 509⟩), (3,⟨rootShift (F699*3) 0xa618ed5cde93e209c5f21fe 2793 5, 439, 637, 51, 74⟩), (699,⟨rootShift (F699*699) 0xae1a378ae335ff257b3c912 2797 5, 493, 686, 258, 359⟩)]
private theorem check699 : (certs699.all fun (r,w) => w.check (F699*r) S699) = true := by decide +kernel
private theorem sBound699 : T699 < (S699+1)^2 := by decide +kernel
private theorem matches699 : (certs699.map Prod.fst) = cores (exps699.map Prod.fst) := by decide +kernel
private theorem T_eq_699 : divProd 699 = T699 := by decide +kernel
private theorem fact_699_checked : F699*T699 = factorial 699 := by
  change F699*T699 = factFrom 1 0 (600+99)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_699 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 699) : factorial 699/Q+1 ≠ y^2 := by
  rw [T_eq_699] at hd
  exact exclude exps699 certs699 fact_699_checked (by decide +kernel) (by decide +kernel)
    sBound699 matches699 check699 hQ hd
private noncomputable def F700 : Nat := 0x7bccf716a132f97775cfec8fa663abf2de633baa48c008e72637e992619037cecdff386854f57de2db617ef3d2c6e436a6bfd169a764b2017956259fcbd2bd441f9e933376cd5f1bc535f2cc57694db013ba85a19a30108f440f775de5251347411b67d0ebab5fb01dc3c8d07ffd66576de7112d6992333cfdc3d4589532d529de687191b3ee8fc2e3c5665074876016c31f61b4f0e21df1736422c7b111dbf9656108fcabae42861e0d64614acf76ee7cd53eaebcbc4afbfaf2a2d4c0c2fdd3d6f98c930d976075558a2c0a621ae1f6094da1f6d4a6ee57cda71b83f03fb3baa26dc0b04d7c1777fb188212b65a012b40573e2896af5e79c2a5af76dcd3863d86d6f4f1ba03b516898ae7a320590a7c8ac107062f89e240507912996bb4635a58fa438b899913ac780be10c729f481b1427e3a5a65af8e003b00622265e2958eb934963ebcc29cdc4a850aff9a9efaa1cce4ccefdd13b62c0b7dba92555904226e625603b5532e6f0be069c1dc0b9a1f9e2f107a00436f0b92d472b918aa13c066b2038e74602705a808bb851db0278f33996b0c0f2cfd5cd1ebd2f3502d6aa3bb0ff3d1b3d1b38f07f6f46eec5f2ef865c3fd2d1e399c6af759bcfa8dc6a4ee5cca1eca2b489e9e4da4d7d6349b695fc6834994268330cea23758a535898a2523c924ad8a4b4ba250b9f3197c9e175bc3fe33752c524a432b9dc0b947b41a6738012265c42aa0f45c1a684a1f1d4bf5bc6b4de791733a1d242a2420c86ad28bcc82ed24a09403f7e8dfd49f87b6e068b2fc14877a78b88a43cf880511553d38c0d99762c4007e37ffc58bea0adabd31280ddb2ae9ca0d296a7519efcfb10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T700 : Nat := 40353607000000000000000000
private noncomputable def S700 : Nat := 6352448897866
private noncomputable def exps700 : List (Nat × Nat) := [(2, 18), (5, 18), (7, 9)]
private noncomputable def certs700 : List (Nat × Gap) := [(1,⟨rootShift (F700*1) 0x5c082c2fbe0d05a185b892e 2764 5, 2616168540464, 5858055654283, 1644355141347, 3681996700300⟩), (7,⟨rootShift (F700*7) 0x4591d1027c3060c4829657c 2765 5, 4245288845821, 6225381841562, 1056202579052, 1548837922563⟩), (5,⟨rootShift (F700*5) 0x5250dbe780e7c43f9252150 2765 5, 2063520185240, 2921503414713, 4264455258457, 6037556932366⟩), (35,⟨rootShift (F700*35) 0x7c732b0e6b40d749e5a9bcc 2767 5, 3426659452154, 4111040923141, 4484817838313, 5380537495358⟩), (2,⟨rootShift (F700*2) 0x41138ecce384324c09e8e95 2764 5, 773314497100, 1223184081371, 3713910769731, 5874448946972⟩), (14,⟨rootShift (F700*14) 0x6262e24b1e62d13969fae55 2766 5, 4048805421313, 4807206532221, 2340301788203, 2778674910974⟩), (10,⟨rootShift (F700*10) 0x746985e329e5305f68d08b0 2766 5, 5283862649605, 5290157387409, 1182858444994, 1184267600429⟩), (70,⟨rootShift (F700*70) 0x57ffd5787456ea8637569be 2767 5, 410689503533, 5845121507772, 306243466765, 4358597575063⟩)]
private theorem check700 : (certs700.all fun (r,w) => w.check (F700*r) S700) = true := by decide +kernel
private theorem sBound700 : T700 < (S700+1)^2 := by decide +kernel
private theorem matches700 : (certs700.map Prod.fst) = cores (exps700.map Prod.fst) := by decide +kernel
private theorem T_eq_700 : divProd 700 = T700 := by decide +kernel
private theorem fact_700_checked : F700*T700 = factorial 700 := by
  change F700*T700 = factFrom 1 0 (700+0)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_700 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 700) : factorial 700/Q+1 ≠ y^2 := by
  rw [T_eq_700] at hd
  exact exclude exps700 certs700 fact_700_checked (by decide +kernel) (by decide +kernel)
    sBound700 matches700 check700 hQ hd
private noncomputable def F701 : Nat := 0x10246e58d4263230391344ee9e9fe9ab26a4ee9a2bca9d57a037368670619a014d5c11c1e6b4ff553ad62e1e74a1b1df33fe1909c094fa7973f5d604efe8b991fea10f7b987abfa6d6d91f821293807cb29e2191398ad8c4cd2881a0d7a913f7a629086a714906979e56d0e09b02c04167c7af27cd9007081d3d937852d4c60be339120be09578a267f044c7d8e10f192202f0380471d78387fab1fab67635c3b6cfaaebfcbca77086c1613bb65ca635be8ced14d61d719f85fafdf0fbc3e2aa1d3b5971716b580f1cc923883fda05f906e79ca107084c961593904324508ffeaba449b503c32a6d14cd52b5bd080b9afd6b5e2a38747bd75d8b5b2b8805ce5ecd1a538cb8c8e6050e0aa9cf4a1200e8a34094813d19e80fb49143ede322347b086f875203926dd61b70675e6f7557684770609d83bbdd311a8d739ad50ecf011a18da1daa29978c419a28b69af016fdedc79b4b190be03795102215d3fe4aacdb3219686506e7fd6b93e58cf5fd20cd55b4c9e87f63fff3f69cef2c7b2ef8fe1aae6bb9afaff19b23b6c073aa76381046a492d944add9c7a323f37385b25d494843a45f8cdd38418c8b0e915fdb5fc2d0caff4279fc5e62aef80934b33ceaab2d44ce15b49d558e33081638f91c4afe1b579b8df02fb70d60a4a861a7b8c345738cc87b02c01a4559847bbc33d23192d9dd982d9c7fd89eb4561b09160c164c05bd18e6b1c8b676e582a25c551aca8df9bb76442c3b603695087bf10cd574effb6c4d3ec072b7682f2649762bbeb8b282c0d66c5218009c6041ed290759e03dfe32864febbdd17b4dad9f51217237fda8c4298af20f6e5782467b01b50c62bf96d2677a59d0dfc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T701 : Nat := 701
private noncomputable def S701 : Nat := 26
private noncomputable def exps701 : List (Nat × Nat) := [(701, 1)]
private noncomputable def certs701 : List (Nat × Gap) := [(1,⟨rootShift (F701*1) 0xfede7b457db595d191e093b 2807 5, 6, 25, 1, 4⟩), (701,⟨rootShift (F701*701) 0x9a0535a47d3e257b5f187ba 2811 5, 8, 15, 7, 13⟩)]
private theorem check701 : (certs701.all fun (r,w) => w.check (F701*r) S701) = true := by decide +kernel
private theorem sBound701 : T701 < (S701+1)^2 := by decide +kernel
private theorem matches701 : (certs701.map Prod.fst) = cores (exps701.map Prod.fst) := by decide +kernel
private theorem T_eq_701 : divProd 701 = T701 := by decide +kernel
private theorem fact_701_checked : F701*T701 = factorial 701 := by
  change F701*T701 = factFrom 1 0 (700+1)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_701 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 701) : factorial 701/Q+1 ≠ y^2 := by
  rw [T_eq_701] at hd
  exact exclude exps701 certs701 fact_701_checked (by decide +kernel) (by decide +kernel)
    sBound701 matches701 check701 hQ hd
private noncomputable def F702 : Nat := 0x9b486be4d940f38793c0a76db478081dca6a7e29f73473f0f7aba459659841fcc730b97175752f5e571b17127828d787ce5c433ca005731cdb2dec9dce45683472b1647633b9fbd60f95ebf48db8f87ef73e23881a223fdf1aa4cfcde90ea04592a58085ca30ea33a81d710b655545978192542d04f609672f16ea939a9dd8cb894325c360921ee8a03975299906b25fc283e2cac17be9b42af18f482ac6ae03270ae88113c0feb2fdfd5a089777a8d7fb76eb24ac201fb02eb32023b1fc1e6ce01191a4db6e357c78005c3231d0385e86c79005a1ce8e9a71d6403bb52d7d20187134723c15a0d00e052464ea416a18e4d279fb9192edd000798a59c1b2d0169c69fe1c080a3b83b703ebda0186d16a9f133666ff1b666217b9702b5d13e2fefb4223c5e073afd8aa6dcc0c32db032b8c8d7e1faf0eb6133a42beb083d411b9273084a3d82851d4ded0c333b793a0518630b48c88e101f984d0d92dc0aa9990e068f322ab41f926b82544612afd654f5ffd53643d2a32b26b5cf1ee0aa304fdabcccbdb52fcacb480e51d5993ddd40a35a878ca1491389db50920026c4b2d91bec25dd9f7276e715ae5dce4be315fc249de77f600eba40cc35151c496656593ba5fb0cd10dbf258e065c865ad8d091f7bde4c78fc73b74bda73904e3b1bef8cc6721d104302795be956751914202506ddfb2865f36fe8ded78c595e5c62de1756cb25f0fcc1fef6422cbadebd75ad2300e0640fd85ccf8315742585a8453162fb311d9e7184dfdca76c861ea43dd3f866663d0edcd72ed6428e594c2264a52ac85750b66b3b84b37016ab9ab497b26c5061b989adebfa13849841cadb7a1642e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T702 : Nat := 58978931052887534797056
private noncomputable def S702 : Nat := 242855782416
private noncomputable def exps702 : List (Nat × Nat) := [(2, 8), (3, 24), (13, 8)]
private noncomputable def certs702 : List (Nat × Gap) := [(1,⟨rootShift (F702*1) 0x522cb95c93b91cce4520619 2778 5, 6838577831, 30177373306, 51674732561, 228030993215⟩), (13,⟨rootShift (F702*13) 0x5b2a26625404df0302f5949 2780 5, 32277315380, 63805786597, 98673415193, 195057575219⟩), (3,⟨rootShift (F702*3) 0x5ee31dda067c11958138982 2779 5, 22581817631, 33023691315, 145251435129, 212415963814⟩), (39,⟨rootShift (F702*39) 0x69449305322745c7a1a0e31 2781 5, 109482392243, 213390538958, 23495385225, 45794513743⟩), (2,⟨rootShift (F702*2) 0x74366ba4f9e9c28858f47f5 2779 5, 88190201851, 104815319233, 151634489268, 180219764393⟩), (26,⟨rootShift (F702*26) 0x40769067a3c0eec67f621fe 2780 5, 34933078585, 61581658622, 111467515463, 196500130041⟩), (6,⟨rootShift (F702*6) 0x431869cc77300f34c36bcbe 2779 5, 6735034813, 13459545078, 119399840126, 238613099279⟩), (78,⟨rootShift (F702*78) 0x4a6f85066f80eb644354a9a 2781 5, 5383725499, 23818001801, 53461805508, 236519001593⟩)]
private theorem check702 : (certs702.all fun (r,w) => w.check (F702*r) S702) = true := by decide +kernel
private theorem sBound702 : T702 < (S702+1)^2 := by decide +kernel
private theorem matches702 : (certs702.map Prod.fst) = cores (exps702.map Prod.fst) := by decide +kernel
private theorem T_eq_702 : divProd 702 = T702 := by decide +kernel
private theorem fact_702_checked : F702*T702 = factorial 702 := by
  change F702*T702 = factFrom 1 0 (700+2)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_702 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 702) : factorial 702/Q+1 ≠ y^2 := by
  rw [T_eq_702] at hd
  exact exclude exps702 certs702 fact_702_checked (by decide +kernel) (by decide +kernel)
    sBound702 matches702 check702 hQ hd
private noncomputable def F703 : Nat := 0x2c23a97c920caa268470fd0368931b55e3ef8e8f039e1a793a33d532b587a6073df6acc9f865f485e6e345d9dc4de147e2a492ebfebd0dedea15a1556d1456fb929e58f4c595667da249dfed7e025d956d4aac567c70f30b966ec7aa6e61badcf46d1088b8daf19a15353353e7ad5a020c08952b9962849d9f0b659aa7112815a1c19610ca3e7e348c1c8495bf85481052615c3f746a4da00624e89daaf3085dfba3e96f3e47ea66e9f6ca105963376d3a60eb6c9d08f5d83672b8b080f25955458c0b8fe6b5b00fdaf2853220477f41a664caeecf2422b0e2e0f76bfbfed39d74ffc5d85f5095fe051991b3eb359053524cfaa8816b6a8fc34294ca61474bbc55233a12b3d26bbec2c03c61db2491919b3b2c486ebae2ff67c501b81c859cb84875209363dde4917ba6340130a97f3518b687802f60abe4bda4b079a66507b8376fb17a1f3173220854f8499847b515066c61c5d6b2706345acee45a06fd8bcb3820772f8bafbdb9bd898e5148815a98b5465b771fac2d19d08fb7a7c2d47d2ca65880090dc4f66a06de9bca3a8aae0257194c2f45c80656049bfc4f76406f8f890c9f3bc294af5fd7c5672dd32564867000e8c28cb3b396dd5c6ce2d30906388cdbad524c369bbe73e837aa775167e1a7f2b459e70208b48eabffb58765bfa79166baaeb58dc976eb7f299f8e86d1fb662c7f68d167216da3f47eda66c127706df53a19e5a233f327ba47c6608e3fc1b970529f03ddc86c60a5c138961fea822b032d1d7f39456cb5f2b560bec4921673b30a48e01b1c2e5f12c463d53ad0676807c9d9708f37e010f3562342e215b4e72abb5e873d0e51d8019c6a0dcdb80557a532e91947b71800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T703 : Nat := 494209
private noncomputable def S703 : Nat := 703
private noncomputable def exps703 : List (Nat × Nat) := [(19, 2), (37, 2)]
private noncomputable def certs703 : List (Nat × Gap) := [(1,⟨rootShift (F703*1) 0x9a214874a0f1432ee9c4413 2811 5, 265, 367, 278, 385⟩), (37,⟨rootShift (F703*37) 0xcab5e6233ba6fcc8c8b9c3e 2814 5, 85, 229, 219, 590⟩), (19,⟨rootShift (F703*19) 0x8d707c75b5b1293e106a18e 2813 5, 172, 177, 585, 602⟩), (703,⟨rootShift (F703*703) 0xba051b90128dcdc67c1f709 2816 5, 3, 4, 526, 701⟩)]
private theorem check703 : (certs703.all fun (r,w) => w.check (F703*r) S703) = true := by decide +kernel
private theorem sBound703 : T703 < (S703+1)^2 := by decide +kernel
private theorem matches703 : (certs703.map Prod.fst) = cores (exps703.map Prod.fst) := by decide +kernel
private theorem T_eq_703 : divProd 703 = T703 := by decide +kernel
private theorem fact_703_checked : F703*T703 = factorial 703 := by
  change F703*T703 = factFrom 1 0 (700+3)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_703 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 703) : factorial 703/Q+1 ≠ y^2 := by
  rw [T_eq_703] at hd
  exact exclude exps703 certs703 fact_703_checked (by decide +kernel) (by decide +kernel)
    sBound703 matches703 check703 hQ hd
private noncomputable def F704 : Nat := 0xc503ec66b19d1af1d1bda601500a49760de2a0ef4dcd6d23bca573bbc9decf9deced7edea5f28d3c2e4f0d98780e79581f57f90dc87be8a4a4438e84b70492d031ad3cc11cdba0b6e80428c6ac5983bf139fc2358effb388c9c8a2357f32cd6f708df7d330862167b00d10108c214b6076bc9200fa80c01736e4d194bd0f52cba03ed8cce4437c9dee83585720d5b6ca44996d0d26e256815d656d31695306025ff179695f48d4a394c54541beb151831fd607c69920b7d31081e8da5281fd260d5fcc3013e5d8498f305d3340b05c226a362f157dfa83f39fcac5d44d1df57317a47191a403c4e183aa719e61878ae437f68963b2320d8a5f314a7f82cae45385482ff6b2494bbf43564d44f844e3b362122618ca3db0d9b71ab819b4435e5d522a441b667ce08ea401a950bf89e2c524fa010cbfd4354fcdea7e8a9a30be9769491aa2a6006f981aa3619cba73d9d846e81a0fff1ff04a1cbfbd01de70087fb5cb0586d479a5bff9ffb917db4180c414a657e00a6486a5a6e96da30fa8754d0e3709ce23acf3fcc2ba529a301381f25e42f1081bbb2e30bb6c6760a72dee950def5a22e5e65e99e357c54d04633427b9c6e6a2f65551321f541999a148a3cdb2548d9b9a02f9c16adeaafcf5b68c3e4d7fd07b336403a6247057c4aca480409ac1d932a93306f5ad3e78012bdd7e059ef78bf60c950cd75b71785b3c1535fc0925c2cb845a76f83de6d329dfeeeaa849d4535da2e55c3a46cdb989550646a92e9135537aeb24761cbaa19f1b94135fbb9b5730db0f2d15a03f239f8d70b115187dad698d961d3d408d0316267433037ffa1f986aa59019a49c367e2c83e011df649e38ebe8dd5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T704 : Nat := 85705484427837046784
private noncomputable def S704 : Nat := 9257725661
private noncomputable def exps704 : List (Nat × Nat) := [(2, 42), (11, 7)]
private noncomputable def certs704 : List (Nat × Gap) := [(1,⟨rootShift (F704*1) 0x91e8853a555a60eb68c4874 2792 5, 1267207805, 2138337252, 4379216078, 7389664771⟩), (11,⟨rootShift (F704*11) 0xaff8d5a9d0df2924c4e6810 2794 5, 3186738278, 5553739123, 3675090771, 6404823244⟩), (2,⟨rootShift (F704*2) 0xce5870e352ea202e909a4af 2793 5, 7145756919, 8595241079, 3673889957, 4419121758⟩), (22,⟨rootShift (F704*22) 0xf8dcac42a8f368bf6e034a5 2795 5, 2494163225, 5756853068, 2273571657, 5247699043⟩)]
private theorem check704 : (certs704.all fun (r,w) => w.check (F704*r) S704) = true := by decide +kernel
private theorem sBound704 : T704 < (S704+1)^2 := by decide +kernel
private theorem matches704 : (certs704.map Prod.fst) = cores (exps704.map Prod.fst) := by decide +kernel
private theorem T_eq_704 : divProd 704 = T704 := by decide +kernel
private theorem fact_704_checked : F704*T704 = factorial 704 := by
  change F704*T704 = factFrom 1 0 (700+4)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_704 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 704) : factorial 704/Q+1 ≠ y^2 := by
  rw [T_eq_704] at hd
  exact exclude exps704 certs704 fact_704_checked (by decide +kernel) (by decide +kernel)
    sBound704 matches704 check704 hQ hd
private noncomputable def F705 : Nat := 0x2bd3b450c79d048e53dc611669a6c2887c120c0f1ca5fbc4a4202f8eb563c28b5d2515e9bcf20ba7bd50352012ad8b85005e65ef01786fe6f5a3eed69ba40bc61ca2b12ddde30ec7686c64ae78bd1e6126f686ff5168748a4ec17ec75852b9bc26a2eceb01933b198b79227602db987e59c0abece03de49f839ec8550674509bc9eb3a70ae042d08ecf4d588a784c760403433449354dd0e36b64af653e6c913ee5a362b2e403b41fa9a3c68dd8dc46a7f23a8061de6a906b102ba7fcf7aaa3d4d8738c6c4314a1114ac20787882cb19aaa3f47932bfbc3bec7c84da81ba4bfcbbd79b7d9f1f5203ebf9e5e5fabfe86b9eede287c9fcd92e752c3b9b5d35770103a88227d90ff9714b40b2312d70258836ebcbf7b54f260eee164518c6a01c81fbafc85a5ca1a9ea242a23296f3518d1be3c101fde7c6d477d7492d2c5b9c3ded3b41cc5badd6c28b919baa75ee83c3f2d5758b5240124944b74bb583a06b2038d548c203787a5e278af5cb03a1b277a75ca55d87a055bea964753bb0c7cbcfb9e02839c9f4658feadadd4be96feabe05505fdf016cf2267b1156276d2fa2c4bf380e88a918bb2d48c36f42f031aabbd3e48873af777016b21e8ba017c041dbe5c2618637b035f172a56003fb185c8e33853bb6bb39f703763816b6bef27c3ef0590e6a48c0c29e034d1e86880b44f804cdcaaaa79af76003d92cca7f15584b58bef64a53861f354d24759038109ea93727fe7a134b2a2743d4939af694ed9150b213894d335acfd55389e1be7be9e43ac7bd9233b9ad28672e104e823224460487f9dedcd8956abd26134cf4191e21209e7774f00e98e42936066cf3f299471973887bf70e9c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T705 : Nat := 247033850625
private noncomputable def S705 : Nat := 497025
private noncomputable def exps705 : List (Nat × Nat) := [(3, 4), (5, 4), (47, 4)]
private noncomputable def certs705 : List (Nat × Gap) := [(1,⟨rootShift (F705*1) 0x9aada163a925cd5314d6cf2 2811 5, 139749, 401014, 133510, 383111⟩), (47,⟨rootShift (F705*47) 0xb47f43a2e82f48c60863430 2814 5, 441889, 484117, 25104, 27503⟩), (5,⟨rootShift (F705*5) 0x8a593285ba705bc397dca21 2812 5, 93040, 420079, 25039, 113052⟩), (235,⟨rootShift (F705*235) 0xa17108952cdcfd6866fa976 2815 5, 332489, 485753, 75614, 110469⟩), (3,⟨rootShift (F705*3) 0xb29b67b9634aafaf204fcdc 2812 5, 3425, 8872, 188458, 488175⟩), (141,⟨rootShift (F705*141) 0xd06b8d87d6b313128ce589e 2815 5, 119427, 130832, 377360, 413397⟩), (15,⟨rootShift (F705*15) 0x9fc041c103eabb56646d69d 2813 5, 196908, 386129, 137249, 269140⟩), (705,⟨rootShift (F705*705) 0xba6aa8426aa2eeffe83e9e9 2816 5, 2807, 218984, 4506, 351529⟩)]
private theorem check705 : (certs705.all fun (r,w) => w.check (F705*r) S705) = true := by decide +kernel
private theorem sBound705 : T705 < (S705+1)^2 := by decide +kernel
private theorem matches705 : (certs705.map Prod.fst) = cores (exps705.map Prod.fst) := by decide +kernel
private theorem T_eq_705 : divProd 705 = T705 := by decide +kernel
private theorem fact_705_checked : F705*T705 = factorial 705 := by
  change F705*T705 = factFrom 1 0 (700+5)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_705 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 705) : factorial 705/Q+1 ≠ y^2 := by
  rw [T_eq_705] at hd
  exact exclude exps705 certs705 fact_705_checked (by decide +kernel) (by decide +kernel)
    sBound705 matches705 check705 hQ hd
private noncomputable def F706 : Nat := 0x3920e9d13acc14134fc344baeb33231ddd621accae830039a1115064b2efd46545edd228d913c7d8672aa77764dc1f9aa689e5407ff0c45c643eaf0113e71a253c118825397af7149af505ed8296dac4a73910fd6aa8f74b5000507cc65f0036985fc11f853fd636f683aa2f8d02d929012bcc963806356db81705b365e159b63cb24a7687f40717589b59597c8ceed26fb7be3ac2fa634839377caee5a5a78619b9eec6d19aee98c19f16ec9889cc910ee88cc54f0e736bd3486c74c0839e654c6b4262ea36440ca3853bbc24614a3d2ba754c282d3880a1756ec4b3c642b3ed8cc02b23bb484744321778730e5f4c9763aead12f9fa1b9bb544dd070eaecf9e8f7ddaead367a18d2b0951ab58d6474a63828c7ffc78ec38527167a292248282948d19042787650085b50553ffaa5674d03915f5babbb86a60bc13d5ab0b340e5c64d5cf74796f6002ea112e4f9d7d08b3711905320e185032c9c4cf9cb9ef8a836a5bd23a89d0580c7a460189f45e1522c460b32126924859930257c45448c985c5965d14ecc163d77a856443f3a55426fb44e3b3f29dee9db536e7938ab737ca75591400cb423bbc35015e558953b606da40e5f5f6d8499d1c1bb1ce57cd9e57f7be4de5c4fea0ed33112a44dc09df1bd1a1878dbecd750ec8a96cee275bc43fd2f31d276708be15057482819b9069e31a56ef260d01df8d3eccde03d839d0bd5b68033b6ed1a3f07c282ef6c0eb16fc125f15b93a460df2d93b469902d3060105f3b67b2d73a8811f277e5729b2b9c9f7f076d8ed7b91e2e91bbd9221fa1a23b652d3893b077f526bdc922accf2df50f45f834996d0c1cb1081769fb6ebbf618d8c9ef620967fcbba10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T706 : Nat := 498436
private noncomputable def S706 : Nat := 706
private noncomputable def exps706 : List (Nat × Nat) := [(2, 2), (353, 2)]
private noncomputable def certs706 : List (Nat × Gap) := [(1,⟨rootShift (F706*1) 0x10ef574e4ad4d39d257c6d75 2825 5, 73, 125, 358, 613⟩), (353,⟨rootShift (F706*353) 0x1cd7e6c63f4bf34a5d10d692 2830 5, 57, 68, 539, 643⟩), (2,⟨rootShift (F706*2) 0x17f3191cb06db962e6adcb14 2826 5, 25, 607, 18, 437⟩), (706,⟨rootShift (F706*706) 0x146534f09111e5cb4810d0bd 2830 5, 263, 335, 442, 563⟩)]
private theorem check706 : (certs706.all fun (r,w) => w.check (F706*r) S706) = true := by decide +kernel
private theorem sBound706 : T706 < (S706+1)^2 := by decide +kernel
private theorem matches706 : (certs706.map Prod.fst) = cores (exps706.map Prod.fst) := by decide +kernel
private theorem T_eq_706 : divProd 706 = T706 := by decide +kernel
private theorem fact_706_checked : F706*T706 = factorial 706 := by
  change F706*T706 = factFrom 1 0 (700+6)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_706 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 706) : factorial 706/Q+1 ≠ y^2 := by
  rw [T_eq_706] at hd
  exact exclude exps706 certs706 fact_706_checked (by decide +kernel) (by decide +kernel)
    sBound706 matches706 check706 hQ hd
private noncomputable def F707 : Nat := 0x9d53b898c8667bca1dab09555670d3c7c2dffcdebb00049eb4a58c622b9f40db43dd8a590eb49fc3e196a30f72c42708f0135275011b35a78ef93b02827e5a53dbf2572a16b85804ea37bd57cbd2de650b8b458f9cd8129f31d524a020d353ae9c53832e9e345af5450e909eb51e5e046fb913cb04dda2bdd8760839c081ce54268d8dfb2a4e996f67a73efe8ba5681f364c1c7b11ad3650541c34eaae4723bbc02ee4cfc8b0ebbea5771eb7dd2caf9b7e9b4bc5a3ca76103edb1be0bb8f09adc489f0a36c91b2a7b786a59e8a2f413a703c3893fa3810fff44ac18878c030b093aba04be41269cd6a3ade89fa922c49e158b0ff24044782c0dc8ce6d6607e00dd24da4ba9db13b7d58e67d62a70ae3f45e234846d2701c684cba09c38c237845f17579d4e7fe5192d8dcd16acb0cda0dad3f27cbf12a96cfd16cf6df2db2d494788c9dc3f0d28482b2c0b80fbee8785c615b98d310efb2ec33f7cb7e64bdf2244849da581af9806fda7106474258f5fde802edb842991e7869257788582fd42650386d3bd8bf88b2a4e37747ee07a41aa67c6cf0be26c0f9366033ed357f345e3577b9de273bb4a70d2837d911066f747ce8794c646576b40cb06c4a7e695f4d4dac34390042ecae7e3316eff99db7c49de51fc922180716fd332f52f5da008f070d87e3f2a6498a9c01be88490ee7a77f0cfd50d1565df1f792f2ff8a36e0e4a6597d767ac5fa424db1130789051a1078071e9459d4386177ec6d1153f11b82b38dae6659ae62f9f9b903ee13268fbb21a9c483ac9b8a251a15e2e547d4136f6b8c352610a8c4989ba49df4d137e83b7678e14eef3f1109780210fa489ed931b0500c9089bd436521d502c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T707 : Nat := 499849
private noncomputable def S707 : Nat := 707
private noncomputable def exps707 : List (Nat × Nat) := [(7, 2), (101, 2)]
private noncomputable def certs707 : List (Nat × Gap) := [(1,⟨rootShift (F707*1) 0x1468e739ce7f2c514d28010d 2830 5, 47, 124, 246, 649⟩), (101,⟨rootShift (F707*101) 0x103f2dacedea6177a3af12e2 2833 5, 140, 279, 279, 556⟩), (7,⟨rootShift (F707*7) 0x1edb4fa94ce52546fc4f42e4 2832 5, 615, 667, 343, 372⟩), (707,⟨rootShift (F707*707) 0x1890163330583974f8ba4649 2835 5, 111, 364, 154, 505⟩)]
private theorem check707 : (certs707.all fun (r,w) => w.check (F707*r) S707) = true := by decide +kernel
private theorem sBound707 : T707 < (S707+1)^2 := by decide +kernel
private theorem matches707 : (certs707.map Prod.fst) = cores (exps707.map Prod.fst) := by decide +kernel
private theorem T_eq_707 : divProd 707 = T707 := by decide +kernel
private theorem fact_707_checked : F707*T707 = factorial 707 := by
  change F707*T707 = factFrom 1 0 (700+7)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_707 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 707) : factorial 707/Q+1 ≠ y^2 := by
  rw [T_eq_707] at hd
  exact exclude exps707 certs707 fact_707_checked (by decide +kernel) (by decide +kernel)
    sBound707 matches707 check707 hQ hd
private noncomputable def F708 : Nat := 0x76a9c27bafae630b7e79cccd68d3f3d591b926fcbde6b399687ba8f654ef4d5953258c64ad317420af06853e78ce0338a885d3c5539c538bcecb80ce0b795c1ffca7a20fc92b0a865e297aeb10445a877a52b50cebbf3c227279e8e1b05bf9f8c161ee673519ae14fc8a4c34153af7fc4ca12211276b92f949a0f8e01682bac02a4cf8d8581518109ac51c6cff31f9181a55b7ff02451592a6408569b097b879594de5582ce3c0a8f4f4cb254bd9e4e2ecd84fb13d1ec311933a50232ab7a384950cecb0f70e592fc33a619493700b7ced8e90b020146fd1488927a2cc92a2e728de25d51488602b79ead4dfc98751b1d76a33216060e48f8dafdc610644d1cc4de6c546c6abb781c233a137a2cd4b139999900e46415fcd722507ea266746e37a015396b056114a1fd9e883f66ca5f957f17a02e3c82d86618fed56fc064fbae0662a835e323ee8159737a6bc9c2908bf96dd69f7eea1e68db0aba5d9381f49fa295ab32e9fe438c67e78e570449c27c2e94e80fd10dae0c99ff4f6e10250b83f707bc6b07c6eea6046e81c4007f6c305e6170f859bdd74edf97e69214eae7fa4a1ddc795ec0ae27126e79ade0165c95b8f1c104bf85e339e8b7584d264aa6d65e8034f6cbfc85d6e1b969a593debe8df1193c7037d48bedadc303faec5f5a4006d68c491c91a9f2b52b9fcbf086969b50773a2a51bd465eab1905ec04f24c26cbeef3ec09b320aca162c5d4f8a4ce9c0b179095c35fc59210e29da8c5b2e4eacf4b6889b83d543fc0c04debbe90ce31e26ae467cd93ecb5f5b0478bf80051da6fde5d8d65b3b645f4a6cacce60ea5ffd472fe23ee10f4a28b2d55ab10b33d5b2ae08c2e561250929300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T708 : Nat := 125950398563487744
private noncomputable def S708 : Nat := 354894912
private noncomputable def exps708 : List (Nat × Nat) := [(2, 12), (3, 6), (59, 6)]
private noncomputable def certs708 : List (Nat × Gap) := [(1,⟨rootShift (F708*1) 0xbc01934469779bdeaa88c70 2816 5, 23861617, 312922736, 25051991, 328533375⟩), (59,⟨rootShift (F708*59) 0x1879efde89c0e45692bfc377 2819 5, 75107831, 108967081, 195114279, 283073458⟩), (3,⟨rootShift (F708*3) 0xd9173f1882500ab6b5626c8 2817 5, 30102073, 108537030, 71545556, 257967023⟩), (177,⟨rootShift (F708*177) 0x1c4347e37fff8fea61fbcc51 2820 5, 16722029, 200017970, 13143512, 157214091⟩), (2,⟨rootShift (F708*2) 0x84f0bfc1563e593d79cdfb0 2816 5, 9985038, 20539441, 166159615, 341793953⟩), (118,⟨rootShift (F708*118) 0x114eafc0cdbe6c3611609fc3 2819 5, 6472241, 18301569, 123908626, 350376673⟩), (6,⟨rootShift (F708*6) 0x9981a23674eeaa2c27bd7e4 2817 5, 151185748, 252123945, 122256433, 203880158⟩), (354,⟨rootShift (F708*354) 0x13fc1dba9347f3ee8fe5780c 2820 5, 237650279, 246328731, 174804036, 181187485⟩)]
private theorem check708 : (certs708.all fun (r,w) => w.check (F708*r) S708) = true := by decide +kernel
private theorem sBound708 : T708 < (S708+1)^2 := by decide +kernel
private theorem matches708 : (certs708.map Prod.fst) = cores (exps708.map Prod.fst) := by decide +kernel
private theorem T_eq_708 : divProd 708 = T708 := by decide +kernel
private theorem fact_708_checked : F708*T708 = factorial 708 := by
  change F708*T708 = factFrom 1 0 (700+8)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_708 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 708) : factorial 708/Q+1 ≠ y^2 := by
  rw [T_eq_708] at hd
  exact exclude exps708 certs708 fact_708_checked (by decide +kernel) (by decide +kernel)
    sBound708 matches708 check708 hQ hd
theorem band_699_709 {n Q y : Nat} (lo : 699 ≤ n) (hi : n < 709) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn699 : n=699
  · subst n; exact exclude_699 hQ hd
  by_cases hn700 : n=700
  · subst n; exact exclude_700 hQ hd
  by_cases hn701 : n=701
  · subst n; exact exclude_701 hQ hd
  by_cases hn702 : n=702
  · subst n; exact exclude_702 hQ hd
  by_cases hn703 : n=703
  · subst n; exact exclude_703 hQ hd
  by_cases hn704 : n=704
  · subst n; exact exclude_704 hQ hd
  by_cases hn705 : n=705
  · subst n; exact exclude_705 hQ hd
  by_cases hn706 : n=706
  · subst n; exact exclude_706 hQ hd
  by_cases hn707 : n=707
  · subst n; exact exclude_707 hQ hd
  by_cases hn708 : n=708
  · subst n; exact exclude_708 hQ hd
  omega

private noncomputable def F709 : Nat := 0xcf69ad9ff00052343c1531d4a33abed953c941649c8865dff9ae92638eee1a92f7028cf869f5302e8fe34aaf033b6a90250a5e8b15608221f69b5163b87186e9b51fb66d599e57491cacea53f27fb6dba03357c51bd04036e040299f4ad47857371f17064a6de2e5227ee0dbd518da9c66c494eaccd81d3f82277bf8722ab04a7d303f5eec2faa85c5a7aa32ecbcc7ad14155ff571b58e35d6cb08e762dcd874ce349e08f583e47557dc69a89c0732a27a55d4b6f7fd0d9883aa2d2e4f1e0f5da9449d3c6709e51c95a6f47d43c9ebddf3e2fb3fdb4fa9420922d1e28be40ba16b2260abfebe0a676e4343b69b47259f38f1d5a24b762a86836cc2abe5a17f28d34f4f2c3bb8a901267f49729f4ae9aaeefd03ab99a1a2fc03414f55ee4a2910fe22c0a42ec320b75a25a7955c6d19721ad44e4e4737c458fa0f04a56aee97e69e18af87eea9c378b14d85613b76873770deac1e342c69bb9db20412ec094ce0f2d3a474592164c3649b849c55a3706de54d2078f7c6346675923f182895744073cc327e4615ea6405a7ad599b0f7da9631d586f526e636afad103f58017233b4d48441f7651e85a2eae82d2d141c6ac044950906f99f9eeef81297b6df13214643b7974b682b0732ac4ba1f08f024bcf98ba87fbbf8c32b5a28b6388c6c229ba321eaa2672412f37a2b0495f1db92112cf85e323a616ce012b64368cb79e3f1a6afdf6c89f0b6bb9b0c24647235091db552aa07c4e6968a4fa9911be98561536912e4c9570ca38591e9e172f893e0fdfa47b4e93a18e02413e86818cc8fd5fef6b148379a8fd975d4c69ca8a706246daca475ff47676b00f9805f34f4dd17ea64815ea82fd93dc5da3d4c7925a5f300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T709 : Nat := 709
private noncomputable def S709 : Nat := 26
private noncomputable def exps709 : List (Nat × Nat) := [(709, 1)]
private noncomputable def certs709 : List (Nat × Gap) := [(1,⟨rootShift (F709*1) 0x11c6881fe9b4b26338c8b7ee 2844 5, 1, 5, 5, 24⟩), (709,⟨rootShift (F709*709) 0x155cc3061388c4b380b6f076 2849 5, 3, 5, 14, 23⟩)]
private theorem check709 : (certs709.all fun (r,w) => w.check (F709*r) S709) = true := by decide +kernel
private theorem sBound709 : T709 < (S709+1)^2 := by decide +kernel
private theorem matches709 : (certs709.map Prod.fst) = cores (exps709.map Prod.fst) := by decide +kernel
private theorem T_eq_709 : divProd 709 = T709 := by decide +kernel
private theorem fact_709_checked : F709*T709 = factorial 709 := by
  change F709*T709 = factFrom 1 0 (700+9)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_709 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 709) : factorial 709/Q+1 ≠ y^2 := by
  rw [T_eq_709] at hd
  exact exclude exps709 certs709 fact_709_checked (by decide +kernel) (by decide +kernel)
    sBound709 matches709 check709 hQ hd
private noncomputable def F710 : Nat := 0x1aed4aa6dc00e868fd285bbc3348d07d960637c5e50bf9d592dbec41569fe1c287ffddc3fd715eccba6488c8f59aa5f038adc524ace794041997872d6a137280f86abfbd5832843d16cd69639f11d3cce5122438200a17578f171c97dc8137318a25bb884771a17b09fe94bb0658600c3ea20580ae268c370d6dbe978ff82364afa86994ea8e93fabfc79c4615be10f1d987b7691916c8456a6ae66c3cd32eec06da7ae51cafb02fcad7bea6716f638ead983447ca01e7fb9f8870412a8283cbb780dbce29d215a067635c541672b451eb530a33775b23656457dca237150c5cfead202e51db2637aca9bf9c54e2e2be09869e995e6ec4e936c4ecf51802238c37b3e44b44a4d6a90957b8351bbb97fd755a4259f7820c11d9bc4bacf51d2f2fe887f8568b61b9448f3fc81401cd805239aff0ac13458e429314a615288076b0845a8db1eeb006696c9893b97803bab8d8bb761a32094fbcbb1ead868a915af80ce489bf2072016a3446b372cf939958228706dbad1c2f110b04b638108838eaebaffc0d84810816d2673b36870154ca21045fcf4ed15343141f7af60766423319c3b3384bc63bf578b24424d8d5de4eebf935e8582583c79538e61ca7088a7217435adfe972f73afe6847de0921c23006eb1b2dd46e6e3f4e68b962a632db10d03d4958ef3c98be9693d3054498739c0e163a70c605ba84bcc21e915b00efd6b44b7f5f8471ed6ddeb473daea292177de3c961bbb8c0f152b4f0e25cf6389e04bf9bcd6b3fd2a3a843b9cd844164c54fb262be3a60a0dc5d9308e3c9ec96250bb61e6c7721f6f55d621d371eccfeb8d27f24fa530ae28a0008532a3e09fe680f028ecdde8283b49a66f57bcc1a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T710 : Nat := 254116810000
private noncomputable def S710 : Nat := 504100
private noncomputable def exps710 : List (Nat × Nat) := [(2, 4), (5, 4), (71, 4)]
private noncomputable def certs710 : List (Nat × Gap) := [(1,⟨rootShift (F710*1) 0x18aac19a49dbc86350b6b157 2835 5, 73099, 214794, 138130, 405881⟩), (71,⟨rootShift (F710*71) 0x176b63b7e4cf30499b73e648 2838 5, 136003, 431423, 26284, 83377⟩), (5,⟨rootShift (F710*5) 0x161016f6d6441a494609e806 2836 5, 257407, 456844, 41797, 74181⟩), (355,⟨rootShift (F710*355) 0x14f2707d46cfc1e3f8e0d108 2839 5, 182266, 428009, 207089, 486300⟩), (2,⟨rootShift (F710*2) 0x117134fc347f1608198c0080 2835 5, 134751, 261749, 227615, 442134⟩), (142,⟨rootShift (F710*142) 0x108f616e448e488471b4e063 2838 5, 216221, 479375, 93398, 207069⟩), (10,⟨rootShift (F710*10) 0x1f339ae543c662527b3f392e 2837 5, 388491, 443794, 58699, 67055⟩), (710,⟨rootShift (F710*710) 0x1d9fa2716d16a8c4eb7daf73 2840 5, 13515, 24013, 281947, 500954⟩)]
private theorem check710 : (certs710.all fun (r,w) => w.check (F710*r) S710) = true := by decide +kernel
private theorem sBound710 : T710 < (S710+1)^2 := by decide +kernel
private theorem matches710 : (certs710.map Prod.fst) = cores (exps710.map Prod.fst) := by decide +kernel
private theorem T_eq_710 : divProd 710 = T710 := by decide +kernel
private theorem fact_710_checked : F710*T710 = factorial 710 := by
  change F710*T710 = factFrom 1 0 (700+10)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_710 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 710) : factorial 710/Q+1 ≠ y^2 := by
  rw [T_eq_710] at hd
  exact exclude exps710 certs710 fact_710_checked (by decide +kernel) (by decide +kernel)
    sBound710 matches710 check710 hQ hd
private noncomputable def F711 : Nat := 0xce89d8f2e79baea88937800315766f50ae196a26aedbb284eedb52d3ea2c5ec74f834855ea6968adc414b90520c02c86022b8a37059a156f3e4db76b9ffd66a7dc4d20d97d477ed65955f14c5f1a77d0a8cec5a204cadad39c24d90f1c7e60554060293534ed46e8c83f9fb368089567c28487ad026e00c455ff2a2a31a567c562fcc3c6cb1ea6a12a3a5b988b0fe49b8d21103359fc376de407f824c9e3d2fc0fd9341bba2d4d3d8de96a1466fa364623e10a2e5335ce58c7f1dd6782358b491838f9f25b2890bdce0311ff85f49552b9beeedca94186f9e64619f57c56da430c683cd15a9e218108a1574cc1ae7db7da169bdb90c4e013eeffe75cad7593c8a114238ff98f3d6da391739466f1d0a3d3c1ef242959a19850d2b9225f8cb44e307c116e2ce6aa54db8d6b627996a8a1b93512a04b963283d2db377511e592577e9d52009b26662f7732b5e9aeca1509b5bf865fdebbafaa0b54b52ea09a3407c0fb57862547c4cb694571edc8316f6ee8597707fdc25b88cb362ea8a5fd6490e0330def5acb61b711f8c8bb65b17ca14e0ccfe53d444cbfce9236bc2bccb38de76192b48c7fc8827f45af47f510cc8ce942925d104f00f32b6f6100ea793303770812acbdfedf4c9fdf0e501e2ba89bc6b1a43e8b2e958640a59defc9949283960b1ace2d8ab05bed97777a5f4c678f6c9ca2aa21172e8a743b2ac1e0c1063429570de77c41ecd30355725d76726d3e3eafdd0e0a26ec02a16d2d69774596dcdac31a55351c2e6bdcdc350ac538e0987bf78dd0145a4cc73bf6e0c165b8770327ceeaf19e00ad919acc904944781c234c79f9071508ef366351ce4bbd063e7299608909cee7dc3019575392808f5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T711 : Nat := 359425431
private noncomputable def S711 : Nat := 18958
private noncomputable def exps711 : List (Nat × Nat) := [(3, 6), (79, 3)]
private noncomputable def certs711 : List (Nat × Gap) := [(1,⟨rootShift (F711*1) 0x11d0274817f053e5facc954c 2844 5, 1124, 3805, 4997, 16916⟩), (79,⟨rootShift (F711*79) 0x10087572224ff254a505ba1f 2847 5, 632, 16665, 217, 5722⟩), (3,⟨rootShift (F711*3) 0x14919c94385791290e909899 2845 5, 10439, 11173, 10567, 11310⟩), (237,⟨rootShift (F711*237) 0x12836bb6948e87e3ec5a0944 2848 5, 9182, 11579, 13185, 16627⟩)]
private theorem check711 : (certs711.all fun (r,w) => w.check (F711*r) S711) = true := by decide +kernel
private theorem sBound711 : T711 < (S711+1)^2 := by decide +kernel
private theorem matches711 : (certs711.map Prod.fst) = cores (exps711.map Prod.fst) := by decide +kernel
private theorem T_eq_711 : divProd 711 = T711 := by decide +kernel
private theorem fact_711_checked : F711*T711 = factorial 711 := by
  change F711*T711 = factFrom 1 0 (700+11)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_711 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 711) : factorial 711/Q+1 ≠ y^2 := by
  rw [T_eq_711] at hd
  exact exclude exps711 certs711 fact_711_checked (by decide +kernel) (by decide +kernel)
    sBound711 matches711 check711 hQ hd
private noncomputable def F712 : Nat := 0xcdab608c67358af2a6c5d0bc77a7f6272ca891fdebb99b0a493edbc847040fd5e3d2bcbcdd6eae3cc7d8e54c7bd84d78cacea1009b71ed6b3e33350f68b1a261c5ac40603745ff38f702d436565063f645cf34241e027532ba27d20350a1476af7cb880bc4eefadd93980383d2d5653a63183dc351dc0e723581571031af2e305f1c4e9a26682e116eb5605980ddc6ea661ecbb13dd83aca216802be819bad041251b1cbe676704cec6dc891f9e1240364a8b19dd01c14fe9b582d822e3b2e344c25bc9f17da20ae1bb63068e0958ae6b74d863b3c91b164bcf35d6170990a982d78eed0723505448cd3f366e088e1b284f0498df0bea11951d5ce213cc0bd8d3e8aa6d33b909cfdb73c81035742386d05a916a19bd1e0e34886c8e84bdf2c7da3afbfc9edd8451fa402720b4301a34a09c976523bf221f9c5ffad5972a5cc18f71e105409ea2cadbb8aeb388083f35215189a05c1feab5c16434c011cf66893a3497067d1b295a5a2601ce1242c0cf3268b948d5fbfd60f3ffc489b1ca7928dbd678145b28c7b2f52522aac0bbef7e832193be25969bbb4f1365a8edc386c65a5b3cb566107638b542c40c376f626e486f0887094946257a0e3664f74c7821346a0eb7bf22c188b08e5aa0b2e34e771ac351c0cf0ecd0e2f585704ba9da79dd672a7b5e6fa79fb92e5cd7e68ff4a13a67aa742228be2a204268a567e19a7cfaa08eea92cc9da3d8ae386d66bf577c5d7cb3a745a68ba6124d58d4c9c2eefa576fc74cf49b0094dfdca5bb49ceb148eef14330157a00ad7c60c2f1a6058aee26546392e8b4155e57674ba4456c819e74342e89ccf90b9141a245752b0f2ab0e59cd4efc389f2982650bd6eb6ad400533000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T712 : Nat := 256992219136
private noncomputable def S712 : Nat := 506944
private noncomputable def exps712 : List (Nat × Nat) := [(2, 12), (89, 4)]
private noncomputable def certs712 : List (Nat × Gap) := [(1,⟨rootShift (F712*1) 0x11d9c703dc6fd479401bdafc 2844 5, 175049, 482652, 75317, 207667⟩), (89,⟨rootShift (F712*89) 0x1e4653b49628519069baba5f 2848 5, 1147, 4517, 128674, 506731⟩), (2,⟨rootShift (F712*2) 0x193ea4245d444ed7806d4849 2845 5, 155192, 445363, 80003, 229589⟩), (178,⟨rootShift (F712*178) 0x15684f0ae400a618eca96e9c 2848 5, 437547, 494933, 18017, 20380⟩)]
private theorem check712 : (certs712.all fun (r,w) => w.check (F712*r) S712) = true := by decide +kernel
private theorem sBound712 : T712 < (S712+1)^2 := by decide +kernel
private theorem matches712 : (certs712.map Prod.fst) = cores (exps712.map Prod.fst) := by decide +kernel
private theorem T_eq_712 : divProd 712 = T712 := by decide +kernel
private theorem fact_712_checked : F712*T712 = factorial 712 := by
  change F712*T712 = factFrom 1 0 (700+12)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_712 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 712) : factorial 712/Q+1 ≠ y^2 := by
  rw [T_eq_712] at hd
  exact exclude exps712 certs712 fact_712_checked (by decide +kernel) (by decide +kernel)
    sBound712 matches712 check712 hQ hd
private noncomputable def F713 : Nat := 0x11428e37f70d34874652163a52df2864b33f1fe87b76295b1317f12b199610b86fd2bf601fe3528ca4fe716ca0d22932ac440a75010d011973c2a3234184bc536aa092256c942411f4dc7c09c04b71a97e022b57246789f334800495c74c48d20fa63c3b769f315c600ee7b657fb1bb1755c25c3ba75259ac383eaa8aa876f8567110f7adc7017355af7bdfb740033fa877cbcea386083104c2298e7935cfe225e7f57b1045e54879adb375bb0113fee4a2b751490ac805ff58ec0e03e65f5f2dc5a528e57d141c161c1827933220ea4bbab76f13b337fdcd4b21a330fd0be21d2f1952a035a1b1ebd1c64c4c905d3262362c2782441fdffb196ca2a62f916d6ccbac22a7971b559234d3a4482e9c03eddc04aac91685ddc95026de59fc3b5ad2198b240887a992cc9082c14d3d588cb72cfbf97fcb5261e0c44eff9de3eaffdccf4b109d1c76743b2115db6f8d12b665ab36e1f7a289a111f3aa6f170e88b5a18731a39c846cbc3f95d90ac224b87d71419e36bd79dd5eb8448dd339891d8b283296d19613a18ffb309bd1b2d1e4dce1cc738b02454b693d7e12f4540b3c71fe5742e446f20d585e085eb6dfd22ffd9b14a89a052819ecdd35e077b1e49645b5bd03639fdd18aad461fa42b7dceb04c0f58ec8f6cae12a93aad17d27fc355a257f206a7156b5e6c9264ef02de152f039a4543b8b5d52e4c0e12ab3ed58a50a219a0f9dcc7bdd564087aaaca2995fb9b38971a7fd604a78cf93dd5fe3140ade94f0eacae616391d6f511aaf8b6f155d7f66988280893cc0d056d7a4cb1d1b6662522b6987da377bcc5ae541f0ad9919f62108b66d6b21b16ba9f75ae2ee391715d773c2b8f82dbdf89312d7363b41e246abbb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T713 : Nat := 508369
private noncomputable def S713 : Nat := 713
private noncomputable def exps713 : List (Nat × Nat) := [(23, 2), (31, 2)]
private noncomputable def certs713 : List (Nat × Gap) := [(1,⟨rootShift (F713*1) 0x3d9ea69a9ac98cc9840cf4c4 2859 5, 29, 34, 586, 687⟩), (31,⟨rootShift (F713*31) 0x2c44d7fb97ab96a787a56c22 2861 5, 335, 597, 78, 139⟩), (23,⟨rootShift (F713*23) 0x3364f7e09f5227a8f3ca1af5 2861 5, 1, 3, 238, 713⟩), (713,⟨rootShift (F713*713) 0x24ec3ebaf8463bbc63a386d7 2863 5, 137, 524, 97, 371⟩)]
private theorem check713 : (certs713.all fun (r,w) => w.check (F713*r) S713) = true := by decide +kernel
private theorem sBound713 : T713 < (S713+1)^2 := by decide +kernel
private theorem matches713 : (certs713.map Prod.fst) = cores (exps713.map Prod.fst) := by decide +kernel
private theorem T_eq_713 : divProd 713 = T713 := by decide +kernel
private theorem fact_713_checked : F713*T713 = factorial 713 := by
  change F713*T713 = factFrom 1 0 (700+13)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_713 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 713) : factorial 713/Q+1 ≠ y^2 := by
  rw [T_eq_713] at hd
  exact exclude exps713 certs713 fact_713_checked (by decide +kernel) (by decide +kernel)
    sBound713 matches713 check713 hQ hd
private noncomputable def F714 : Nat := 0x1a1b9e7976e4f8390b8b06a5c3f71e55bb908436a9658650607d8f52d184038d54532184072d16b8eaa4ca80351b0e47e3e70e1b5a4d615d9ffd0dc9375570a9bfb7e45dae30f75934f86fa24a827a270551a9ea684442d96377acfb96861874adcbe4b1906c1b883c92083ebc152a3e6f0345a8c63ecdeac36246d8393fcfd704052f8ca438cf5a8f3a0402cf6a3bf7aaaf8340326d507bf1b151622a30c1098214117abcbecc2b3d9624e9b88a25d566c1fbdb842a409dbfcfb0c2de75b3ac4737f541b5295eccda062d6c13b5ddbcac333e3172bac4eba77e98a17d58d00aada067c47d98f735ef410ddfb863bc27a575446d5763372ac30fe24c39efdcceb1d89a6eb8251470149e7d8d9a53769bc425516e45d116523c7d1687518d71b050ddde84873088800b9cfe39fbbb9520175d0e340752a22fec78dce3fb179fde7c8300caa7274c7d42cb78f0aead86cb5dff3a299bd58406227c5c2d40547b623abdec719cf440b7cf0948dcc46f99abb6f7d51438b05fa0921e890a8ade0d380e586f57a4d9f071cdd7589c1336d6cdab0ddc1397a1ae9e9cb7489c8ed865db189720c672888bdc62d5c0ef847a2f552000860dd1c7bb40df63bbdf8950ea6f3c75e9a7dbfaeb16951f3a9e3b72b89d40180d2427aa565bb2caee33b82b32fa336f2c952118c292ce464947fa8b184417915dab70f47528c7dfd5f0304d7015a2310a626bfcf68c1d1375f217510ae478dce43077c04b7bc9c8300256323537b83807c8afc18e0a89eb0a5de5a23e08c521913406477593d193147ff3d466dbbf19338e6ffeeda98dbea8efd2b2d743664ee58b23a594635d78686c884747c9a5204835672617bf3b0b63b78ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T714 : Nat := 67543831712612417331456
private noncomputable def S714 : Nat := 259891961616
private noncomputable def exps714 : List (Nat × Nat) := [(2, 8), (3, 8), (7, 8), (17, 8)]
private noncomputable def certs714 : List (Nat × Gap) := [(1,⟨rootShift (F714*1) 0x190d0ab678608690da9402b7 2835 5, 18946631381, 238680238898, 10289216299, 129618429521⟩), (17,⟨rootShift (F714*17) 0x184d907fd86eb0fe89916292 2837 5, 96473067329, 231256012228, 41022574918, 98335394007⟩), (7,⟨rootShift (F714*7) 0x12efcdd095c2e7b8bd488e28 2836 5, 40319167828, 87521383159, 108767307627, 236102720339⟩), (119,⟨rootShift (F714*119) 0x125f0f8745ea9e4562c82a3b 2838 5, 179856842173, 183972337586, 86653833835, 88636652233⟩), (3,⟨rootShift (F714*3) 0x1ced2493552f12ff313aa213 2836 5, 43178982814, 225299020341, 29914015097, 156085156634⟩), (51,⟨rootShift (F714*51) 0x1c100b37d80e8d49acf72046 2838 5, 131102863667, 250900885435, 9527885993, 18234193862⟩), (21,⟨rootShift (F714*21) 0x15ddc3086aeb3f84a3d40f17 2837 5, 61330753621, 252895896129, 1869554537, 7709063432⟩), (357,⟨rootShift (F714*357) 0x1536a06daf41ccbb3339b3f0 2839 5, 1794596317, 155661214907, 1454399774, 126152959101⟩), (2,⟨rootShift (F714*2) 0x11b6b493a52de9d4f0c143d6 2835 5, 6632185333, 14045248941, 119764195226, 253629513005⟩), (34,⟨rootShift (F714*34) 0x112f4f77355b5722709d7f0b 2837 5, 115411386085, 189863736806, 130046151856, 213939449011⟩), (14,⟨rootShift (F714*14) 0x1ac7d4825387ac55cf6cf6d0 2837 5, 10686622383, 11876405357, 230677880036, 256360139997⟩), (238,⟨rootShift (F714*238) 0x19fb21d5b24fc945ab6e6578 2839 5, 34521329561, 211557033819, 14358849183, 87995322916⟩), (6,⟨rootShift (F714*6) 0x14743a0bb6b989f4fd7ff0af 2836 5, 8606239874, 41158912453, 52739316889, 252223149534⟩), (102,⟨rootShift (F714*102) 0x13d7e2d795dde42cf97ef69b 2838 5, 28948701096, 77644668071, 69749605103, 187078685097⟩), (42,⟨rootShift (F714*42) 0x1eec6e43e0c112b13f10834f 2838 5, 208582228249, 253332638932, 169134936536, 205422102199⟩), (714,⟨rootShift (F714*714) 0x1e0010de6efdcb7614d60a38 2840 5, 23032789091, 255953364207, 680135825, 7558053514⟩)]
private theorem check714 : (certs714.all fun (r,w) => w.check (F714*r) S714) = true := by decide +kernel
private theorem sBound714 : T714 < (S714+1)^2 := by decide +kernel
private theorem matches714 : (certs714.map Prod.fst) = cores (exps714.map Prod.fst) := by decide +kernel
private theorem T_eq_714 : divProd 714 = T714 := by decide +kernel
private theorem fact_714_checked : F714*T714 = factorial 714 := by
  change F714*T714 = factFrom 1 0 (700+14)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_714 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 714) : factorial 714/Q+1 ≠ y^2 := by
  rw [T_eq_714] at hd
  exact exclude exps714 certs714 fact_714_checked (by decide +kernel) (by decide +kernel)
    sBound714 matches714 check714 hQ hd
private noncomputable def F715 : Nat := 0x1123b9c40f86c84467c3849a093d74a887e8a7b7f81b184e10301053eeac42f353a3a569bf8a065abc730ccaf55ff089494b79b929d6ab0a1f11b18ced2c0870b0882a59be0dd54dbbec62024b433ed65309290cb300ee0c31c03015442a6980b80681378d022a34064b7ce304fa94f5c242532c32cc06bf1b97d96fcd2f784ae15d17fe79af16f1739eb2efd3f99d7773c78e4b0e6a4f6fccc0dd0797fb95d976340074c13f5f7f25d92ac8d19b27cb7a3568966efe8783fc0ef22c7a0400490c655b9dc1672b02d463aea20f1197bac9b209ba1117528b2e02b20797945020ed83ea14775ed5a493abc29f53fac4c3dd5d38fdffae60dec09262ad92c0080de9faac2e61b92e23d85e6b2a9f91326ccdee90c8a624b0cf81c73cdd19b6f5fc4869a29b4d7bcbb7d21be03290cdb3c2be5a30755142902e20538447353fe4ded083d986376a92bd00507f84f36c94b2f4df46c63084ba15136e6812448d2e5063a245877d41222aecc43569a935024b10796d4ae37cd35aca298b0e200fd9aec317d153d17ff2ff9b5387017580e13b7f24ca6d3b8261755fa8d7ac8d6df3d06f8b6011fcf875a7b02e4227a4c2ffd27f15bcbcff2375f9034b501ccaa2d0b4f85c92e45fe7666f945691b37d6cc8ccafdf1af592b2ef3fb8b07ced97ca59ddd44eac54e38cf7ad500b3c1ea76fa99d7f2005e5e17c7f8b09e3a2d20f40ad58c8204fc4d42b65eca200dbcb01e3d833e1d112deb2721f05ebbb7576118f92d493c6d62513152155f5f817d10890ea2cc3144b72d6051b85abc0c725a063d4ba161ada410351c6e8bbd3d969a60f5333adbda0968e4f94c892742c4527d54782522956ae9cb8e1625aa939b62fd30622693da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T715 : Nat := 261351000625
private noncomputable def S715 : Nat := 511225
private noncomputable def exps715 : List (Nat × Nat) := [(5, 4), (11, 4), (13, 4)]
private noncomputable def certs715 : List (Nat × Gap) := [(1,⟨rootShift (F715*1) 0x3dd5f926fbb7ca544ae95660 2859 5, 47627, 85753, 260387, 468830⟩), (13,⟨rootShift (F715*13) 0x224ce3a71bb155c2ee0b7e6b 2860 5, 36011, 411983, 36095, 412944⟩), (11,⟨rootShift (F715*11) 0x2549d5420d6f64682a032417 2860 5, 211715, 380661, 139056, 250021⟩), (143,⟨rootShift (F715*143) 0x295e26a2af65cbc2a9a980de 2862 5, 172313, 298008, 192661, 333199⟩), (5,⟨rootShift (F715*5) 0x374ec22d9e2f38e16060d98c 2860 5, 362041, 501934, 122303, 169561⟩), (65,⟨rootShift (F715*65) 0x3d5bbb7479b2b414ac6de2c6 2862 5, 46443, 243937, 67525, 354668⟩), (55,⟨rootShift (F715*55) 0x215a0d7938b7505223e4b39a 2861 5, 222856, 388509, 103533, 180491⟩), (715,⟨rootShift (F715*715) 0x25001e72d237f920ea772829 2863 5, 366949, 391104, 317668, 338579⟩)]
private theorem check715 : (certs715.all fun (r,w) => w.check (F715*r) S715) = true := by decide +kernel
private theorem sBound715 : T715 < (S715+1)^2 := by decide +kernel
private theorem matches715 : (certs715.map Prod.fst) = cores (exps715.map Prod.fst) := by decide +kernel
private theorem T_eq_715 : divProd 715 = T715 := by decide +kernel
private theorem fact_715_checked : F715*T715 = factorial 715 := by
  change F715*T715 = factFrom 1 0 (700+15)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_715 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 715) : factorial 715/Q+1 ≠ y^2 := by
  rw [T_eq_715] at hd
  exact exclude exps715 certs715 fact_715_checked (by decide +kernel) (by decide +kernel)
    sBound715 matches715 check715 hQ hd
private noncomputable def F716 : Nat := 0x8553ade757e17beea2b24e005d8d3baa888859e5fea9ace9a9ef20b68dfcfff5f2e2f19bb2276c02c111f3a6733db9a8163697498c0a42db80f40b1400530f3bab661887ab9cc345d7fec1df7898fdbf6521cbd3e7fb7d4144d9613d53d17e69f81c2f9b1f45c7c2d7ddee02233ce39e16ac273b05ca71731f191e22608bbe83ede2c6882458b1f7ed4bdf7779b352dff258c34b89127e266be785b8dc48592f0c8d64c6879e95f39a61c2e65f11ca5e3accdee39fa0ac97a6392cf625a387f089a156c8d2ffe3a825aab0958a1b3fc92f31693d9950b146135eab64b40fdb50c9b6fd3ba469e4f3fd137f56f643f5f33e45fab920b63eba4e097fefa22d74d9d14e53a60b73c293b6eb3619bd73db32e939a844833e6a9b864f05b4a69537e01423b94085edebb29cc18961a187b363c1737b853e5de6bb9febfb31c6647522bc510a11e4ddbb5c6c5b820bef0571854214df0b355bdf8ab15a9e1e7e4aaa0beac85b7f0f1237419d39e5204978e1f33fbabe8ea1408d928eea69b1e18b59da46485946f74149860b9bd26e2eda99117f8a55ab6c5339361d4248894b9177217835a9950dddf45431524944ddaf2a69f56848003c6e65be395069957e45f135262713fc40f8329c3715cf04a1de28eb712166e0efc694c76f6aab87f92943a57b0359d5d8f558c9121498d1e29785a0a1a6c54bc82b7bebed9804468b3d464cbf8f2f6772072c5277e88474c7a249e659a1d27a44c56f6e27f3d25ed7d905709d0b88379bffc3a91053d47f17bf2f31c34dd4f5aa4a785f83a105c06910cbb8cc9798a24107c831817ca0276cbfc1c13d4bc410bc3592718283ba7ebb9b83371f0b2e0b7202b7f869385c4f6096da6d37b2f8882a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T716 : Nat := 367061696
private noncomputable def S716 : Nat := 19158
private noncomputable def exps716 : List (Nat × Nat) := [(2, 6), (179, 3)]
private noncomputable def certs716 : List (Nat × Gap) := [(1,⟨rootShift (F716*1) 0x2c57717616159fa59bd373c0 2868 5, 6419, 10144, 10634, 16805⟩), (179,⟨rootShift (F716*179) 0x350725afa53e8733fb93cf62 2872 5, 10588, 18657, 517, 911⟩), (2,⟨rootShift (F716*2) 0x3eb55d6c89b7cc99aecdcd2f 2869 5, 6308, 8163, 11351, 14689⟩), (358,⟨rootShift (F716*358) 0x257f142253880b16de775d0e 2872 5, 2666, 4579, 10533, 18091⟩)]
private theorem check716 : (certs716.all fun (r,w) => w.check (F716*r) S716) = true := by decide +kernel
private theorem sBound716 : T716 < (S716+1)^2 := by decide +kernel
private theorem matches716 : (certs716.map Prod.fst) = cores (exps716.map Prod.fst) := by decide +kernel
private theorem T_eq_716 : divProd 716 = T716 := by decide +kernel
private theorem fact_716_checked : F716*T716 = factorial 716 := by
  change F716*T716 = factFrom 1 0 (700+16)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_716 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 716) : factorial 716/Q+1 ≠ y^2 := by
  rw [T_eq_716] at hd
  exact exclude exps716 certs716 fact_716_checked (by decide +kernel) (by decide +kernel)
    sBound716 matches716 check716 hQ hd
private noncomputable def F717 : Nat := 0x4117f0426afc41fc9ecbdfc2ca344a51df2e3929684f6b094115802b92c6a1174b27eb43ae073abe00f5458ecd1265a01bf4dac70d9d22a75457e5fbafa8878765b289eb15f7bd2de0b22dbe0d56ba7d16371a3b1d86ecabc1d2970fc9791c6c05b13387e6040c1e0fb5c8819fabf4a57cd017aa7d80724745478c20ad911d4527143e013287ef124fd20b1af8e1af9f4f5b6ddb6f4ebd150359b503c96a7512244b8db9ff47a1504387f3b1ea685d5ffdaed10727ca34d7e9b06ec871f15deeebe1e86a4b9c241084b1f32b7bc3c267d8dc67a5ba9f464305dcdb68d961e578008debeab2969d8e30fa1522f99308b98b7e37dc3c72bafc487d1e4cc3f102ee0d0faac3bc7f44ed3584c22257650fd2189b986c66e9b35be6eb9aba83ea0a2aba232ac25b150cf044b5cc7d54cac916fb866c3e4f19d1c2ab5ad84a62ce3dbeccf73a74eb2a606bad8d6f9d11126625ddb09f69e1168391e0aba845b3cbaf19fa3fd45e055d946950ee72468a9705ac809f530887c7e8f1e456ae00e20b8e762afc938b12e3f55d9962ce60b3c264f059526d6453eae458ea01a29de34780094945c6b67d56e39d4fb0a7074ccac1b330d8ca73cc3b693c45aa9fb0cd91a9c0bfc74f4c21944dfc1bcc8267a6f864fd48d9cf9e06deb3b9629d12a3dd7c64bd1d29f305e73f8bcef122b84ef5a083d3fc46f850231f88232fd7c6cc853631a26f284675e782288f87666bf5b0d9880c24b38f78d2b32dd37e93a7611cca2bad311a11fcde064616bce2c18b7f880f54495a850bb6ed24708a8dee8b17380cddc0b206948aa6d072eb059dbb9678e5620dc393f40ab2cccca7776e4766044af602b83d8fc5f529282beec239a408295644ddc3a8e19918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T717 : Nat := 514089
private noncomputable def S717 : Nat := 717
private noncomputable def exps717 : List (Nat × Nat) := [(3, 2), (239, 2)]
private noncomputable def certs717 : List (Nat × Gap) := [(1,⟨rootShift (F717*1) 0x3f75cc9a1707ff0f3e894fea 2878 5, 10, 133, 47, 625⟩), (239,⟨rootShift (F717*239) 0x20d6d3c0395e80dbdc0aee0a 2881 5, 12, 277, 25, 577⟩), (3,⟨rootShift (F717*3) 0x24a3843d0b585ebbef6925d8 2878 5, 319, 688, 134, 289⟩), (717,⟨rootShift (F717*717) 0x25eb5e2aa6ca0802d9155114 2882 5, 307, 457, 219, 326⟩)]
private theorem check717 : (certs717.all fun (r,w) => w.check (F717*r) S717) = true := by decide +kernel
private theorem sBound717 : T717 < (S717+1)^2 := by decide +kernel
private theorem matches717 : (certs717.map Prod.fst) = cores (exps717.map Prod.fst) := by decide +kernel
private theorem T_eq_717 : divProd 717 = T717 := by decide +kernel
private theorem fact_717_checked : F717*T717 = factorial 717 := by
  change F717*T717 = factFrom 1 0 (700+17)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_717 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 717) : factorial 717/Q+1 ≠ y^2 := by
  rw [T_eq_717] at hd
  exact exclude exps717 certs717 fact_717_checked (by decide +kernel) (by decide +kernel)
    sBound717 matches717 check717 hQ hd
private noncomputable def F718 : Nat := 0xb60f0b2f38fa379d9d3e3df58f6a7123af4ee8071c752d06ada1e589611201ea1356568d07713b283352b84a3ee54f88f5fd8626a2d2424f8631307e374f85b898059918f9361871144118b7fe98bfb3593ce2f7c257b9c25ca1d239c4c0f958038c103fe53de41495c385a5621db7cb4fb091195740093ff09b33e861ecc29cead25fc3dbd38c1e4751674eeb22f8c180b4013069f84f6937d9e99c0ec87ac479701c70e32b67516fcba7aafbc482e592f7be9875bf9e430a8be1698824e4592a988290094d502ed4503d46f59194c234a37ce461772827eb93b653457c52ec65761e60defb01684e6ac29e34d717e1f765085502494e193dada3e7bf8a46170fe489f69b68a1864acb8cd6172d2caaf478a709df67f566e48bc49828d9ce2a58bab4c711ab09383821279b084206567415a100bd1f164393b2469fc524331bfb74f4a1ac520672d28eaf1b68223f2b46384b79f2450ae9a4f23e87baa0f5afb524fd23d4323a815eb9808c57205da959acacdb59a2828f34aff1484e2618b3f27ccd477be15d17b2ab58fe6ac6cc9caad3605aba9447357a8e037d514bab67856d1e3ed55792477067e3fbb995a1cd910eb7842d1991cfba82502fe91757a62c4255e534f9cfab214f5b7ee5b69501bcf7214b81da2d6a924079b64d8eaf18c752f8d825b8dc461815bba009ba40709fa4c0342dc1966b3fc98162c789100b6cb672da3d9a631e0ea12db6b43d2d9fbf0b84ad2b26ed82f0ebd4b0ae2095618106e66c80004627c819449c970e7ddf0c132b2b3616f48532eb21722a370996f936ff54ebcc2d8b541822a0527900ebfa884be25ed76a9e538dc3ca0d6a9c674624ed9873ca67c9564b842b38ff086501c720e1b1692ab4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T718 : Nat := 515524
private noncomputable def S718 : Nat := 718
private noncomputable def exps718 : List (Nat × Nat) := [(2, 2), (359, 2)]
private noncomputable def certs718 : List (Nat × Gap) := [(1,⟨rootShift (F718*1) 0x25f22289acee425cddb47863 2882 5, 527, 621, 342, 403⟩), (359,⟨rootShift (F718*359) 0x401628669b66d2cb9d7e8bad 2886 5, 123, 250, 277, 563⟩), (2,⟨rootShift (F718*2) 0x6b53b901b1e8cec17b7210f4 2883 5, 72, 587, 59, 481⟩), (718,⟨rootShift (F718*718) 0x5aa1cf967195988ae1b409e1 2887 5, 45, 49, 619, 674⟩)]
private theorem check718 : (certs718.all fun (r,w) => w.check (F718*r) S718) = true := by decide +kernel
private theorem sBound718 : T718 < (S718+1)^2 := by decide +kernel
private theorem matches718 : (certs718.map Prod.fst) = cores (exps718.map Prod.fst) := by decide +kernel
private theorem T_eq_718 : divProd 718 = T718 := by decide +kernel
private theorem fact_718_checked : F718*T718 = factorial 718 := by
  change F718*T718 = factFrom 1 0 (700+18)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_718 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 718) : factorial 718/Q+1 ≠ y^2 := by
  rw [T_eq_718] at hd
  exact exclude exps718 certs718 fact_718_checked (by decide +kernel) (by decide +kernel)
    sBound718 matches718 check718 hQ hd
theorem band_709_719 {n Q y : Nat} (lo : 709 ≤ n) (hi : n < 719) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn709 : n=709
  · subst n; exact exclude_709 hQ hd
  by_cases hn710 : n=710
  · subst n; exact exclude_710 hQ hd
  by_cases hn711 : n=711
  · subst n; exact exclude_711 hQ hd
  by_cases hn712 : n=712
  · subst n; exact exclude_712 hQ hd
  by_cases hn713 : n=713
  · subst n; exact exclude_713 hQ hd
  by_cases hn714 : n=714
  · subst n; exact exclude_714 hQ hd
  by_cases hn715 : n=715
  · subst n; exact exclude_715 hQ hd
  by_cases hn716 : n=716
  · subst n; exact exclude_716 hQ hd
  by_cases hn717 : n=717
  · subst n; exact exclude_717 hQ hd
  by_cases hn718 : n=718
  · subst n; exact exclude_718 hQ hd
  omega

private noncomputable def F719 : Nat := 0x5981fae76e32f26e4f21ed0db58b9c92438d1aee990372cc3fc6ef9dcfd78ead71144b4ad377f10dc6658be74e96949f8db26ddf883e3fc66171387f9998ea75ee4b8692296bd2b9be2d76135b9d608580a041753f8dc9ad78b335df5345c0c67fb471302de832dd87d651b97c722ccfa694868235a7955c2dbe89dfe07edaf90e29c04186982c2c15df9b3aaa75e04d0052df72a9a56aa8b28bb44c6fbb9bed8ed53897970ba38a6766dfd57dca0fbbb6c6a9b62c29de62a5541fe93685653cff835d76a8f6c0eb19f557f45e34dc230fc99da3b714095fca5f8ddc46123cb3c56cf7b4efb86723e44798613069fcb7a1f56dbded4102b3c45519ac6ca90ef0101a03bd1c4d4ba38a4f3d6474827f6d2773be5d885438041f5e603e2fdb7f0e4d4200e73be576e722067add062a17e62a8fef39213ae3dde6c1de9d46380959a29b32d2693c8eb81d1952c2892d104efa44a6c97af6663ab90e71f29266e8f22bdea8ad48afd6c8010e52dd5f48c35445bcb736d27c37d0c06efd2fa49dd6569e38501b843d5f18e9e1225f8b066f7209332e67f3296cd7609a0862b143240bc3f6d2e5f3bacf047bd92fb3cef07afdd4f03c84ed7d49722109d7c4e208b0214c53f8035150ce537a3f28336e1749178c037ee0439e00229c59cf66baf6e5813e6500a42261b7d9bd10d54fd1304ff4eed8cb57d73be44007eb054accaa1881a1e95e0ce057e27973c0c97dca7270e980f8bd71740e6236c78aedc00207b8792123a0b2b959427dc86e3e3dbd7b09adb40b7f91fd567ea4e975de204515b188b7d3c43da3f290a7372ee2ac12b40a0e445ad8d0d1d147e4c9839b515b2319577d1a2148daf373911a1b5e01910450844ac502a03dcd3c94e15d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T719 : Nat := 719
private noncomputable def S719 : Nat := 26
private noncomputable def exps719 : List (Nat × Nat) := [(719, 1)]
private noncomputable def certs719 : List (Nat × Gap) := [(1,⟨rootShift (F719*1) 0x6c3c48d7dab8b796148d1b7f 2892 5, 6, 19, 7, 22⟩), (719,⟨rootShift (F719*719) 0x409583aba4fd67dcdc2cf60a 2896 5, 25, 26, 1, 1⟩)]
private theorem check719 : (certs719.all fun (r,w) => w.check (F719*r) S719) = true := by decide +kernel
private theorem sBound719 : T719 < (S719+1)^2 := by decide +kernel
private theorem matches719 : (certs719.map Prod.fst) = cores (exps719.map Prod.fst) := by decide +kernel
private theorem T_eq_719 : divProd 719 = T719 := by decide +kernel
private theorem fact_719_checked : F719*T719 = factorial 719 := by
  change F719*T719 = factFrom 1 0 (700+19)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_719 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 719) : factorial 719/Q+1 ≠ y^2 := by
  rw [T_eq_719] at hd
  exact exclude exps719 certs719 fact_719_checked (by decide +kernel) (by decide +kernel)
    sBound719 matches719 check719 hQ hd
private noncomputable def F720 : Nat := 0x880939aa19d904feb581afb044461f94f96be877f8164a81c70292973afdff94530b3f5a09d1f9beb5577b3a8791d4aac58152d0c519e3f1c155861212ceae46d5013e3b07e81031d54c686212c1c14a5a352e89b506208883354a73ae5a38f51448bcf214dfce67e076f04840992e3f9cfb67fceaea444b20b0e31578e2c4b2ecaaa9e976e94f139c55f31415b7a2b430a5cc37529d654ae1215d4e9ba3ebb194e4a1899d7e722997d294ad7a906a885f085f1f3614d083c95bcd917e78b4e4dfed8e90853b68e5954bfcee555f1dec8c7d9cdad6b8e8071c8caa45b76756bd085052bd8980a63fae78e18bcad15517b062b0201508732d50a1cf0b25bcd2636ea0d4d9580e6146ca1b19fa75f27d846287cc84eef64d873930b3bfd20c72ef38a461c35949abaf7b3f4f901e821721a33d7b293499c8a551cf5525cc5d1a4cebc62bbf136a36d7b7616965d9a049eae4cca0f9f7deade4c57efb063119ed9dacbbc28e9ec27d45942b08a86ce00d10001959050656f132fa9fc8835fa80e57d5ffbe5c8873386101e703ab6488fc22da4e5ef77ed617be7fbd279abcc3c3151632e7c9c222a0d9c53a6cff97f9a743ba20f66fe5f490c1973850a1f3e342fde3e1a7c88b1d2957baf83b21e20f91edb0a4d0f94a025bf35166e3e8d08739d34d30b128f6160d08b52f946e56cb52886699f739a4d2a9f65e63a118c7ed00700c29fc2d90c93c7d862bb89ec76e68af8346f0d681b8583d6171a837b0f71d1c30bb6ee84a04d31da26e349d192e16700857ff961553ae8230aba3e24d9258d034875e87c32aab42aee7469488976fd08cd8adce73134a2b0d9bc76a6db235af1174b66cf4c99efbd7215aec789dbcea2ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T720 : Nat := 7244150201408990671659859968000000000000000
private noncomputable def S720 : Nat := 2691495904029762901630
private noncomputable def exps720 : List (Nat × Nat) := [(2, 60), (3, 30), (5, 15)]
private noncomputable def certs720 : List (Nat × Gap) := [(1,⟨rootShift (F720*1) 0x15f2ebd7b0e2acae2263134f 2830 5, 248765828119698675491, 542774824280333737431, 1196901050670336579467, 2611483105894864687636⟩), (5,⟨rootShift (F720*5) 0x13a1b749164f9d8f76b9471f 2831 5, 236995962546842060499, 316202114989970231632, 1923877779026825663140, 2566854794373351826021⟩), (3,⟨rootShift (F720*3) 0x19582be1212d749e6ac3f4c8 2831 5, 1656675931590611108533, 1953641488196156509527, 865662723829376673814, 1020836109108079228469⟩), (15,⟨rootShift (F720*15) 0x16ab32699531b72bcc566860 2832 5, 929125182426351131302, 1908968797860425861855, 873859764696192390747, 1795421172585552795542⟩), (2,⟨rootShift (F720*2) 0x1f0a5aca743c32598a807391 2831 5, 319590409822900326674, 598303126433640488635, 1235454683285374927181, 2312886672620540821991⟩), (10,⟨rootShift (F720*10) 0x1bc36f880e8bc134870e38c9 2832 5, 216417286873104552827, 2087453176207947965364, 196630469833813056574, 1896599410908075904405⟩), (6,⟨rootShift (F720*6) 0x11ebd47ab2eddf9927ad73dd 2831 5, 19246483652060056452, 1291302952624220644787, 33465394165194619607, 2245291299827838995829⟩), (30,⟨rootShift (F720*30) 0x10077ada8b37f454bf7ef524 2832 5, 217876494060491257410, 658672532337241757863, 768858221814309263557, 2324370943063438930209⟩)]
private theorem check720 : (certs720.all fun (r,w) => w.check (F720*r) S720) = true := by decide +kernel
private theorem sBound720 : T720 < (S720+1)^2 := by decide +kernel
private theorem matches720 : (certs720.map Prod.fst) = cores (exps720.map Prod.fst) := by decide +kernel
private theorem T_eq_720 : divProd 720 = T720 := by decide +kernel
private theorem fact_720_checked : F720*T720 = factorial 720 := by
  change F720*T720 = factFrom 1 0 (700+20)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_720 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 720) : factorial 720/Q+1 ≠ y^2 := by
  rw [T_eq_720] at hd
  exact exclude exps720 certs720 fact_720_checked (by decide +kernel) (by decide +kernel)
    sBound720 matches720 check720 hQ hd
private noncomputable def F721 : Nat := 0xfb0acd44e053765eb44474b6c2c0004ce9443c119c55e6363e80f93787b5fb81d5fc450ef51990aa6dedfbc2a4c8492ff728ca216e6e805141fbee0fc6df30d6416d6f82e7b3cdcd1491d5cbd192b72b292dc34e97f3dd08dd830ef394a0af4b9eac42b22858460d3cdf11feb665f3b211fc931640b16d680f1f6f63d1896d79dbfbe3b82292b2bf326e27c3cec7308bfb61dd5b179705d7ae4978766cf322b659b94e1a406cbcdb5f09903c700bea0a82406848ae542456ef6e3ae06662a6651c9d773f1d0b3cb9066e513469c62fcf13450711a11a20981792e13fb448da5169d4929d7dd0393e6dfdf93fa1c5d8369b64caac19674fb91fc06f0a8b63a7d5028d7d7b575858bcdb1b452709f86475e50adc98d6928e1b5cdc9a0c81d4e9e1087c3460107d90923e8558fe809448aa95995451b24de3e41783eaede0cb0352a2505b140ae28b66f51eb3cfba6401286d31c46e4d0b71243634d494e10c86a43318d013fd5faed5be9cb35f85e5389c5076760df9e3188d0eef916da2abaf3c1fee6822368ddc01a2f503cd41af5d2fcac1db1ecc8c2c8a50bc714e2523b30e725604fcbc410bc46e71246489211965e1472934a50119c6e90bb1ea87016bdc80edb9ee7f6d88464ff6af2d017cd380c6f164c243811d018f97da00d0c5d2ea4a3a09f14611234ffbcae2865d76866c7ffab779c319b5744c2d5ec1146f71124821f14d85fdf23fd2361e66052f2cd6fc41a12dab78da2992c38b814aee600b1f0db62095a670e1180737d7fdeeb875cf3aca4d0d42a2cc9eacd31a1b97b7ad5294cdd48f9e3986853967052fee1503661b1d4e7825c12f6a5b58ec5e20114e6399afaeeef7cfde88d8407db111d93708a6e9847dc1bc2d3154700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T721 : Nat := 519841
private noncomputable def S721 : Nat := 721
private noncomputable def exps721 : List (Nat × Nat) := [(7, 2), (103, 2)]
private noncomputable def certs721 : List (Nat × Gap) := [(1,⟨rootShift (F721*1) 0x40a0fdf129dbb12b178cc78f 2896 5, 129, 514, 64, 255⟩), (103,⟨rootShift (F721*103) 0x65e39fbd066d271c3a94c981 2900 5, 53, 278, 102, 535⟩), (7,⟨rootShift (F721*7) 0x61b5ad3a405cc5ec5c9a54d3 2898 5, 323, 369, 316, 361⟩), (721,⟨rootShift (F721*721) 0x4d055dcb3709616f2e851d72 2901 5, 47, 228, 114, 553⟩)]
private theorem check721 : (certs721.all fun (r,w) => w.check (F721*r) S721) = true := by decide +kernel
private theorem sBound721 : T721 < (S721+1)^2 := by decide +kernel
private theorem matches721 : (certs721.map Prod.fst) = cores (exps721.map Prod.fst) := by decide +kernel
private theorem T_eq_721 : divProd 721 = T721 := by decide +kernel
private theorem fact_721_checked : F721*T721 = factorial 721 := by
  change F721*T721 = factFrom 1 0 (700+21)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_721 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 721) : factorial 721/Q+1 ≠ y^2 := by
  rw [T_eq_721] at hd
  exact exclude exps721 certs721 fact_721_checked (by decide +kernel) (by decide +kernel)
    sBound721 matches721 check721 hQ hd
private noncomputable def F722 : Nat := 0xfa58e696a257fd33f313d224910a9eb81140872df5822b9ffaa01ec787ee0ee93683355d479195d2b06646a63a554ae5679f7adc3d22823e6c1a57c9ff26fea69b9350971af9007ccbefee0f6535fb65ee58d45b9e0dffec2ccecb52b94f2478fbce71b6a1204231381243ea215d95d6d24d3d1171d62dccccb1d7ddf4bb49e82d0f704a40078b867943652e1fa1f7da7e69d06fcd68f8420369e8868c27e4c96f7c419e087987004f26ac927fb26c61a9ef979d207bc0e7fb6e61cec52a88d3c068ae5f9411bbf5bf2153cc402f27c2d5c9a4d42cea51af62130c2124b296943ab90891b3cde53de1d3a15129467da3087506d80edf774c602db015357a2d86bc075f50ce2c7a04251b6f0da6591df22e4706d196a0126c10b4d7cc09b4bc49df54fcd6b351c8615dc8e76146233756f842e41f5761848ccd24420b00a7fce841eedeb7f5921c8d6453dcc76026b00193da084d131766bf1f09a746a4647cf6a3128e4ae2cf9228df30cef5195d0f82439d6c3ca53e7fbc7c9d8c12b02575a30be889ec2727148c2e8588e5eda06951ce194580932398611c577466da7238b431a653ecc1bdf4269ff16f1a1a1d2465be6b6d62fe85a50aa55ffbef9dd98e42962c8c13dbcf812e03479cf216bb90b3c5616dc218618c1bb67a569856b3abe795ee888c38f8af9f0842a319fa8f59f3ce3f58dd766c660108cadb499b66a2a22f742b7f7d48e3dfac7703b4b2f529a2102753db509ee631815b3a77011def1887623cd2f513f8e45026bbfc5871f0dbd0d845bf555928018ce3efeba3693e7c84bfd45816e676e0bae2fef596c5484b0f72f045a387fc2af0820e970e72e0edbc38bf9598ec7a63908d634fd3bc0eed657d5d78c9dd432cbed4dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T722 : Nat := 376367048
private noncomputable def S722 : Nat := 19400
private noncomputable def exps722 : List (Nat × Nat) := [(2, 3), (19, 6)]
private noncomputable def certs722 : List (Nat × Gap) := [(1,⟨rootShift (F722*1) 0x40b7f07262b9e928aa941376 2896 5, 5534, 11131, 7203, 14488⟩), (19,⟨rootShift (F722*19) 0x76c791495c0269cae9aadc65 2899 5, 8032, 10427, 8307, 10784⟩), (2,⟨rootShift (F722*2) 0x5b869ab8bd4732193a6a65b8 2897 5, 1585, 6483, 4622, 18905⟩), (38,⟨rootShift (F722*38) 0x53fd65aeafcd04cd72917953 2899 5, 1245, 3169, 7459, 18986⟩)]
private theorem check722 : (certs722.all fun (r,w) => w.check (F722*r) S722) = true := by decide +kernel
private theorem sBound722 : T722 < (S722+1)^2 := by decide +kernel
private theorem matches722 : (certs722.map Prod.fst) = cores (exps722.map Prod.fst) := by decide +kernel
private theorem T_eq_722 : divProd 722 = T722 := by decide +kernel
private theorem fact_722_checked : F722*T722 = factorial 722 := by
  change F722*T722 = factFrom 1 0 (700+22)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_722 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 722) : factorial 722/Q+1 ≠ y^2 := by
  rw [T_eq_722] at hd
  exact exclude exps722 certs722 fact_722_checked (by decide +kernel) (by decide +kernel)
    sBound722 matches722 check722 hQ hd
private noncomputable def F723 : Nat := 0x7c48c74c9304af917856ea67f91ab9ab3e7960757e55bbfd326e8d618e2f34adf30144e94acd5d2f2c3b7b1a83881728561482a5739b28b3c0d0724eed57461770b41c7060a051b8258401d30b5ffb35d3aedfc46cdf7386e8b2e209a8df50456e10de274ec0b3228aed72fa7d787a6e60ba6c850a2166b19ef4b4d9f61ca33a97a7cc0e3f44677cca84627a74c8b52324193b404c2649b4769314496a1b73251b3e736e1851db7e1165614b487b090b8bea3cdef768dec203c098abd2dce3f2ba0fab1b817f180607ab7c25f93cb4d053e57148c5207146df6630d0de3245bcc5a1f8690f12bfe421c070d579241697657169dd18409610c810453826774935b349b30507300a00a8ed30cf8d920720862c20f4a95bfeb38d8eb057c76c2bed2560cead8c55821c3aa4d27c67c2d6204a83c4d8da90c42add356e0f325f8f4928f0e10d72fd33966c930dcf707ccc140f29d3a39919d53c6eab7b6516cf369292a148c78962470e289cba02f9444ef964cebb854f2c71b1d505c91a31afb4ef36dcf7462110132897db3bea506d6eff3af355d61d99e22a96ab54c188c0355e46a68e640762ee07bf237295ac32014eb5abfddba9d6fc0b71a2665251fb678e949256de98f4626bf1b9eafc61f7ea539d38b741fbe67f48bf0e9738500495fd2fd3c59f876a332a5a39420e4b5f1619f35f0931f8496ea7d51bbedc0bd32361dfdcc03bbdbed136626a98ae371464f9d4188c757a7bb019ad19769c605b45d617b0ec9b61e0f8da6d5f25d7cf636be99955dde43c9a3ab88dc83aef27ee02e72e7d12b6aae92237e62f4316429f82c5f949dc8c45da7dbb59b89a1fe339e89649296a1f7b9c8c2bea211e245f4959a5a551209e5fcbb6fea154bf544a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T723 : Nat := 522729
private noncomputable def S723 : Nat := 723
private noncomputable def exps723 : List (Nat × Nat) := [(3, 2), (241, 2)]
private noncomputable def certs723 : List (Nat × Gap) := [(1,⟨rootShift (F723*1) 0x5bda494d0742717bbabe28f4 2906 5, 206, 555, 85, 229⟩), (241,⟨rootShift (F723*241) 0x5eab036c25bbf1f6b871c608 2910 5, 319, 709, 9, 20⟩), (3,⟨rootShift (F723*3) 0x6a0ff586b4f3bc11eb1dbf38 2907 5, 63, 493, 40, 313⟩), (723,⟨rootShift (F723*723) 0x6d502ed816b9e123b138cb99 2911 5, 564, 661, 157, 184⟩)]
private theorem check723 : (certs723.all fun (r,w) => w.check (F723*r) S723) = true := by decide +kernel
private theorem sBound723 : T723 < (S723+1)^2 := by decide +kernel
private theorem matches723 : (certs723.map Prod.fst) = cores (exps723.map Prod.fst) := by decide +kernel
private theorem T_eq_723 : divProd 723 = T723 := by decide +kernel
private theorem fact_723_checked : F723*T723 = factorial 723 := by
  change F723*T723 = factFrom 1 0 (700+23)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_723 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 723) : factorial 723/Q+1 ≠ y^2 := by
  rw [T_eq_723] at hd
  exact exclude exps723 certs723 fact_723_checked (by decide +kernel) (by decide +kernel)
    sBound723 matches723 check723 hQ hd
private noncomputable def F724 : Nat := 0x7bf0f29320a60e751ce2039a7ba7bc9f78f6cf4f873e95e5eaa39e6c5878ef1bcc9c19db5fb5c80bcd97eda22c97a73ada77ee5788b241b6bcf961453b4b986a4b6c5141ac2c2e1875cce42aa22d9103674501cbef602a3026029301e1df3d7c9006956c5e81cb4b4c201b3b14455322b9dab4918e5118f3efd5f2060705cc7f055fe571561eb3f85afab2a9c319ba42709b49095016b34ce988168493f8e51c5bec5d3112921c2ba630f9ec833b69a2d0277d18b8886042b575e9e265724c4ce0de949a415e7791280495bc081d0c50dc3b9f42de838d66602c24507199579aba053305e06bac61bc4f8bd13a14ac602033d3fd39ebeacd634567a12028c36287ec4736c5bb0189212c69aecd225a784bde24430ec861c16333bb2d8717a0bfffbaf6d5b7a959c7b853c2d95532026bac927bcd27358824fb1a056f56a4d3ce8b6b76909dc8ec14b092cf65a4c30dbef5d63a63cf6601464e230285ab8adb2de45066a6df9dccff87aefb469e1d74b628ac5813211d9c5b55c5711eeb90042e95d045352e763282c57b6fa72f940fca39787a70d867ef55a32ecfa4beefad291ec234f9489fc755b3ada5f8e61f2271d91b520d47fa0230731290d699cda88d57a3c8edb5419cfa1b7bc95aa40dcf7c75a0d781449d9ed14a0032ffbd0302a9a7ff2d3ef10b2ccf1aaf494e25037c48cc591318e3bc0209d5a314483e05074eb70979958e728ad877fafd831aa1ac2ae0c382f6b80c23dbf5954003b6456426c8769a49b520be836948e6067515d44c7011659a81efb3ecf180822a697241d8529613761c9157f2c928ea18de69b5613826ca9196890c879324b9bbb877e66ff5e1eb13adf8d6fc7801d448294b92d18eceb7cab8529f506aa584fe6aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T724 : Nat := 379503424
private noncomputable def S724 : Nat := 19480
private noncomputable def exps724 : List (Nat × Nat) := [(2, 6), (181, 3)]
private noncomputable def certs724 : List (Nat × Gap) := [(1,⟨rootShift (F724*1) 0x5bfacf3e9e1b961c4c872fbd 2906 5, 6892, 9701, 11117, 15648⟩), (181,⟨rootShift (F724*181) 0x6d6387747c28e7e252f95aa2 2910 5, 1843, 5114, 6093, 16907⟩), (2,⟨rootShift (F724*2) 0x410a1bd4423a8e4f300d1b1c 2906 5, 5227, 5264, 17235, 17357⟩), (362,⟨rootShift (F724*362) 0x4d597c3f28c740a966b5abee 2910 5, 10205, 11291, 16811, 18600⟩)]
private theorem check724 : (certs724.all fun (r,w) => w.check (F724*r) S724) = true := by decide +kernel
private theorem sBound724 : T724 < (S724+1)^2 := by decide +kernel
private theorem matches724 : (certs724.map Prod.fst) = cores (exps724.map Prod.fst) := by decide +kernel
private theorem T_eq_724 : divProd 724 = T724 := by decide +kernel
private theorem fact_724_checked : F724*T724 = factorial 724 := by
  change F724*T724 = factFrom 1 0 (700+24)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_724 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 724) : factorial 724/Q+1 ≠ y^2 := by
  rw [T_eq_724] at hd
  exact exclude exps724 certs724 fact_724_checked (by decide +kernel) (by decide +kernel)
    sBound724 matches724 check724 hQ hd
private noncomputable def F725 : Nat := 0x15d8e0f5e4b754942f56bca9d80f70039a82bfb2a72325ff55784b747fac69e5c417a8cbaab8b0718f6b24ab239b5e2806e80d03b19298849db5ea6bb4f5c78159d81487e960906c361c1cb7c313d33cd0935c50642237c1e3ddec2be8399296834af531cacf3ec504436f68a2c34c88ff2fe15e04113c3afce2939d047254e0f0cdab3d0ff3ec94d90d87fbba67234b298a8a6f00744b9553b83274bafa19ccc07eaf4b53de438c4d721550b16da4f82edcfcbe66c099e1dacc0d15ef36eb37f00a846fc1dcca9b5ec2ddf8fabba499943092b341f259c4f363920d434eb8dab55069d1d70a7aa68181e80947f6cb4064b78936cd7ee8f1ad7a62e32c6f991978458bd4533c6ce4a20df6b90caddaddbe855360953392e749a2e36296b321ab9c8021a6254db6c508480b851e5ad58d9d3032be65462c59dcd08e6e0e04b6b39a0136a7d3acd5115b0c2fe0a99ab9d2c2b8b1a589b940ee3da03a9c3a96c39152f9da4b668762fcacbd12b7e0591e6d514204b195389adc45704c8ea515ab0b1008f0aaa5cbcd47bbf4e18d98cc5329ceea69a497ae99ac9d854542b0c00b7de91bc3ff260da51c184485b83c8f0a7ed9d3655e304fc92facac89346aec3ef5f4d27afbad044988d5f20ab137c81972f5ab8f62192bca4ffe58b4bb393b3139078000155bb27b49b79502055a6559b58d6aa6b1a6c4e484cec4414b95cd7251f6831478ff904ff41e601be9993cfb57eae938317c247199eccf18a4db6ed3ad3326f8e2cd664c8b7a5bb083235cab29c0523e31a85ebb2b057b2b59d00590913dd6b7c58690700ed73aec3eab99de19ba4909eba39f421aca834a3f343a3001fe2b11f88fe21a814a8cc4a758bc3ba09974490dd81abf1284a5695cf6ec800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T725 : Nat := 381078125
private noncomputable def S725 : Nat := 19521
private noncomputable def exps725 : List (Nat × Nat) := [(5, 6), (29, 3)]
private noncomputable def certs725 : List (Nat × Gap) := [(1,⟨rootShift (F725*1) 0x6d8a3541600b42b9443ce179 2911 5, 6763, 12052, 6685, 11913⟩), (29,⟨rootShift (F725*29) 0x515d3aadac87554b0134626e 2913 5, 3438, 8779, 5839, 14910⟩), (5,⟨rootShift (F725*5) 0x61f9b69e8a49a0da9080e2c1 2912 5, 2726, 7883, 4953, 14323⟩), (145,⟨rootShift (F725*145) 0x48c63a9e1fb2f0bb37174e50 2914 5, 1720, 1789, 17549, 18253⟩)]
private theorem check725 : (certs725.all fun (r,w) => w.check (F725*r) S725) = true := by decide +kernel
private theorem sBound725 : T725 < (S725+1)^2 := by decide +kernel
private theorem matches725 : (certs725.map Prod.fst) = cores (exps725.map Prod.fst) := by decide +kernel
private theorem T_eq_725 : divProd 725 = T725 := by decide +kernel
private theorem fact_725_checked : F725*T725 = factorial 725 := by
  change F725*T725 = factFrom 1 0 (700+25)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_725 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 725) : factorial 725/Q+1 ≠ y^2 := by
  rw [T_eq_725] at hd
  exact exclude exps725 certs725 fact_725_checked (by decide +kernel) (by decide +kernel)
    sBound725 matches725 check725 hQ hd
private noncomputable def F726 : Nat := 0x2b48ace8e3e1ce0148bab66ad196564fccbca1933d0e3255fbf9e242b03d39402e21e2c05ffbd23978b35b34f3fc0b2b04f06382d79307670d986050a3fa12e6dc4d7d3d3afbf5327cc46052748a105f251983249d4d4a59c34539b215466af77c2259da7a5d1f4a371c12970eff5dc76e5145b42f40445fd89f24cd2d2dc84da274bfb960fcab64d698df46580ee0f02e358ba2e7f68b4625a126efdbc67be5b5016f6704fb6780d7b2e8ab3a3cad2d0493b03b3390747a43d3792631b8e90d720c4aa94bb4d9ae3492dcd50c70688a20d65a60b0d76123dd9a653123ddef65e7f359a46953f5394d19384da801f81dbf9af433fd2882f81a04239e76bb613c8e495a659ffd92c93ed2ed590db4e6cc4e19453e6ae2eefa0d4560bb5414a9432ca192ee102249d11572b95e56ec1f72a804982a267c15c30330f756bfec9e4609f6938123037d580caaa7ebe85d17c713dfe116142a4edce821451e287bf65cfbbcb4b4275072ca311596115f3c3cf10cab1036d56dc67b3d5364de2856d3b1d1f151090ff8c13264ff1c8d55d4179009ab5ffe6e733c111b427e86b3367e32121de00903a3008edc904da5b2d9fae23356a23b3559c1b7cf4d8650457debac087104f9e154d2b183f1bba5f4cd87febd8bf7201241838c74aace65c3b12103d711e36a7cd000603e36758dc634700c1e19c49b594c003d566826117412a50e8fbe5221da7d66295da84a8e7937d3794db1a48143ffbbbcff11f61d6d8cc9236d7d8627bcd5d61370f9d9577788f1a07aa6b227158b33099ce517b5aca6f0e2ba7ad40f7a8710332431c5a8229c84ad0a8740b0872d68c612c4db75e99ceaf386a714521e38d7c0df3afac3767ecaeda4d18b600cf2107cd3095e87c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T726 : Nat := 146426514344294976
private noncomputable def S726 : Nat := 382657176
private noncomputable def exps726 : List (Nat × Nat) := [(2, 6), (3, 6), (11, 12)]
private noncomputable def certs726 : List (Nat × Gap) := [(1,⟨rootShift (F726*1) 0x4dd2a2b85b41f764428975cd 2901 5, 213706260, 299515253, 98746877, 138396488⟩), (11,⟨rootShift (F726*11) 0x5ddb9a454d87fbe62c36bb32 2903 5, 5828573, 71635998, 27643274, 339749287⟩), (3,⟨rootShift (F726*3) 0x59dcad96d4fe9e436a55e896 2902 5, 40013447, 152595819, 61640805, 235074202⟩), (33,⟨rootShift (F726*33) 0x6c60af88ce74324dd86a2331 2904 5, 50099304, 345013555, 24162139, 166394836⟩), (2,⟨rootShift (F726*2) 0x6e0edc8b418feb90f92e94c7 2902 5, 135814238, 228000291, 122757573, 206081209⟩), (22,⟨rootShift (F726*22) 0x425e14abeab201f7b1de8b55 2903 5, 32800004, 277674847, 18975555, 160641271⟩), (6,⟨rootShift (F726*6) 0x7f15871a24cba1325254fe9c 2903 5, 289744878, 306798017, 193920743, 205334085⟩), (66,⟨rootShift (F726*66) 0x4ca274943fc566bd55e119e2 2904 5, 128419815, 284276111, 49864466, 110382315⟩)]
private theorem check726 : (certs726.all fun (r,w) => w.check (F726*r) S726) = true := by decide +kernel
private theorem sBound726 : T726 < (S726+1)^2 := by decide +kernel
private theorem matches726 : (certs726.map Prod.fst) = cores (exps726.map Prod.fst) := by decide +kernel
private theorem T_eq_726 : divProd 726 = T726 := by decide +kernel
private theorem fact_726_checked : F726*T726 = factorial 726 := by
  change F726*T726 = factFrom 1 0 (700+26)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_726 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 726) : factorial 726/Q+1 ≠ y^2 := by
  rw [T_eq_726] at hd
  exact exclude exps726 certs726 fact_726_checked (by decide +kernel) (by decide +kernel)
    sBound726 matches726 check726 hQ hd
private noncomputable def F727 : Nat := 0x57f4c691b13054d408c1cf44adf087e71584a93c5ee6f5d0e8ed9cd040bac516c1c4dbad02dcf3e5ab100a6d0b91729e3d5a7ac4b1fa593a644dafba5237d8aabebc9f7525b7cdc3e61c3a4de0f4743bf5dd5bbb5e33098ba99c49293160bf9ee4c33c5068bea2ee2337fd879a4934fc5dd0bec264d8f679252f480d150e2fcd7f2450940b36f5fc387884c4638f289c3b60a00ac232ed12f7886b4a56f913fb54cc796b03b9d9186e6d47241948d6b90b476710b7243d10bf4db8d0315f51bdbe57da24c44473a39f6c28440cb9e60357e3700fd75f32191956d83265cfe9260c46758babe70a84b2b36ce3d76ae5b9978a7f302956a2b861f49276e7c2c2b0dd72e6d92f74997c9a26d71522892c22443035b5863ce619e528d0e25fd1c78faa0c1b805d9ba20a2271c6244df71cf37462c3f18336180baeb23a8855302fe2ec382755375df6972cbcafdbc3b84fa743bf43346102678e859cc04aca26cfd38a91b5c6cbbf0a4a0b4f5792e2ff6cb7d6f7670d189f79e941810fec63c9f5f8fda01c918b5f4b5f53d058e6c763ab8d859c0344453f316fc0d49450e9ff1994e46ee70ce5a1c680a457f4e900245f06d980fe9c67282f602e2979604a6bb0d3d5e03547f35e38447dadd7fa19009975995c28b5afb8ca9b303ae4cdcb6905609f824728e2dc541653696d30bff6996f6318d89edb7d9d416c7c4565b01a8aa4786e299e16bf00287d046fb5fa93c87f25b10d5d20d84e283649119760e94a5439c453f5e1e8a59f1820d2a71237a178030670e50762d0e84db0fb9f59c381fa3b0231bcc48cefc7c35e5f8136c1ac6099305c55cf3fcea83c6fbf96419aefc86bac7622e6a7ef08931cfae40d76af966961bcf3c6df20cf513303b2b1655f8d3a437000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T727 : Nat := 727
private noncomputable def S727 : Nat := 26
private noncomputable def exps727 : List (Nat × Nat) := [(727, 1)]
private noncomputable def certs727 : List (Nat × Gap) := [(1,⟨rootShift (F727*1) 0xda5f3787fdf59a6b044e68e0 2930 5, 12, 25, 1, 2⟩), (727,⟨rootShift (F727*727) 0x81955e6a41e6180b944c1a87 2934 5, 8, 9, 17, 19⟩)]
private theorem check727 : (certs727.all fun (r,w) => w.check (F727*r) S727) = true := by decide +kernel
private theorem sBound727 : T727 < (S727+1)^2 := by decide +kernel
private theorem matches727 : (certs727.map Prod.fst) = cores (exps727.map Prod.fst) := by decide +kernel
private theorem T_eq_727 : divProd 727 = T727 := by decide +kernel
private theorem fact_727_checked : F727*T727 = factorial 727 := by
  change F727*T727 = factFrom 1 0 (700+27)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_727 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 727) : factorial 727/Q+1 ≠ y^2 := by
  rw [T_eq_727] at hd
  exact exclude exps727 certs727 fact_727_checked (by decide +kernel) (by decide +kernel)
    sBound727 matches727 check727 hQ hd
private noncomputable def F728 : Nat := 0x2a844e25f76df2899a15be36336ef45962205f4694300d8a2a115e617bc0059c37be68d6d005abbf0a7ed6061d9cfadf8365d4d722fe54c42f74f75fad15c3aac4ccbb491f42998d99180c50bb88b445f55c56800616ba356cc4bda26030d4908f8e871057f68e2702413896a9d27742f436394189756d79cf1995d8123e656dc6228b3dec2b383b8c648714ac62eac00f9aa40849152f6c5919184fc0d6e738cdfb9426e5cabecd9b3da2cf7ba111f4891d170639d5962be111f56a7a8b1d532caf984c248d723194e7c00332877c219339f2c8a9f158f214af275963f95300704740340df5ba196c2cb29a7aac0d1134aea7ac21fbb78501235257947a4c66ca565783dccd7fefedb568db312591b8610a982a879920f638b3199e745ec0c2cbf9a9f8a608ab1a8f2c6c4824ffca08c0eb52aa4dd21a582cf7c8fff44511eb5847f351b0d2d3190011b8b49a07a8792ada2d403a80c0b71306b4252c7448217b6e5a8a021b1529363764a44b49af16edea7e16f7bcb313d434590d47933feeb111644f169ecf9452bc9943e4af513238b25f7f90a8ad3f72e2551cdcedba6873abbed9c7451f84a2c4bbbdd3b6d3bd3be492255f7299e596dc809f0986b0ccd6194dd118e90feb5f3ed62c47c8b7c5f9980c6d841e4fe99e42e2cd10092d499baa6f7c6e4ee32f97dd12f6a14b8ffd0415a02435d7e781eb8741d49e8463eb3e94ae061c5811580653468b47fffb464ebe357fdc748da59af61cba253ecbd04c98b8d301d737eddd131ddc5e808d974e92d560e786b9f87527a492edb9509274b7340f53a64cd760305f9e49c2fc1a65e5e14d73ccb4f3f2c540c74fceba99422848bc757ed43e871b1670829fc6a0319df62fb57db0442e4d2a629ee58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T728 : Nat := 78895282303453716545536
private noncomputable def S728 : Nat := 280883040256
private noncomputable def exps728 : List (Nat × Nat) := [(2, 24), (7, 8), (13, 8)]
private noncomputable def certs728 : List (Nat × Gap) := [(1,⟨rootShift (F728*1) 0x4e858cddbafc09c6e9db48c1 2901 5, 180750822532, 262240132439, 114806178287, 166565147406⟩), (13,⟨rootShift (F728*13) 0x571caaf15dda7af16189676b 2903 5, 6001457383, 48442095997, 33906702350, 273685477603⟩), (7,⟨rootShift (F728*7) 0x76b6aff9765fec0af8ec6835 2903 5, 53580308119, 254866480240, 49429171199, 235120687561⟩), (91,⟨rootShift (F728*91) 0x41d9b8633e5370fb1d2dbcd3 2904 5, 18276047656, 201777971767, 8054166655, 88922585589⟩), (2,⟨rootShift (F728*2) 0x6f0be28f5d418857bcdddead 2902 5, 49000198304, 111901567081, 103902243961, 237281160585⟩), (26,⟨rootShift (F728*26) 0x7b31e822724153afd12096c4 2904 5, 73839922551, 229136980148, 18929437496, 58741044057⟩), (14,⟨rootShift (F728*14) 0x53f1760da3e557a60f3d56b8 2903 5, 19010520299, 33772237428, 141685246234, 251704198549⟩), (182,⟨rootShift (F728*182) 0x5d206aa82a93c23ee6d36517 2905 5, 18965483349, 273485804821, 3927095035, 56629442366⟩)]
private theorem check728 : (certs728.all fun (r,w) => w.check (F728*r) S728) = true := by decide +kernel
private theorem sBound728 : T728 < (S728+1)^2 := by decide +kernel
private theorem matches728 : (certs728.map Prod.fst) = cores (exps728.map Prod.fst) := by decide +kernel
private theorem T_eq_728 : divProd 728 = T728 := by decide +kernel
private theorem fact_728_checked : F728*T728 = factorial 728 := by
  change F728*T728 = factFrom 1 0 (700+28)
  rw [factFrom_add, anchor_700]
  decide +kernel
theorem exclude_728 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 728) : factorial 728/Q+1 ≠ y^2 := by
  rw [T_eq_728] at hd
  exact exclude exps728 certs728 fact_728_checked (by decide +kernel) (by decide +kernel)
    sBound728 matches728 check728 hQ hd
theorem band_719_729 {n Q y : Nat} (lo : 719 ≤ n) (hi : n < 729) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn719 : n=719
  · subst n; exact exclude_719 hQ hd
  by_cases hn720 : n=720
  · subst n; exact exclude_720 hQ hd
  by_cases hn721 : n=721
  · subst n; exact exclude_721 hQ hd
  by_cases hn722 : n=722
  · subst n; exact exclude_722 hQ hd
  by_cases hn723 : n=723
  · subst n; exact exclude_723 hQ hd
  by_cases hn724 : n=724
  · subst n; exact exclude_724 hQ hd
  by_cases hn725 : n=725
  · subst n; exact exclude_725 hQ hd
  by_cases hn726 : n=726
  · subst n; exact exclude_726 hQ hd
  by_cases hn727 : n=727
  · subst n; exact exclude_727 hQ hd
  by_cases hn728 : n=728
  · subst n; exact exclude_728 hQ hd
  omega

theorem band_609_729 {n Q y : Nat} (lo : 609 ≤ n) (hi : n < 729) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop619 : n<619
  · exact band_609_619 (by omega) stop619 hQ hd
  by_cases stop629 : n<629
  · exact band_619_629 (by omega) stop629 hQ hd
  by_cases stop639 : n<639
  · exact band_629_639 (by omega) stop639 hQ hd
  by_cases stop649 : n<649
  · exact band_639_649 (by omega) stop649 hQ hd
  by_cases stop659 : n<659
  · exact band_649_659 (by omega) stop659 hQ hd
  by_cases stop669 : n<669
  · exact band_659_669 (by omega) stop669 hQ hd
  by_cases stop679 : n<679
  · exact band_669_679 (by omega) stop679 hQ hd
  by_cases stop689 : n<689
  · exact band_679_689 (by omega) stop689 hQ hd
  by_cases stop699 : n<699
  · exact band_689_699 (by omega) stop699 hQ hd
  by_cases stop709 : n<709
  · exact band_699_709 (by omega) stop709 hQ hd
  by_cases stop719 : n<719
  · exact band_709_719 (by omega) stop719 hQ hd
  exact band_719_729 (by omega) hi hQ hd
end KihelFarey
