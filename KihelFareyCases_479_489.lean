module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F479 : Nat := 0x6e17006be95b5dbddd259e569cba49ad7365fea5a766c4a91f4684bdfbd5cc544a9a0a19741f8746c2de51efcc5cfa02e7b48911eeb9532be1a0248f20db4167607ee6c7aa96e4ae646343493721284213cc4151460a6c944d45d473199b479a86e6ee14b9cfb19788a092ba65d55cdb33ab269df4d37de296555d31b91dee7bb726e0404789fa47bba163100d62003b6e315f8d2e932a683d45d600f2dd8e5f1e5b371acc61ec32154e0ac04d169bb66f42ad4692cec08e0ddcaa73577ba5407a29a3752339bf21b9753144878440089d0ae53782c28c0ae06d4c0132e55557502a9d4c5897d3cb240cd74d17d178f63e19273d87d582c0f83b1f0793bed200121fc6431f35e5bdd9e1407d794164252ab6c734dd39e785b02a9341c35351ac84d66b1ec88b6438e0a1a4b54d02578f7c23d959452d792b6e2029198f030917a496343928764123333fee06e3404780545fb981bf9a4fcf4e76bda2338a69f4208fa7d190505c0cb023335e864ce48c552c47240c9686167b11cd36aca4a0e294c72178000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T479 : Nat := 479
private def S479 : Nat := 21
private def exps479 : List (Nat × Nat) := [(479, 1)]
private def certs479 : List (Nat × Gap) := [(1,⟨rootFrom (F479*1) (2816524407 <<< 1754) 16, 3, 4, 16, 21⟩), (479,⟨rootFrom (F479*479) (3852665404 <<< 1758) 16, 1, 6, 3, 17⟩)]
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
#print axioms exclude_479
private def F480 : Nat := 0x345e4b7b334110c625ad1331fc217b6008ed7dbef4c7c9befd5dd06f280b3259443daac88aae481776bbbbb6929f0549d1cb9b3717a8bd33f72381377716fa91dd62615ea551dcc114161621ec2f0cb8e3a1571e868dbe2f17e4d28dd4cac5cfe2f0015249fc125166eb59f6852ffea1a469e15610e80ad79b87b27b49d265ed41c07b7df0e404bbf3f33147df176dc175bf07468307827a8b40fad920bfcc604d2474e3a159f872afe78d25fb32a54708384e5ebe52ef98cf7a39c707a9454e67d5cdff86c25e05524f5a8162878897b7cc98c5d9fb65252fa50fe785b8d2e0ed9fb9b0a4ce011a24a7fa04e89534e01b40d10b5d3dc98be5a22f0e4a53280ab516ddf048b185e28585f4339d500aba9fdbb4275d9ca1c01b78ae9693e2865a1281f869811b38fa9388e7f6a5682f7565fd031cd90f1fe622c066350a0090bfc336cf8c0fcc93219ed480af290377c0da5abc17fa4b34bc9d025bedb46eddcb74b5161ea90fa7832274f9a70a6b20201465274353bbabb89ca537c9984545f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T480 : Nat := 149587343098087735296000000000000
private def S480 : Nat := 12230590464000000
private def exps480 : List (Nat × Nat) := [(2, 60), (3, 12), (5, 12)]
private def certs480 : List (Nat × Gap) := [(1,⟨rootFrom (F480*1) (3885118547 <<< 1709) 16, 1966247590348859, 3997941393452520, 4862945100582151, 9887752492174741⟩), (5,⟨rootFrom (F480*5) (2171847293 <<< 1711) 16, 6215520763216397, 6227198904323496, 9754477452448629, 9772804824917539⟩), (3,⟨rootFrom (F480*3) (3364611359 <<< 1710) 16, 2416685183370173, 4686814484462151, 4383409827742677, 8500995004797562⟩), (15,⟨rootFrom (F480*15) (3761749858 <<< 1711) 16, 1998773946946326, 6686103097161973, 2047319716306789, 6848493656319996⟩), (2,⟨rootFrom (F480*2) (2747193671 <<< 1710) 16, 904813308155617, 3129700280749998, 2776778333663665, 9604726027032557⟩), (10,⟨rootFrom (F480*10) (3071455897 <<< 1711) 16, 7214339681872687, 11827589068388700, 1493982456059369, 2449317795508277⟩), (6,⟨rootFrom (F480*6) (2379139508 <<< 1711) 16, 1619430336048133, 9159887464574418, 808590901515029, 4573584610518437⟩), (30,⟨rootFrom (F480*30) (2659958834 <<< 1712) 16, 3464944770327140, 7107565121009403, 3029397239547447, 6214136035264051⟩)]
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
#print axioms exclude_480
private def F481 : Nat := 0xcd8f67f8dc5f9f4482a5d79ddd30fe42deb9527f27dfc19135245675a1deb4ad17016b570b741589619d1efae54e126c46dc7904cf604affa3e44cc76422b56614f9b96cb38c4f5199c7fae8b53dd846b08ae423cbc2f70c20c870cfbaec402d3d7c7fbd2f923e3a697d40ce9a9e28a8767f1b993b5e7519503006298ccfa38cec44cc1a59ef7861597cd7e7e2b39840220b28a26d1e5d386409ea663a919514776ad984ff9ea013cd6f7556b3110005022c995cb91aee0f1937c52f510da8404f14667f607158b50ec732479be7f81899416225fc9ac28f84d8da5b62d3329365b86b07b386783c2b8ffe519c92c52fd7e01063639e093bbd66f0b0f135aa0ae8e4b5b8ce6f372736d37e565392a5c4dda8f9f2579e7b24aaab0a0b39af772bd74d91986a154db251785523f4b7003bbfcfb5f7a67db08d4d073a1d296f839aea55eef33dc78422ec6689d11e5849e5f88dbf6f67f4f46c219c1dd3a727e6f7cd4c19e23df6615d257dde40eddc14ecbfc45f50049c407d66fe4fdfc49f2b9b5d3fecff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T481 : Nat := 231361
private def S481 : Nat := 481
private def exps481 : List (Nat × Nat) := [(13, 2), (37, 2)]
private def certs481 : List (Nat × Gap) := [(1,⟨rootFrom (F481*1) (3848658470 <<< 1758) 16, 319, 365, 215, 246⟩), (37,⟨rootFrom (F481*37) (2926309442 <<< 1761) 16, 5, 18, 132, 475⟩), (13,⟨rootFrom (F481*13) (3469133864 <<< 1760) 16, 433, 457, 415, 438⟩), (481,⟨rootFrom (F481*481) (2637739685 <<< 1763) 16, 95, 326, 51, 175⟩)]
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
#print axioms exclude_481
private def F482 : Nat := 0x1816d501ff999b94c56d53bcba10d9523e246f64924eb75a0777609396ba24eb71bf5904d85dae063c254e10d76f71c10e648d1d7363c0452ffe91536d07bb5a7bf2cf944a19bc4d08901c579a0cac660582d2701335f3e5b5e6c35a9d823b916494a1822531517c50561e81d02bc4124953c61d1f4d02b28aafc3404e3dba81133545700701e89a540d23bdaab45ca96d6cd8ebc5172eb221792cca1a03820312c6e6ee8b1e2ea5982f564df384b6672058c312c72a247b608250956ded8509c836977fe2e5299ae7d25971e8984a8e5dfaba4613026f2b2f2154813a2c7f3954589a9ba58b9b6f6e92c7c1590e5d7bd4d4c00eb406ec3d4cfbbf63b452a9099daac407d476e6f361f4fd9cd69180ce5a664fde5951ed815de5a47e6986632443de0187484d50b38116cd0384ec3fba38c8ce49fb9e1202464815ca589a2d5a9c6d67530684209d45844ffb2bd7259e1242cd0cb92f37901f56ac367119fbe8efbbca8b91edf7c612cdd13936e741e2164562c36c33bd1f0930855c2ab27aa6453f214449780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T482 : Nat := 232324
private def S482 : Nat := 482
private def exps482 : List (Nat × Nat) := [(2, 2), (241, 2)]
private def certs482 : List (Nat × Gap) := [(1,⟨rootFrom (F482*1) (2635002020 <<< 1763) 16, 113, 166, 258, 379⟩), (241,⟨rootFrom (F482*241) (2556639480 <<< 1767) 16, 351, 436, 223, 277⟩), (2,⟨rootFrom (F482*2) (3726455594 <<< 1763) 16, 266, 337, 281, 356⟩), (482,⟨rootFrom (F482*482) (3615634227 <<< 1767) 16, 144, 373, 61, 158⟩)]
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
#print axioms exclude_482
private def F483 : Nat := 0xcb7073fdb0c0818fd733a8eaaca8b1294bca028623d54b67822def9f126381d1b0cd7efc9e8b0cdbb3446382a901950d91d241a765b438a7c7aaaf74893f86988d84162106ce60ff66a6a07b076c1d4964876154b45ba881e84f194414da5d041dc23dc300f53f97465994ae66f95bb81b1152131319f988324c0002c632f3046e03702bf7072256a188f82cb4168d1fde7ee2be5107e118ab77fa82a89900832f420b0c29696b9dfb01138a2156fb461ee0de8d99152d64b369acb251ccb4968ba942377b097b9c1269aa0c54d420ff79fa2bbf2aac21f2e4faeaf82ee327d81c3db0c49f631e1f83c672c44345b52351a73a2c45221e3a5c56bbe674bf5a804b7c5884c5aef0ed7099822994a84bf24699f97ee33b9760e0918b4c17e82dc4afdd515e7b630269ede029a9a45d0dbe1e23fcce322f80deb7e7d3949a5cd9e0ad1b699acbc1edf6bc9d2bc6025d22c1cb8b2b1a539692c874e5f431480720b06c56aa7d23c7c00feeef3ec353d3d8918cacf849b9fa3bae0e6eb3f61cb03b6b2b4c6afa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T483 : Nat := 54423757521
private def S483 : Nat := 233289
private def exps483 : List (Nat × Nat) := [(3, 4), (7, 4), (23, 4)]
private def certs483 : List (Nat × Gap) := [(1,⟨rootFrom (F483*1) (3828752320 <<< 1758) 16, 5373, 15593, 76601, 222304⟩), (23,⟨rootFrom (F483*23) (2295256384 <<< 1761) 16, 7564, 97553, 16701, 215393⟩), (7,⟨rootFrom (F483*7) (2532481617 <<< 1760) 16, 73836, 182407, 87991, 217376⟩), (161,⟨rootFrom (F483*161) (3036338793 <<< 1762) 16, 493, 36313, 2993, 220456⟩), (3,⟨rootFrom (F483*3) (3315796774 <<< 1759) 16, 32723, 150545, 30337, 139568⟩), (69,⟨rootFrom (F483*69) (3975500673 <<< 1761) 16, 65190, 204023, 12347, 38642⟩), (21,⟨rootFrom (F483*21) (2193193415 <<< 1761) 16, 29818, 91843, 46905, 144473⟩), (483,⟨rootFrom (F483*483) (2629546529 <<< 1763) 16, 48728, 110959, 87727, 199764⟩)]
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
#print axioms exclude_483
private def F484 : Nat := 0x1156ca19d44bc9c793ad3ebc8d9b3df94857a191417f3dd4094ff91ce83eb01cdac150847b2993806c26ca62fea94df002adc32f65e55200cd1d37e0ae0e56c2ef559cb5801f30d0efba1c7569f4bfda2b8be2c720c06b40c48cea68203775f1fbf8e8978320cb2913b70946743415c199ee86e1edc7e8145129fbc424c4195e785c77e32d96073e8af9ce0976580504c23ac4e48cbb1be22c548d7ec5b6c75bc981cf033effbc5a32b9f99b52041142d878ed549329b6bdb983fd58a5529168d92d76a14edb8af3b2155a4cff097a5824ccd8aaa223761c9b3ede6267288a278b5474953e801f6cb1954aa8eaa9f2343a3de760de7ab05db2e793a40064d4c56a8b4bacfaff4c0c5086c8e50887122f7131651b1d152a57474927494e4e0342acc242030710577fb8625f9327657c142fb214e0eecb11e5a72c92d19effadf0a988537c6d4c5d4c565340b3cc7196b16434dbf8c192f8bce5e52b94696bc85df37303c2aa4f6afe511fbd34cc4b9b30a2144fd8da60a1d62e45d5e1047918d876a21dc2a3bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T484 : Nat := 1207269217792
private def S484 : Nat := 1098758
private def exps484 : List (Nat × Nat) := [(2, 9), (11, 9)]
private def certs484 : List (Nat × Gap) := [(1,⟨rootFrom (F484*1) (2235538557 <<< 1761) 16, 476851, 677927, 373883, 531540⟩), (11,⟨rootFrom (F484*11) (3707221298 <<< 1762) 16, 58295, 449046, 91301, 703291⟩), (2,⟨rootFrom (F484*2) (3161528946 <<< 1761) 16, 4490, 14297, 342353, 1090116⟩), (22,⟨rootFrom (F484*22) (2621401319 <<< 1763) 16, 710303, 915080, 630378, 812113⟩)]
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
#print axioms exclude_484
private def F485 : Nat := 0xa0c91ba093d661d2b90f074e9f831c5ca8f4f4b15da2308a9e0d0379e0a10fc6a6d1e122e7e3299d23fc10ac7365fa6ba39d0038547ffb0872b3eb284e363d8ff8e598dfc897994ec045547708201bcf3ef62dfb414fef82bf5d71d46de403535048440df9c766fa65e651462b39b2c3739a69fa0264dc0d944ca1bf32dee001d68697275079016e11dfffda081e0df778717d766ad422408d046e4a95618029ce50c0adddc55c0bab6efe191e569bbd7945aa06c7c23502fcdbc83526e04e440e7089881b26533aa39810a2db9ea706f8d06016f59b490bdae63ed6d5bc5f4a0c7656d8f15c773203bc6bd4a5550c75c3eb438bd27978ea1f4b4ef1d0e3bfc4af0815d508dbc93ac96618c230be2d9378541372de470849c3199d43bcb3518636a113dff335b91aee83cd9b4b0ee00404feff6b0d9752eda5cd47381139a8174026aec5caa13f9f5aa0abb484640bfa4896769e619b2f88f72ec57a3669b1782f8dda15f47b3d44a433437af0334049c0c8c457b98b707bc28d901426c163607bcdeed0e62cc420800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T485 : Nat := 235225
private def S485 : Nat := 485
private def exps485 : List (Nat × Nat) := [(5, 2), (97, 2)]
private def certs485 : List (Nat × Gap) := [(1,⟨rootFrom (F485*1) (3403795219 <<< 1776) 16, 21, 163, 46, 357⟩), (97,⟨rootFrom (F485*97) (4190436888 <<< 1779) 16, 201, 350, 143, 249⟩), (5,⟨rootFrom (F485*5) (3805558746 <<< 1777) 16, 116, 363, 147, 460⟩), (485,⟨rootFrom (F485*485) (2342525434 <<< 1781) 16, 22, 243, 23, 254⟩)]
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
#print axioms exclude_485
private def F486 : Nat := 0x1767227a9a9ed024e2101114a7c0bfd1072066f4de5a0b554d0804f9748c43bb5bbcd252974f6d698f2a9b2c70d33d7387944bbe8f4638b3e83286e4410ea01b8924a8bb306cfd74f1a455d84c4787007294b219aec46d2db127d27b8c8a02b45a00b843c25d2eb795064ad7081f573679d3aea9f229fbbc3b5ade5065ff97c731f4e462f99716665350c982d5200e6dcc44b0995f3ee11a3ae51537c1b758966e959a06392bf89cfd440a4231053934a8dfe1ec47233b7eba742917cc7e28767bbb4fb7626d1c59ef00144be0deaf3744d6aee25cfcfb46c6c50d68a019bc2aeba709f99f172f1af4092e79066197ac98e7944efca750922d73cb40323f9e5c3e4bfb138038a475ed4b04589f5f4d24efbbfa87e3e31ff3a99fe32a228da8d70983fdc9bf4b5985b219a9e839403b4e53474e06181768161c2d528563d1076dd8592ff8f92a9c2360590b885ea8afb9cb4e6ddbd3513b36723671268d86f20749bc65b53049b7d142087928d53bef7157fd78b8dff335e03ac8a0be5420fe68ce30d6fe644c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T486 : Nat := 13177032454057536
private def S486 : Nat := 114791256
private def exps486 : List (Nat × Nat) := [(2, 6), (3, 30)]
private def certs486 : List (Nat × Gap) := [(1,⟨rootFrom (F486*1) (2597194252 <<< 1763) 16, 15759863, 56952256, 24064189, 86962041⟩), (3,⟨rootFrom (F486*3) (2249236201 <<< 1764) 16, 17147279, 36952441, 43744273, 94269048⟩), (2,⟨rootFrom (F486*2) (3672987336 <<< 1763) 16, 12581389, 111164758, 652908, 5768867⟩), (6,⟨rootFrom (F486*6) (3180900340 <<< 1764) 16, 98765907, 100023611, 25100690, 25420327⟩)]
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
#print axioms exclude_486
private def F487 : Nat := 0x4479651587047a509dbe98c2fc5dff026c2a8803a7ed519da32ce826315dab518f05699ee0607239f40728cb53a2b43b93732b7fbb2c55adab0c660ffbcbf44adc731d7d4e27b3f6c0f6355e7deb1232d098e9d1b4d5d3d1769593f0835d83fddea092995e8338c8eaa117811819c89c64bdba95ae5ec3cd716c922d833eff1a3d16545d3410efdf9a8fe664a89114619f4c6a691554698b84f8c8b83495153d70e31dcd9907ce2684eabf7f8122c6a45cf22a9b13ac1ae2aa5a5f87496f495c838d56a92669ff44f3138fff7c494d0c9ef2297084e0d164416d82be2222f0b72d4f1f789de3bf543cf8d111bb9db1651a05f9abaada6ff0f8e43a0d408a86daaecab08ed2b624af35c36c31637ea47e64d4221528c94c66ad674c7596ec7b941e54e95aad21271acc9c04ccde3896ac0cecae3771ec1cf2a296759aea5970e112d2eaca37bc2c3fb28ac5473e2e629f1a3e479ad93b39e36d76ff932cccdaa853019810bcf3e640dc7f62084d1d46bcc8c7d235769401555d9688505c7f3340301b79352a3131fe93486bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T487 : Nat := 487
private def S487 : Nat := 22
private def exps487 : List (Nat × Nat) := [(487, 1)]
private def certs487 : List (Nat × Gap) := [(1,⟨rootFrom (F487*1) (2221280264 <<< 1790) 16, 1, 3, 7, 20⟩), (487,⟨rootFrom (F487*487) (3063711423 <<< 1794) 16, 6, 7, 19, 22⟩)]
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
#print axioms exclude_487
private def F488 : Nat := 0x12ce1d2021944264ce9c7ef8615c1268ddfd82043dafcfb19324cdc059daa289ea3a460a40173d28f19e129d028ee98e324de7a1b8241cf507031cea344ff8de6d0621fa72d44c8608b6325f091b3993228d0db8aae6ee1fdb864b5088f83f4a4f461b85d1cfea79a32f665f705f16d589970d781c029ff13695d71ac514a10a4ddbc12fb6f9fbad5af3eff0b6a9f8df7acb22c175a05abce2e2a4f0149822921ac9525fa10fa2d1ae99a4bad458553d5ebabcb9bfb5597b10f70ce5613ada3fce4db72413022fef01c7a53653feb962d27d4de9d72a3b37ad2ccc90784d0f1c2b77d5df2bba596443b80f6136fbf8704394d6fc04ca2a86275fd7ad3f0de78772b23cb19e9c5263441741ffd6766326cf2353facc77878ccc9f74dc9cdaae1d3af25aa7f729d168063ba1d7ff2d7755bcf9bc9aa226982c1f8e17c6136daad0e63741817af5f450efdd70f3b59e1150aa08470378e35f10a0e92ab5714ffbca347a90ccbd79e4d2fc75701fad0e1a347e4ec7d99565450e366c86d9b8d2052ad3d646b2b5954fb1c739c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T488 : Nat := 56712564736
private def S488 : Nat := 238144
private def exps488 : List (Nat × Nat) := [(2, 12), (61, 4)]
private def certs488 : List (Nat × Gap) := [(1,⟨rootFrom (F488*1) (2328134500 <<< 1781) 16, 83170, 172131, 79321, 164165⟩), (61,⟨rootFrom (F488*61) (2272913965 <<< 1784) 16, 9985, 237402, 58, 1379⟩), (2,⟨rootFrom (F488*2) (3292479384 <<< 1781) 16, 138944, 163399, 133751, 157292⟩), (122,⟨rootFrom (F488*122) (3214385756 <<< 1784) 16, 26299, 193195, 7417, 54486⟩)]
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
#print axioms exclude_488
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
end KihelFarey
