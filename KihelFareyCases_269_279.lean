module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F269 : Nat := 0x1589f602f64fcdd328629d10e0c6b7af1411dd4664d88301f96e621329c6ab18042d1e11ff2a6deb509d953966b5697bd8a0d5bd19a603db0084a3372e115c89bcacff28e3c86432d7e8c3fa50dd87743e05c7ed39b61f5387587d50c5f9c4636f22b219d5328573f2a1efc64712d0dea8e8a743c9ecbefa216642a8e059083ddd36c1dcdcdbe61f1b9aa2482af85bfce497b2db92fd1bdd40a2be01effa1ae50805ede84652978b24f55a6c7d26dbfa6a514470ce29d2907585f08e2eaa000000000000000000000000000000000000000000000000000000000000000000
private def T269 : Nat := 269
private def S269 : Nat := 16
private def exps269 : List (Nat × Nat) := [(269, 1)]
private def certs269 : List (Nat × Gap) := [(1,⟨rootFrom (F269*1) (2491619586 <<< 859) 16, 3, 16, 1, 5⟩), (269,⟨rootFrom (F269*269) (2554099978 <<< 863) 16, 1, 5, 3, 14⟩)]
private theorem check269 : (certs269.all fun (r,w) => w.check (F269*r) S269) = true := by decide +kernel
private theorem sBound269 : T269 < (S269+1)^2 := by decide +kernel
private theorem matches269 : (certs269.map Prod.fst) = cores (exps269.map Prod.fst) := by decide +kernel
private theorem T_eq_269 : divProd 269 = T269 := by decide +kernel
private theorem fact_269_checked : F269*T269 = factorial 269 := by
  change F269*T269 = factFrom 1 0 (200+69)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_269 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 269) : factorial 269/Q+1 ≠ y^2 := by
  rw [T_eq_269] at hd
  exact exclude exps269 certs269 fact_269_checked (by decide +kernel) (by decide +kernel)
    sBound269 matches269 check269 hQ hd
#print axioms exclude_269
private def F270 : Nat := 0xf9741210799ed052addd4cafe96c08395a3e29f8e23a01206a8efdd4926bd86aa22e9dfca7ecf207fc1689bf4971331ec8075b00236ff8303e17d6e2d3219e259ffd55d71564b53fb55361212a9c6eb87a2cfb366eabbebc29b486f2d7913f49b2ac0e233b44a787a46e04ac4684a95b2a174bdebc7cda16a1bff6d6f0f6659b80599edb1dd004e8aeb64a978722e1bdaf21e22e288dcba2a59b3b434e6f436178b1be0b599bb294ffb44254060601e2d7f08dce1c7c63ddc0000000000000000000000000000000000000000000000000000000000000000
private def T270 : Nat := 28242953648100000000
private def S270 : Nat := 5314410000
private def exps270 : List (Nat × Nat) := [(2, 8), (3, 24), (5, 8)]
private def certs270 : List (Nat × Gap) := [(1,⟨rootFrom (F270*1) (4239694786 <<< 834) 16, 3135877066, 4258071179, 876572777, 1190260077⟩), (5,⟨rootFrom (F270*5) (2370061437 <<< 836) 16, 3092013377, 3201779332, 3907027716, 4045726543⟩), (3,⟨rootFrom (F270*3) (3671683389 <<< 835) 16, 2879582565, 5085918794, 2599531814, 4591293151⟩), (15,⟨rootFrom (F270*15) (4105066825 <<< 836) 16, 468829417, 4843006326, 105464788, 1089450911⟩), (2,⟨rootFrom (F270*2) (2997916934 <<< 835) 16, 3794592599, 5010277610, 1012025823, 1336251571⟩), (10,⟨rootFrom (F270*10) (3351773027 <<< 836) 16, 1419551098, 4371879369, 578905721, 1782891776⟩), (6,⟨rootFrom (F270*6) (2596272223 <<< 836) 16, 1361942219, 1999937696, 2786009132, 4091102109⟩), (30,⟨rootFrom (F270*30) (2902720589 <<< 837) 16, 1188728927, 3790457294, 717847534, 2288974685⟩)]
private theorem check270 : (certs270.all fun (r,w) => w.check (F270*r) S270) = true := by decide +kernel
private theorem sBound270 : T270 < (S270+1)^2 := by decide +kernel
private theorem matches270 : (certs270.map Prod.fst) = cores (exps270.map Prod.fst) := by decide +kernel
private theorem T_eq_270 : divProd 270 = T270 := by decide +kernel
private theorem fact_270_checked : F270*T270 = factorial 270 := by
  change F270*T270 = factFrom 1 0 (200+70)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_270 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 270) : factorial 270/Q+1 ≠ y^2 := by
  rw [T_eq_270] at hd
  exact exclude exps270 certs270 fact_270_checked (by decide +kernel) (by decide +kernel)
    sBound270 matches270 check270 hQ hd
#print axioms exclude_270
private def F271 : Nat := 0x17ded30a2c655544c1c3b9bd527b7a5521a8045021870ac052245ae4e8ce52612fb0d85145df4fad476983fe8b599094e685ce9fffcac249d744feba0927f1a40d7f610f9ae0773b70d3d0210b5a623bcd347c1f61735c1b9c010b716247dbab8a8c5d8d2d0c6b720da78330a7885446a305464eda6a456e48bfca641411eb683f86cd3cfb2c1bb9fda1915526cf1a41f67e3691e3984dbf65bfdbbf39aa178a4eb24236e8df4c3e8ec78164377aeece378f6c6f5c1acd81649e9e2632ab1adc000000000000000000000000000000000000000000000000000000000000000000
private def T271 : Nat := 271
private def S271 : Nat := 16
private def exps271 : List (Nat × Nat) := [(271, 1)]
private def certs271 : List (Nat × Gap) := [(1,⟨rootFrom (F271*1) (2623009073 <<< 867) 16, 13, 16, 9, 11⟩), (271,⟨rootFrom (F271*271) (2698761187 <<< 871) 16, 5, 16, 1, 3⟩)]
private theorem check271 : (certs271.all fun (r,w) => w.check (F271*r) S271) = true := by decide +kernel
private theorem sBound271 : T271 < (S271+1)^2 := by decide +kernel
private theorem matches271 : (certs271.map Prod.fst) = cores (exps271.map Prod.fst) := by decide +kernel
private theorem T_eq_271 : divProd 271 = T271 := by decide +kernel
private theorem fact_271_checked : F271*T271 = factorial 271 := by
  change F271*T271 = factFrom 1 0 (200+71)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_271 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 271) : factorial 271/Q+1 ≠ y^2 := by
  rw [T_eq_271] at hd
  exact exclude exps271 certs271 fact_271_checked (by decide +kernel) (by decide +kernel)
    sBound271 matches271 check271 hQ hd
#print axioms exclude_271
private def F272 : Nat := 0x13d3e757f973622272f1164f1e04c87851bafb5be1808c5c9fc11dfca13820f24514f0d326c19d337311a774f5a60a203d2114ada4aa457311cc94302546888d5843df6c34341d0b6cca49c939446da2eb7989d81fa29ecb5082179f6f297f37fba4ab5d6610ac5fc791019dea3610df6789a7a3442123677728a7fdded9d327d8d6e2b62d421f1146c20462f75395a7215fe8c495373caf46d678475fbdd6f1bc691ef14acc7a574a96308f8427b8507df0f6449931d8a673a23339a99de400000000000000000000000000000000000000000000000000000000000000
private def T272 : Nat := 1488827973632
private def S272 : Nat := 1220175
private def exps272 : List (Nat × Nat) := [(2, 20), (17, 5)]
private def certs272 : List (Nat × Gap) := [(1,⟨rootFrom (F272*1) (2390598145 <<< 855) 16, 20635, 574077, 28743, 799646⟩), (17,⟨rootFrom (F272*17) (2464172165 <<< 857) 16, 23737, 1001040, 6338, 267287⟩), (2,⟨rootFrom (F272*2) (3380816318 <<< 855) 16, 531, 234889, 2425, 1072704⟩), (34,⟨rootFrom (F272*34) (3484865695 <<< 857) 16, 443849, 588878, 717848, 952407⟩)]
private theorem check272 : (certs272.all fun (r,w) => w.check (F272*r) S272) = true := by decide +kernel
private theorem sBound272 : T272 < (S272+1)^2 := by decide +kernel
private theorem matches272 : (certs272.map Prod.fst) = cores (exps272.map Prod.fst) := by decide +kernel
private theorem T_eq_272 : divProd 272 = T272 := by decide +kernel
private theorem fact_272_checked : F272*T272 = factorial 272 := by
  change F272*T272 = factFrom 1 0 (200+72)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_272 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 272) : factorial 272/Q+1 ≠ y^2 := by
  rw [T_eq_272] at hd
  exact exclude exps272 certs272 fact_272_checked (by decide +kernel) (by decide +kernel)
    sBound272 matches272 check272 hQ hd
#print axioms exclude_272
private def F273 : Nat := 0x16237af6bd2501ed0c6ea3cbba62f9127a82670e61bd20d7d31813642ab56ea3e3ce1e4d34f7774ef231f4dd0e1ebee95e13e58067c37a2b1b81d87a0000d5da9c450632b8ba9f27ead20d5414f9913043c8746d6dc99c7694c99e0e5dd0af79bf20158df4af3cb0c99a49d6af5ad277944c633d11dfc61c8ec132a4d811f7cd8c33ca1ff4b8290caa2116c7beaf6ed9ec9b188c2681462f5ffcd623c0c9884e38c4f0e4aaf9755aa66030a6aa21746dd4d0bb85dfd7339891448995ed2640000000000000000000000000000000000000000000000000000000000000000000
private def T273 : Nat := 5554571841
private def S273 : Nat := 74529
private def exps273 : List (Nat × Nat) := [(3, 4), (7, 4), (13, 4)]
private def certs273 : List (Nat × Gap) := [(1,⟨rootFrom (F273*1) (2526067215 <<< 863) 16, 4177, 7903, 39186, 74141⟩), (13,⟨rootFrom (F273*13) (2276966217 <<< 865) 16, 16, 61913, 9, 34826⟩), (7,⟨rootFrom (F273*7) (3341672823 <<< 864) 16, 35009, 70268, 15544, 31199⟩), (91,⟨rootFrom (F273*91) (3012143177 <<< 866) 16, 20677, 67359, 7587, 24716⟩), (3,⟨rootFrom (F273*3) (2187638380 <<< 864) 16, 14127, 17341, 48961, 60100⟩), (39,⟨rootFrom (F273*39) (3943821175 <<< 865) 16, 8341, 40329, 15112, 73067⟩), (21,⟨rootFrom (F273*21) (2893973556 <<< 865) 16, 9752, 14569, 45041, 67289⟩), (273,⟨rootFrom (F273*273) (2608592511 <<< 867) 16, 30697, 53264, 32785, 56887⟩)]
private theorem check273 : (certs273.all fun (r,w) => w.check (F273*r) S273) = true := by decide +kernel
private theorem sBound273 : T273 < (S273+1)^2 := by decide +kernel
private theorem matches273 : (certs273.map Prod.fst) = cores (exps273.map Prod.fst) := by decide +kernel
private theorem T_eq_273 : divProd 273 = T273 := by decide +kernel
private theorem fact_273_checked : F273*T273 = factorial 273 := by
  change F273*T273 = factFrom 1 0 (200+73)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_273 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 273) : factorial 273/Q+1 ≠ y^2 := by
  rw [T_eq_273] at hd
  exact exclude exps273 certs273 fact_273_checked (by decide +kernel) (by decide +kernel)
    sBound273 matches273 check273 hQ hd
#print axioms exclude_273
private def F274 : Nat := 0x1ac019d4af51bd1ef11cc08f97baeefae67f325f27d4edfa3af5273d42421c5667767765eb7a384ef58c0b386d1ac7dec63312e48c57f4aef60a0877522e89daffb765db09e25ddbc9307f0537a1a021780303d4abdc94ac30881941f0da7bcbc4a51daafcae71c38b87fe665df419c541bf07e17f358bfec48b8e63ddb1e6de1339cca9cab422b25eaaf86ebf0407a8d3ec1405d9c32460c2afb95f7dc762a7cf6c22817ba64d834cba965cc56f90ecf2b865cf5ad0e436b0f5bf37462e80ffba20000000000000000000000000000000000000000000000000000000000000000000
private def T274 : Nat := 75076
private def S274 : Nat := 274
private def exps274 : List (Nat × Nat) := [(2, 2), (137, 2)]
private def certs274 : List (Nat × Gap) := [(1,⟨rootFrom (F274*1) (2776738405 <<< 875) 16, 158, 191, 91, 110⟩), (137,⟨rootFrom (F274*137) (4062611220 <<< 878) 16, 163, 205, 66, 83⟩), (2,⟨rootFrom (F274*2) (3926901111 <<< 875) 16, 46, 47, 231, 236⟩), (274,⟨rootFrom (F274*274) (2872699943 <<< 879) 16, 19, 268, 10, 141⟩)]
private theorem check274 : (certs274.all fun (r,w) => w.check (F274*r) S274) = true := by decide +kernel
private theorem sBound274 : T274 < (S274+1)^2 := by decide +kernel
private theorem matches274 : (certs274.map Prod.fst) = cores (exps274.map Prod.fst) := by decide +kernel
private theorem T_eq_274 : divProd 274 = T274 := by decide +kernel
private theorem fact_274_checked : F274*T274 = factorial 274 := by
  change F274*T274 = factFrom 1 0 (200+74)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_274 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 274) : factorial 274/Q+1 ≠ y^2 := by
  rw [T_eq_274] at hd
  exact exclude exps274 certs274 fact_274_checked (by decide +kernel) (by decide +kernel)
    sBound274 matches274 check274 hQ hd
#print axioms exclude_274
private def F275 : Nat := 0x1a8e6317fccd2d22d48496b0c2a61cac96b55ce6208597fbe5a4ee1ba9036c1e6fd8409605407590261598e41a4c3b88cd96cdf5b184e425e4b1104136ad457cc2f8efad1465d46cc87cb732d3ecc5123bad6e41433035c8e6bb7708fcf4f7899bfcbb941597cb4f85a9200aedfc4a815907740774a96ab56086ce512390d904c26c0e20060bbeb129b5fe5b7acf62bc1bface52c773bfc7601c213d86959e6176059987b7526f258e9230554ce914bf128ba436aef0c5cc021296912e64864dfc80000000000000000000000000000000000000000000000000000000000000000000
private def T275 : Nat := 20796875
private def S275 : Nat := 4560
private def exps275 : List (Nat × Nat) := [(5, 6), (11, 3)]
private def certs275 : List (Nat × Gap) := [(1,⟨rootFrom (F275*1) (2766641174 <<< 875) 16, 97, 265, 1593, 4352⟩), (11,⟨rootFrom (F275*11) (2293977676 <<< 877) 16, 2311, 3570, 815, 1259⟩), (5,⟨rootFrom (F275*5) (3093198868 <<< 876) 16, 2059, 2625, 1597, 2036⟩), (55,⟨rootFrom (F275*55) (2564745012 <<< 878) 16, 2329, 2446, 2966, 3115⟩)]
private theorem check275 : (certs275.all fun (r,w) => w.check (F275*r) S275) = true := by decide +kernel
private theorem sBound275 : T275 < (S275+1)^2 := by decide +kernel
private theorem matches275 : (certs275.map Prod.fst) = cores (exps275.map Prod.fst) := by decide +kernel
private theorem T_eq_275 : divProd 275 = T275 := by decide +kernel
private theorem fact_275_checked : F275*T275 = factorial 275 := by
  change F275*T275 = factFrom 1 0 (200+75)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_275 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 275) : factorial 275/Q+1 ≠ y^2 := by
  rw [T_eq_275] at hd
  exact exclude exps275 certs275 fact_275_checked (by decide +kernel) (by decide +kernel)
    sBound275 matches275 check275 hQ hd
#print axioms exclude_275
private def F276 : Nat := 0x169977ca347893c0a04c56e01940683e571745d9c9602291bc008bf26d3c0b12c41ff242b5a4c8b50844411868a275f095f3a5afd61c4e7c3ac3498f9cc72a3d7ce2e613f4815a8c7cf5e48e384f49967afc856fbcc3916cc90a8039f614d1bcfe97a6ed59b460ea3eecbf1a492a16bce2fe359668f7c1ea0df3e76532916dbd5208d5aeb68a69005a07bc63a36d06acf9dd0f5a880300853417fd8c76d2c9111ff3025198a704786a63142ca94ca1fcc30334296509357e653b26c7b9750788e00000000000000000000000000000000000000000000000000000000000000000
private def T276 : Nat := 442032795979776
private def S276 : Nat := 21024576
private def exps276 : List (Nat × Nat) := [(2, 12), (3, 6), (23, 6)]
private def certs276 : List (Nat × Gap) := [(1,⟨rootFrom (F276*1) (2552226049 <<< 867) 16, 153525, 1360052, 2336813, 20701431⟩), (23,⟨rootFrom (F276*23) (3060011535 <<< 869) 16, 12588473, 14940828, 15388627, 18264235⟩), (3,⟨rootFrom (F276*3) (2210292595 <<< 868) 16, 15792172, 20927529, 317765, 421097⟩), (69,⟨rootFrom (F276*69) (2650047725 <<< 870) 16, 1120965, 13202942, 714923, 8420501⟩), (2,⟨rootFrom (F276*2) (3609392692 <<< 867) 16, 5312143, 6168028, 16112436, 18708449⟩), (46,⟨rootFrom (F276*46) (2163754907 <<< 870) 16, 10676518, 13711583, 14467649, 18580437⟩), (6,⟨rootFrom (F276*6) (3125825764 <<< 868) 16, 3964743, 20579162, 218189, 1132519⟩), (138,⟨rootFrom (F276*138) (3747733434 <<< 870) 16, 8197929, 17533382, 4151495, 8879041⟩)]
private theorem check276 : (certs276.all fun (r,w) => w.check (F276*r) S276) = true := by decide +kernel
private theorem sBound276 : T276 < (S276+1)^2 := by decide +kernel
private theorem matches276 : (certs276.map Prod.fst) = cores (exps276.map Prod.fst) := by decide +kernel
private theorem T_eq_276 : divProd 276 = T276 := by decide +kernel
private theorem fact_276_checked : F276*T276 = factorial 276 := by
  change F276*T276 = factFrom 1 0 (200+76)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_276 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 276) : factorial 276/Q+1 ≠ y^2 := by
  rw [T_eq_276] at hd
  exact exclude exps276 certs276 fact_276_checked (by decide +kernel) (by decide +kernel)
    sBound276 matches276 check276 hQ hd
#print axioms exclude_276
private def F277 : Nat := 0x237d975755dcaafc68cda06ade3ebec72fc6b745d3cba38337e3a2373e2defd31b60c6850b661c9f822797933374ca085291a8c0e0d5a5eb1abfd8f8d55c6171a12c0e7d42c7bf4b877fc47e7ad140dba6797c039d39ad08954262ab70bf998abbf19737b8df9278eb048212b669b598ce96c6eaa44c4b8f49bd21db7d0d3143579f8028cfe458b77dd16b556d1804e341b5fe69dde39dfab32e8890ca058d674c624fa6ae3fc7a62eb51f4a78d48402ab2cbe2a3f5f8f701c897bcfb434f19651905d4bfe00000000000000000000000000000000000000000000000000000000000000000000
private def T277 : Nat := 277
private def S277 : Nat := 16
private def exps277 : List (Nat × Nat) := [(277, 1)]
private def certs277 : List (Nat × Gap) := [(1,⟨rootFrom (F277*1) (3198353680 <<< 891) 16, 2, 13, 1, 6⟩), (277,⟨rootFrom (F277*277) (3326950881 <<< 895) 16, 0, 1, 1, 16⟩)]
private theorem check277 : (certs277.all fun (r,w) => w.check (F277*r) S277) = true := by decide +kernel
private theorem sBound277 : T277 < (S277+1)^2 := by decide +kernel
private theorem matches277 : (certs277.map Prod.fst) = cores (exps277.map Prod.fst) := by decide +kernel
private theorem T_eq_277 : divProd 277 = T277 := by decide +kernel
private theorem fact_277_checked : F277*T277 = factorial 277 := by
  change F277*T277 = factFrom 1 0 (200+77)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_277 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 277) : factorial 277/Q+1 ≠ y^2 := by
  rw [T_eq_277] at hd
  exact exclude exps277 certs277 fact_277_checked (by decide +kernel) (by decide +kernel)
    sBound277 matches277 check277 hQ hd
#print axioms exclude_277
private def F278 : Nat := 0x235ce8c0eba7628b27f73f2656ffe69c1c4428ccf16c0eaa57eb1a43efaeb1439d1f0bca8d3318d62fbac9ad6064b6e37543c8606a27c1de499e01a16090899c805cb4314cab671ffa1e9e08277f76f4a4f47170435603e4a374cb4b0dcf7c715f2e6b64a4dec497cadce50ef6379a3d1783d1405be133587112179b28cd9afc318d6e33b733a3e88edca31ec9b5667b4d721dba859be45147b7931fec49ad200533ea11d274f5e51fce41401319bca10c2ba938d4533ece8e9f16fdebbb330533cd8b012100000000000000000000000000000000000000000000000000000000000000000000
private def T278 : Nat := 77284
private def S278 : Nat := 278
private def exps278 : List (Nat × Nat) := [(2, 2), (139, 2)]
private def certs278 : List (Nat × Gap) := [(1,⟨rootFrom (F278*1) (3192596063 <<< 891) 16, 61, 121, 121, 240⟩), (139,⟨rootFrom (F278*139) (2352509529 <<< 895) 16, 104, 241, 41, 95⟩), (2,⟨rootFrom (F278*2) (2257506326 <<< 892) 16, 61, 275, 2, 9⟩), (278,⟨rootFrom (F278*278) (3326950881 <<< 895) 16, 2, 69, 7, 241⟩)]
private theorem check278 : (certs278.all fun (r,w) => w.check (F278*r) S278) = true := by decide +kernel
private theorem sBound278 : T278 < (S278+1)^2 := by decide +kernel
private theorem matches278 : (certs278.map Prod.fst) = cores (exps278.map Prod.fst) := by decide +kernel
private theorem T_eq_278 : divProd 278 = T278 := by decide +kernel
private theorem fact_278_checked : F278*T278 = factorial 278 := by
  change F278*T278 = factFrom 1 0 (200+78)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_278 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 278) : factorial 278/Q+1 ≠ y^2 := by
  rw [T_eq_278] at hd
  exact exclude exps278 certs278 fact_278_checked (by decide +kernel) (by decide +kernel)
    sBound278 matches278 check278 hQ hd
#print axioms exclude_278
theorem band_269_279 {n Q y : Nat} (lo : 269 ≤ n) (hi : n < 279) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn269 : n=269
  · subst n; exact exclude_269 hQ hd
  by_cases hn270 : n=270
  · subst n; exact exclude_270 hQ hd
  by_cases hn271 : n=271
  · subst n; exact exclude_271 hQ hd
  by_cases hn272 : n=272
  · subst n; exact exclude_272 hQ hd
  by_cases hn273 : n=273
  · subst n; exact exclude_273 hQ hd
  by_cases hn274 : n=274
  · subst n; exact exclude_274 hQ hd
  by_cases hn275 : n=275
  · subst n; exact exclude_275 hQ hd
  by_cases hn276 : n=276
  · subst n; exact exclude_276 hQ hd
  by_cases hn277 : n=277
  · subst n; exact exclude_277 hQ hd
  by_cases hn278 : n=278
  · subst n; exact exclude_278 hQ hd
  omega
end KihelFarey
