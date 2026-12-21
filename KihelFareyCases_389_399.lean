module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F389 : Nat := 0x62ce3d53f2a4d1bc15dfd58cd5fadff7646f9fa27c3fdcd9059e014bd129940c5304a87c71aef804fd2e55ce5edff96e1403872c064f0d9dd82ada7f765b908cf370736d273b83cf503192b7191601fed39510b3adc805e0d8eb3dd0279417d152d9e1b8ba049ec2a3dd6ef470e5e503403ddcf92ab42b3a3aaa2d5bcac407a7cbec32b6e39dfbc276f0c55a790a3f8931fd213bf09c3988d3651aa9698caf3bf6dd59e96697941ce910f640c18bf4a15136b01c2b9cb20c71081c1548c4cc11f163ea27876244c34c934f3b745c87352a9e337c439a849dd46ff89b8c5c611657dd6e5e7fb999abd832043732b550969b07c6e5f68d45c1dc08d7627a1ed3566af6928aaf7a41f01a2415c90c91bf7780b0f74e31d2bfdc06b40e608cfafdf160a5a051af62150203b0a10a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T389 : Nat := 389
private def S389 : Nat := 19
private def exps389 : List (Nat × Nat) := [(389, 1)]
private def certs389 : List (Nat × Gap) := [(1,⟨rootFrom (F389*1) (2668275753 <<< 1360) 16, 5, 13, 7, 18⟩), (389,⟨rootFrom (F389*389) (3289163996 <<< 1364) 16, 11, 13, 6, 7⟩)]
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
#print axioms exclude_389
private def F390 : Nat := 0x7e22cbd62a5cee388086c0686a0d920a7225a4570b733493038cdc994521dcecb6710ee06c22c252657aa2e1d9dea7b9751f35e669881e6982a5a222b15e39add17b92ba5f3d5dec2bf4b98bee747b96c363e10a414e534d5d6d90981e398dbeaf1325e46246a5a44b7ab5af997d9750f0d99a8f56ecc696d68b48d02703c292f1fe3e89d26f171408a1d0c82239258742e7cea73ca51ec8103360df0b2e20a6f87f5d98756a2b3a499f03db3923e5d7498a29e6ab935820c8df63391d52b9c49053503e9b0e07eaff7a5bc2710a2b74967174b7cc6176fdc6784c54d87437c0bf7d17f55ba1a38df03561636e4acc6f7974ae8050b38a72656b4095af73c5fa6971f2ea0996d40045c96b6e1a96d5b1a7de44f6b47b205785c2e6dfd84f070772ac1e83774ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T390 : Nat := 535200926048100000000
private def S390 : Nat := 23134410000
private def exps390 : List (Nat × Nat) := [(2, 8), (3, 8), (5, 8), (13, 8)]
private def certs390 : List (Nat × Gap) := [(1,⟨rootFrom (F390*1) (3014805321 <<< 1334) 16, 6126321594, 6547726619, 20065176473, 21445379269⟩), (13,⟨rootFrom (F390*13) (2717508792 <<< 1336) 16, 4438957461, 8265382817, 9286455812, 17291472823⟩), (5,⟨rootFrom (F390*5) (3370654818 <<< 1335) 16, 812980697, 11551791140, 880405415, 12509841267⟩), (65,⟨rootFrom (F390*65) (3038267195 <<< 1337) 16, 809581822, 22055373419, 413191097, 11256532311⟩), (3,⟨rootFrom (F390*3) (2610897995 <<< 1335) 16, 8154867917, 13943428536, 8138478737, 13915405843⟩), (39,⟨rootFrom (F390*39) (2353431649 <<< 1337) 16, 17454114662, 23031433169, 728933237, 961857846⟩), (15,⟨rootFrom (F390*15) (2919072700 <<< 1336) 16, 2001681267, 6858769192, 4877903965, 16714158237⟩), (195,⟨rootFrom (F390*195) (2631216574 <<< 1338) 16, 6328582816, 7036200933, 19430928685, 21603559994⟩), (2,⟨rootFrom (F390*2) (4263578572 <<< 1334) 16, 477498257, 16003322168, 318783806, 10684017951⟩), (26,⟨rootFrom (F390*26) (3843137790 <<< 1336) 16, 7885053229, 21611339979, 1020700788, 2797534919⟩), (10,⟨rootFrom (F390*10) (2383412879 <<< 1336) 16, 11544673407, 15645930013, 14085036355, 19088759402⟩), (130,⟨rootFrom (F390*130) (2148379336 <<< 1338) 16, 6242048446, 13567002299, 6655773415, 14466227554⟩), (6,⟨rootFrom (F390*6) (3692367355 <<< 1335) 16, 19807873671, 20376860227, 17498119969, 18000758222⟩), (78,⟨rootFrom (F390*78) (3328254956 <<< 1337) 16, 9715888014, 17483941645, 4563615067, 8212319801⟩), (30,⟨rootFrom (F390*30) (4128192201 <<< 1336) 16, 5691351847, 16337859855, 5234692779, 15026953052⟩), (390,⟨rootFrom (F390*390) (3721102164 <<< 1338) 16, 5087851787, 21010943935, 2027378183, 8372321192⟩)]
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
#print axioms exclude_390
private def F391 : Nat := 0x95c116551a23f213e63f95ec051320942e734f40ff17280558ffe77547ae5133a4110787600c4ba4bcedefa5c593a3b5b0446d2f4b23296e44f296688091de77ec52afae96a632c4eb4f4f23fcbccf063b4ad5d9e79ef97b7962c86efb69ff012724a7e8c09b7e5a6974ac5b7fa293a0f92b055b6336fecbd7252694245e95bb17a84f42478619fe16f64de67aebf7a744ed2756813f5bf8171c5526c626495e29d3a211d453b417bf0e732f9eccff66cfcab2bf1324d85ac90b77c80e053dc9f270a32008d20a4184a8dd646dd9e30b63c28c92183e3af41aa1183bac94230c2bda36ed6fc12a807b18f1588cfbcd1ada53966d0b2f0cc54e39c7634c1173b8290b4570b6ec5f8cb90d798d02b7d93022eec1389b7bd0b1942a3dca687ff4507a16b167fffe13101f47d85574000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T391 : Nat := 152881
private def S391 : Nat := 391
private def exps391 : List (Nat × Nat) := [(17, 2), (23, 2)]
private def certs391 : List (Nat × Gap) := [(1,⟨rootFrom (F391*1) (3284955211 <<< 1364) 16, 9, 65, 50, 361⟩), (23,⟨rootFrom (F391*23) (3938522939 <<< 1366) 16, 292, 299, 167, 171⟩), (17,⟨rootFrom (F391*17) (3386054328 <<< 1366) 16, 290, 339, 219, 256⟩), (391,⟨rootFrom (F391*391) (4059736521 <<< 1368) 16, 34, 173, 57, 290⟩)]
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
#print axioms exclude_391
private def F392 : Nat := 0x297f5df98ac7b5a194122dae31fc3f9e2821a7a3ecad5caf57bd28cee5539d704afa72c5d233740008e94fcdb3bfaa41b2661097f7f39df0cbf1075a211a627f7c4a0152a7b4ec7d9f6883c90d3e040f166efad214502be786ed72cdcc6855952b0a9e4e94c3d90f978e5889c7ea44b15ed9d77adb0ebdf1872f1462f1041e1932b84c990af092dfc3bc70b6fe37764a1fbd358c039c882856360543337ce1a73c838f553a15572a0b617e09ac6e67314c46ef46200840196b68c96d26590ec8e6acc569dfa99e21158753b5444d490800b7b507ad4f5b273eb8367630b03631c68e9824eddb1e542fcbd0025714ef4479a20f1bde399f8ef3cf919ccf9a5d2233961e81c9028a3c5c03cd6de3b08e50ac327c7064fd2ae76a09237cea26e9dbd7bec44b4f5975bc8f9794e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T392 : Nat := 3628410392018944
private def S392 : Nat := 60236288
private def exps392 : List (Nat × Nat) := [(2, 18), (7, 12)]
private def certs392 : List (Nat × Gap) := [(1,⟨rootFrom (F392*1) (3458445897 <<< 1351) 16, 13010047, 30220153, 23347078, 54231339⟩), (7,⟨rootFrom (F392*7) (2287546941 <<< 1353) 16, 3076935, 44833237, 1115653, 16255896⟩), (2,⟨rootFrom (F392*2) (2445490546 <<< 1352) 16, 30266064, 53185519, 31585087, 55503393⟩), (14,⟨rootFrom (F392*14) (3235079909 <<< 1353) 16, 43250406, 56528759, 33275267, 43491142⟩)]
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
#print axioms exclude_392
private def F393 : Nat := 0x15c74631c99e5c63173aa104d841f3b52435f3a1cd549269a3f73d27a444b0fef421eb0f51620bfe64a327ff054ebd79b948f6a395930b47aba4be8a303b304726c810ed4e71b0a2e4a5fc46bd117f2e0d454b12be649e6316ddb91c4f6102f7fa98534e11b03e160adf8ad5290bb5f2bb9584dabfdafbb4846224cf67e1d183d5bf87040d0d8e814394811e8463f1ea4b128f9932bff553deb0bea281bb50956dcc6e4000c79055b63f11f14554ea4bfa57c94fe95ac0c1e45eb376db62d1e3947cebbfb8d573445c25ece2169ae30cf72e5cb7e42d183b5b61d263fd238db91268458eb4bceadee4fd2a3fa5d97320863a4615844cc287076c3ceac8da14697cd1d989a5d153fdd4d730f829706878ec4cee6ba89d4cb9d65ce717c3f27cddb925b719b7fd3f272b03769494bc2a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T393 : Nat := 154449
private def S393 : Nat := 393
private def exps393 : List (Nat × Nat) := [(3, 2), (131, 2)]
private def certs393 : List (Nat × Gap) := [(1,⟨rootFrom (F393*1) (2505434234 <<< 1373) 16, 46, 97, 175, 369⟩), (131,⟨rootFrom (F393*131) (3584500688 <<< 1376) 16, 151, 176, 296, 345⟩), (3,⟨rootFrom (F393*3) (2169769694 <<< 1374) 16, 19, 237, 17, 212⟩), (393,⟨rootFrom (F393*393) (3104268656 <<< 1377) 16, 45, 107, 143, 340⟩)]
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
#print axioms exclude_393
private def F394 : Nat := 0x215931a2c01a83b7a46e193a0f8ae5f429fa809c12bdd6d3454a3aa81af235b26146e98624bce0fd684f5e1addb02d9f9f274d57f267c10959003bbc49a2e073921a53ee0474b400603ca245cfbdbfbe309ecf1c86c1226125d2d72e4bf9e867fd39e26245c2bfadd9655a2659190fc6613c20a539e84ad503dc4dd009f3829214441299829dedc730c8e37de122a2ba18aa8a786411addefa33d5bd23bbf2684429c28450a00a79377c3f2adf48bd8fa819551757addf5977ba098ae1b2cc720272812f8daa66b06673f8d57043902015a7e759fb38cc3eb0198dfb828857c36d1a456a0137fe0ddcd984f3313ecfe7fbc026ac170647ca7709f0e24edf034d466c5ebbd000febf543dde7eb89c83ab75833bbbcadec67eb519c40bc251545d6a146a0d542775874dc7f877e0643d610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T394 : Nat := 155236
private def S394 : Nat := 394
private def exps394 : List (Nat × Nat) := [(2, 2), (197, 2)]
private def certs394 : List (Nat × Gap) := [(1,⟨rootFrom (F394*1) (3100326726 <<< 1377) 16, 115, 288, 117, 293⟩), (197,⟨rootFrom (F394*197) (2719697453 <<< 1381) 16, 111, 239, 98, 211⟩), (2,⟨rootFrom (F394*2) (2192262052 <<< 1378) 16, 143, 306, 93, 199⟩), (394,⟨rootFrom (F394*394) (3846233023 <<< 1381) 16, 27, 71, 143, 376⟩)]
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
#print axioms exclude_394
private def F395 : Nat := 0x333202cfd03f6342dcfc045b92c6e1edba7d5517c7d462f50101276f60365d25bddce9a32b02e45fc1b91d0378b92049ac757067f47241c55e30d05cb560c6ee048901457cc65174ca2e188209be19ee935e92ab60a71883d24c64ee45f3da42b81896afacbc1db1323ec312ca2314d320d613f05d146a361a263e61c6340e6453a0c420d4085734c1f89c2f35dcf5755d616f1615fa20b9317ff5c3de9acee667c02616cfbe1d5d593d6eddc15484f3c1ce812e55fc01b4317dd4bedb655f24c6881b9131dadeb7db568d81437ba64773e0d6ad49216e9cf48f69b178b400a7c9f38f9aed651dfc25b978fdce7733a58009d98147c2fd0417e618b174b9d33c6991d97e1da64eb1da8280e0d104ef094617b15c98af5fda1245d2b9a074ef755c6b6e3097ecbd00c6f3865761dd9c7c2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T395 : Nat := 156025
private def S395 : Nat := 395
private def exps395 : List (Nat × Nat) := [(5, 2), (79, 2)]
private def certs395 : List (Nat × Gap) := [(1,⟨rootFrom (F395*1) (3841361289 <<< 1381) 16, 67, 206, 94, 289⟩), (79,⟨rootFrom (F395*79) (4267845745 <<< 1384) 16, 155, 213, 147, 202⟩), (5,⟨rootFrom (F395*5) (4294772484 <<< 1382) 16, 7, 8, 344, 393⟩), (395,⟨rootFrom (F395*395) (2385798301 <<< 1386) 16, 45, 137, 113, 344⟩)]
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
#print axioms exclude_395
private def F396 : Nat := 0x3b7cb4c48a3c395dd5e5fddd4f6c02f68ddda4fdb4763e3adf62ef41b5676d1cceb8440b8f00c704004d5cb1a1611e2a26bc52bd5b786b0bc35d6332ba2d2ab5d84b9529d2475646bde6f146d9978057a99d92623d5bc6f1ae9df2b5a360391f2bd59a38b821bf3ea497fef1e807cfce046f18af3546979e1487912212addb670dd59db2e89f6e25ec71f020cff425bf20af225cd6a9465eea03445c55f0897ae9756eb5096f321f2b395064a21eec36df16574bc1670aedd22c29bb54b8e0a61ae0a53e9deadb7e5546abc8cccbfe62f721934934cdb55368db5812265ebd1ace26ca163fb56a5f5a8a4fca9923938e9f5327e6ba44c95bc928b9f76533609708a0ed39298423290c41db62664f739f11b66efed88b1fafd7d021f62ef6cf0ffeac942ba9f6c40bbbb8f954c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T396 : Nat := 239473065324351559827456
private def S396 : Nat := 489359852587
private def exps396 : List (Nat × Nat) := [(2, 18), (3, 18), (11, 9)]
private def certs396 : List (Nat × Gap) := [(1,⟨rootFrom (F396*1) (4140772731 <<< 1355) 16, 70400016367, 425636356006, 77848673132, 470670708073⟩), (11,⟨rootFrom (F396*11) (3433347373 <<< 1357) 16, 46406604347, 281546754755, 56711480564, 344065969377⟩), (3,⟨rootFrom (F396*3) (3586014376 <<< 1356) 16, 259247559087, 442298323747, 69988656241, 119406583598⟩), (33,⟨rootFrom (F396*33) (2973366045 <<< 1358) 16, 377984676894, 466476237325, 348494806285, 430082370796⟩), (2,⟨rootFrom (F396*2) (2927968478 <<< 1356) 16, 7136080349, 342444761733, 7229337047, 346919945050⟩), (22,⟨rootFrom (F396*22) (2427743210 <<< 1358) 16, 22390318197, 426291789457, 7869165760, 149821933027⟩), (6,⟨rootFrom (F396*6) (2535695083 <<< 1357) 16, 80780082643, 441989210187, 11505697614, 62953565219⟩), (66,⟨rootFrom (F396*66) (4204974587 <<< 1358) 16, 50712476195, 279187321809, 85674931869, 471666078436⟩)]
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
#print axioms exclude_396
private def F397 : Nat := 0xbc89db05784fd85117309debaa06a92c92da0298316bf092f728232dae62f98ca0fbf711fe431efc608734f424e8a5770369dc8d159d50d90451c2d77f4b096719e691f53a5daf5727bedac379256fdeb72f8f8ae21472b5d6843cec5bf8a1b614cb0d3bca11ad2d70bb753b90ef72a41a868d6cc1c6c9b1268859c4d80d6d7d4e2fd208e37127d15ac0a84ddbbe0b3aa608498d5e21459fe1ba2950c69d59ed426f4c5a92b4f88afefc780bbad46726d37b6c2e699e1bf1b17a76284c3c5d9bb4797b5d180e153d484b96ac861eaa926e84b1a328b2a69446eccc6ed945af14dba90d7693a73ebd82f924dedbd1be309fab38037af07fed419bf6d5b9b403cb70bb20d33384aef233d3a33bde094656c9364319ab4bed46163a9cd1daf1eb9c177652dbedbf929c782ae1d4d3218de7a5538b900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T397 : Nat := 397
private def S397 : Nat := 19
private def exps397 : List (Nat × Nat) := [(397, 1)]
private def certs397 : List (Nat × Gap) := [(1,⟨rootFrom (F397*1) (3685869039 <<< 1394) 16, 4, 5, 13, 16⟩), (397,⟨rootFrom (F397*397) (2295013135 <<< 1399) 16, 11, 16, 9, 13⟩)]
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
#print axioms exclude_397
private def F398 : Nat := 0xbc1095a59df5981848a8c6b08a14cb7b93c4e1240821b2dd35922acf037f0712b529a4c2d519c95c39b151c3eec92ffbdc2b341e18c6bac6762863ccaa119a1a4ca64ffbafed87a9e940f2a7f78e2fe917353aeba8e8a873c5e5acb096ea7fdb92cfafef18ad4a548ff773022b9615162f0ab78591b10ff062414119e5a90d600bbd35349ad491d930b72b18eb4548f31aae375b7c1fe6e59730b0497f5ca2625f366a64a30fda549ddcf5d08642809f028c7ab415bbf16bf0b5f9139d16e84ec5634eabf9c36f3c7c36d0d3f84677f8fa7635b18b01f5eb61c309ab0853043076c4493f9b003b5dd6e7cb5ef122e78567f378d67244ccca91d8ad8800a23218c222dbeb1ce05474cf5ad3109f161da3c0fce129af5e63ac2e9d85451b5c161cfc635f83e6135a48754aef6a28caa2c6427fb7980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T398 : Nat := 158404
private def S398 : Nat := 398
private def exps398 : List (Nat × Nat) := [(2, 2), (199, 2)]
private def certs398 : List (Nat × Gap) := [(1,⟨rootFrom (F398*1) (3681235638 <<< 1394) 16, 121, 166, 199, 273⟩), (199,⟨rootFrom (F398*199) (3245638701 <<< 1398) 16, 95, 124, 249, 325⟩), (2,⟨rootFrom (F398*2) (2603026683 <<< 1395) 16, 51, 100, 178, 349⟩), (398,⟨rootFrom (F398*398) (2295013135 <<< 1399) 16, 132, 191, 179, 259⟩)]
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
#print axioms exclude_398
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
end KihelFarey
