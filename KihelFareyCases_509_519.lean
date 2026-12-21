module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F509 : Nat := 0x9151586f61724e50e6f0bab250025b7aa5e486454399ead70388dc4f970da4fbdc59eee9c987fcdc497f001bcfbb55095d0b10ae9b5d2623241d8bf27c8d74f49c5e32c822007fe7a24bc6f6e420c9b7c611b6c347bb8a926f54eb2667072270ff3899f22994b48da651c6915c1ba9da00f4ebf88f30b934c8bf7c985c6190842f2e4087c071eab207d7df2b0e30e1135705843996fe73259a2f75dad564105120f77616cc739e7bdb78824440e72077ead468b709f5c4cde850d7af749afbf9003db775dafceb969f4d099438319f5a6fe9f1b63ecc853ba77844d88d37cead158e6bb2a66f55a0124e078542c75cb30d43890d0e9ea1daaf95e3b59e9464d01448fcbdeda25f0798d4c750583be4b284a0a818b5b39093f592e8f0f0e0c45ad9bc473000aa1fe06e999bb01d11d8a4434210a7e50f41fd8cbaeb3d927c4d7052ef7a9491ae1cb9ac7be75c3106ea0fbf785997cd7bff0eb107abc199083102983a1dd107f964d80babe59f1dfad43dac1b8ee9e0d631d2d63a7c5939a3673c268ebfaaf26f2f9303b7b4513927489cc5ef62c0ce209cde0bd61d876b23a06dc4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T509 : Nat := 509
private def S509 : Nat := 22
private def exps509 : List (Nat × Nat) := [(509, 1)]
private def certs509 : List (Nat × Gap) := [(1,⟨rootFrom (F509*1) (3235930754 <<< 1888) 16, 2, 7, 5, 17⟩), (509,⟨rootFrom (F509*509) (2281435171 <<< 1893) 16, 7, 17, 5, 12⟩)]
private theorem check509 : (certs509.all fun (r,w) => w.check (F509*r) S509) = true := by decide +kernel
private theorem sBound509 : T509 < (S509+1)^2 := by decide +kernel
private theorem matches509 : (certs509.map Prod.fst) = cores (exps509.map Prod.fst) := by decide +kernel
private theorem T_eq_509 : divProd 509 = T509 := by decide +kernel
private theorem fact_509_checked : F509*T509 = factorial 509 := by
  change F509*T509 = factFrom 1 0 (500+9)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_509 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 509) : factorial 509/Q+1 ≠ y^2 := by
  rw [T_eq_509] at hd
  exact exclude exps509 certs509 fact_509_checked (by decide +kernel) (by decide +kernel)
    sBound509 matches509 check509 hQ hd
#print axioms exclude_509
private def F510 : Nat := 0x251ea7bb2b341253be321ce1caa291324571039372e63cca72014284e3346979f7eee81477ca7f235c424d36bdcae4f8e79a7e6a57465bc90218101ff32edae2fa3e84acfcf1ec7e4c3afb48f94b1f3ae15eaa2dfb1f16aef93d65d617b87feb45cb466dcedcb80fcf0e5b505d44aee89c016630029ef78181b908636fc6983c8a2ee7607f4395f47e9200b5ddf8baaf081f63b2eef4f484af6566471b06bd757e49673088447bfb6a8d74fedbbd1c0adf730233c3ac8414e16e6b548a370baea357aec17fbed1b8341c73c330c84bc6be0cf40d0ebc96e82311149c1789b3981c3f718aaba44b704e0dfd134b84b8f40a3aa68d2afea0250a89f7e60b7cd5e3013fe7350389afd7580fe64d168eba733e138714b8fc31ba0d782ac436e6dde28689fe5ad005891c05ea0c57cb880c19120ce094ed5d508e5b74d81035251d7169eaa19853340593f70d735569bdb10a4e514ab0324c59721979b76c46758e11e2b3eda9df55bea359e768f49e74ebb4dc0a4bbbf9e3d89efa6b64199e3831a9ba05edc9039fff224fe7f08b014021f5362d0f910c834b6a4b84bdd4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T510 : Nat := 4576794457040100000000
private def S510 : Nat := 67652010000
private def exps510 : List (Nat × Nat) := [(2, 8), (3, 8), (5, 8), (17, 8)]
private def certs510 : List (Nat × Gap) := [(1,⟨rootFrom (F510*1) (3270938490 <<< 1861) 16, 2258715105, 66237033736, 1750926196, 51346076031⟩), (17,⟨rootFrom (F510*17) (3371606223 <<< 1863) 16, 3593372191, 53652941519, 2940307523, 43901978196⟩), (5,⟨rootFrom (F510*5) (3657020407 <<< 1862) 16, 3536517214, 3879638423, 60531729275, 66404659866⟩), (85,⟨rootFrom (F510*85) (3769570353 <<< 1864) 16, 42816737749, 50660842448, 56518500322, 66872792995⟩), (3,⟨rootFrom (F510*3) (2832715827 <<< 1862) 16, 20238817856, 26070159807, 39513748991, 50898711481⟩), (51,⟨rootFrom (F510*51) (2919896640 <<< 1864) 16, 3504207863, 28642873165, 6011439997, 49136615208⟩), (15,⟨rootFrom (F510*15) (3167072575 <<< 1863) 16, 33100825360, 62572189663, 7172864367, 13559233787⟩), (255,⟨rootFrom (F510*255) (3264543688 <<< 1865) 16, 1668289875, 67150276714, 911827684, 36701943837⟩), (2,⟨rootFrom (F510*2) (2312902787 <<< 1862) 16, 4642745092, 11062440723, 24519717007, 58424038055⟩), (34,⟨rootFrom (F510*34) (2384085624 <<< 1864) 16, 17236736499, 65801017294, 15531253471, 59290358027⟩), (10,⟨rootFrom (F510*10) (2585903929 <<< 1863) 16, 3688873181, 13675165115, 16236530896, 60191074619⟩), (170,⟨rootFrom (F510*170) (2665488759 <<< 1865) 16, 8723684474, 28091039085, 15836080785, 50993587126⟩), (6,⟨rootFrom (F510*6) (4006065141 <<< 1862) 16, 30897970335, 57404917901, 7395992096, 13740912897⟩), (102,⟨rootFrom (F510*102) (4129357429 <<< 1864) 16, 914326027, 20009813164, 2521856412, 55190243021⟩), (30,⟨rootFrom (F510*30) (2239458494 <<< 1864) 16, 57629502491, 67335524346, 568863356, 664671925⟩), (510,⟨rootFrom (F510*510) (2308380979 <<< 1866) 16, 28980380296, 46680214783, 33453651055, 53885546034⟩)]
private theorem check510 : (certs510.all fun (r,w) => w.check (F510*r) S510) = true := by decide +kernel
private theorem sBound510 : T510 < (S510+1)^2 := by decide +kernel
private theorem matches510 : (certs510.map Prod.fst) = cores (exps510.map Prod.fst) := by decide +kernel
private theorem T_eq_510 : divProd 510 = T510 := by decide +kernel
private theorem fact_510_checked : F510*T510 = factorial 510 := by
  change F510*T510 = factFrom 1 0 (500+10)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_510 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 510) : factorial 510/Q+1 ≠ y^2 := by
  rw [T_eq_510] at hd
  exact exclude exps510 certs510 fact_510_checked (by decide +kernel) (by decide +kernel)
    sBound510 matches510 check510 hQ hd
#print axioms exclude_510
private def F511 : Nat := 0x1205dfd172ae0f5ec1a5ea5e446aef2ac4f231925525acc4bba6248103d35659a899e80770a62dfd024357c724de261cc70994dd1e8b1a571c3d1d96e97cf840ad5f75f5ca2006382ffa2cb53f4abf1da3f8c2d40839c10aaf7b053ddbe5d850db7a3e880a6833ff29f5c9581f619eaab12fc907c45a1fd5c636347a406c1af3214072aed1241fe23675247a5b576b3adc775acc4fd354dada8a11d8588f2258fa51001c66c63920328af9430cbbc5e31f876a73354891f34b3dbc1fc00fdcdbdf6606b4531ad4e3128d5dacd0e8e36481dc282b31d10506ae9d31049d320be57616904784edde0d26e57ebc4e442be4bd7498cfdf6166198cbb3c29baa05c24669d1b2403bf85746cc2a465da3816754e53454f562d62b857bd3bdecde4f1f11c32a03328020ff9faa80c3845ed2184f02a1f1bb926619ebe19fa5e6a627f8cec3f33a2fc42399baec3c86eac08d8b67a233b1b18980baf38f8e0b450fdff422c7e6d525e7319b71c688d73169f21551493834761811e01f335802f5a504ccc4b86d5ff3c7068dcc9d648f8bbf03fa417692b3bbde6c37292ca180bde8ba2d3ae3a2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T511 : Nat := 261121
private def S511 : Nat := 511
private def exps511 : List (Nat × Nat) := [(7, 2), (73, 2)]
private def certs511 : List (Nat × Gap) := [(1,⟨rootFrom (F511*1) (2279201754 <<< 1893) 16, 169, 388, 71, 163⟩), (73,⟨rootFrom (F511*73) (2434188540 <<< 1896) 16, 207, 247, 295, 352⟩), (7,⟨rootFrom (F511*7) (3015100514 <<< 1894) 16, 227, 456, 114, 229⟩), (511,⟨rootFrom (F511*511) (3220128761 <<< 1897) 16, 54, 85, 277, 436⟩)]
private theorem check511 : (certs511.all fun (r,w) => w.check (F511*r) S511) = true := by decide +kernel
private theorem sBound511 : T511 < (S511+1)^2 := by decide +kernel
private theorem matches511 : (certs511.map Prod.fst) = cores (exps511.map Prod.fst) := by decide +kernel
private theorem T_eq_511 : divProd 511 = T511 := by decide +kernel
private theorem fact_511_checked : F511*T511 = factorial 511 := by
  change F511*T511 = factFrom 1 0 (500+11)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_511 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 511) : factorial 511/Q+1 ≠ y^2 := by
  rw [T_eq_511] at hd
  exact exclude exps511 certs511 fact_511_checked (by decide +kernel) (by decide +kernel)
    sBound511 matches511 check511 hQ hd
#print axioms exclude_511
private def F512 : Nat := 0x47cf79cc64bef7eb9aefd37582f8555957dfc2753cd47185886eb5182fbf0fe0921ee1178cdd8fe243015400ceac44b8cf26f42a9a8f5b7e2eda9e2267e4d69eab09075ec74d62e7e560fa1c54e310c4d870cc3d939a25605438d85d7d65a5c802cbeca047ff3994df2e7830e6611391b8a5162abb5edb31e195bf4d4d28fbccd36fea30fbfac02d70dcf3cca86aaa95f1a66a3d68da55eb5398f9a412b2a569a7b3b6c2299a32628281ebb21fff3530b782abaa72c05acdf1bd44cc3d5ef40beaf6621c81d33b5392ce53c9ee0cbaed58cdb1e842a801d7a4c0fdeb935804984e675cf385eb45aa45078bdbc693ed278ec14e50d6d7f22f32d390717fc0a9c164fe5ec09a131b7b66cbf3c875dd53b37a89167b60ac2b83e04e5248f83b01e19e4ad27e739b5faa12af8b5842d5177ace6cc41c94d0a61adf0e3faa2a3ede97fcd8bdfc98bad9ca85efc15cbde1eb7fe75ad9a33118e72632aed84753685609a889e8129da4f8e8aee7afff1b951f6e1f50d3a3ebc5d510e30b1df22c074c4e49b9882bcacf1e401d0e949555c9f9820ceb1fab33df30a3444fca9962c03b4f0d03758a2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T512 : Nat := 35184372088832
private def S512 : Nat := 5931641
private def exps512 : List (Nat × Nat) := [(2, 45)]
private def certs512 : List (Nat × Gap) := [(1,⟨rootFrom (F512*1) (2274750188 <<< 1884) 16, 1833403, 2341684, 3091883, 3949057⟩), (2,⟨rootFrom (F512*2) (3216982567 <<< 1884) 16, 807940, 3641111, 691351, 3115684⟩)]
private theorem check512 : (certs512.all fun (r,w) => w.check (F512*r) S512) = true := by decide +kernel
private theorem sBound512 : T512 < (S512+1)^2 := by decide +kernel
private theorem matches512 : (certs512.map Prod.fst) = cores (exps512.map Prod.fst) := by decide +kernel
private theorem T_eq_512 : divProd 512 = T512 := by decide +kernel
private theorem fact_512_checked : F512*T512 = factorial 512 := by
  change F512*T512 = factFrom 1 0 (500+12)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_512 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 512) : factorial 512/Q+1 ≠ y^2 := by
  rw [T_eq_512] at hd
  exact exclude exps512 certs512 fact_512_checked (by decide +kernel) (by decide +kernel)
    sBound512 matches512 check512 hQ hd
#print axioms exclude_512
private def F513 : Nat := 0x11d90b7cda296c9da3a2b26351a2d76ed9c33a97c7312a4435f250d05884a098b66f752bbbce3c4bf7cc1f78ed28b325505ecde4a9608a724c5d145ab70020df63021884f7b8f8daff164272d45bccde8336e282110f15aa23b6548b582222b94c71012806f73160e288fa9152901ca312104b2b7340d9a6f2a1135f21ed953cebd9db427b9806ff64df821bc2f12b376aba8bc47364af59ddffecca23e1a2b89ebfff8d5eae8e14c11d7b455fcca9c808e80f24bd36d1f7c474900b043725c076d645eeab383c3af80bc1e7cce9b97c3391bbacce7b372ced0421e74fec65b23e69d36898ccbe9ff8bcf8f4b045ef98033b84dfdad53c95a426dc00b5049bacc0c9636be0f5ffaabb1a53c94d61cf03522aa7992f5c29f6fa9d2df813d138c3dd0d22a62809d65c97c7f976ea3d8b02bf88745a5561cb8170bfeb4b90c080e2332fa55cf8bf3179ed95ee0404316d16bfb86f1fd2254052db7c4ca632880ebfee2b6e40ede5eacfc735ebbcd41c07214d06ccc715e1b9621e5485b0d2f016a32eab29e5e50a8f34ab88f0806f4d271e0f289be0a208c95fe9153805441eecb104580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T513 : Nat := 69257922561
private def S513 : Nat := 263169
private def exps513 : List (Nat × Nat) := [(3, 12), (19, 4)]
private def certs513 : List (Nat × Gap) := [(1,⟨rootFrom (F513*1) (2268102114 <<< 1893) 16, 251581, 259887, 41284, 42647⟩), (19,⟨rootFrom (F513*19) (2471606977 <<< 1895) 16, 75073, 94938, 184491, 233309⟩), (3,⟨rootFrom (F513*3) (3928468098 <<< 1893) 16, 51073, 52894, 219914, 227755⟩), (57,⟨rootFrom (F513*57) (4280948861 <<< 1895) 16, 63853, 83061, 199893, 260024⟩)]
private theorem check513 : (certs513.all fun (r,w) => w.check (F513*r) S513) = true := by decide +kernel
private theorem sBound513 : T513 < (S513+1)^2 := by decide +kernel
private theorem matches513 : (certs513.map Prod.fst) = cores (exps513.map Prod.fst) := by decide +kernel
private theorem T_eq_513 : divProd 513 = T513 := by decide +kernel
private theorem fact_513_checked : F513*T513 = factorial 513 := by
  change F513*T513 = factFrom 1 0 (500+13)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_513 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 513) : factorial 513/Q+1 ≠ y^2 := by
  rw [T_eq_513] at hd
  exact exclude exps513 certs513 fact_513_checked (by decide +kernel) (by decide +kernel)
    sBound513 matches513 check513 hQ hd
#print axioms exclude_513
private def F514 : Nat := 0x8f576ba6eef3bb140d6d2994e68d15f217006448a63f780491d404e09716c808fbd40d032e19e370f74e5afaa383b20452ca45045b5de86f6c779f43ae830f04efcd4a7a72ef240ea40351e0e535cecbaa0ff94e16b133b2566f7a193f09a78e3f5b49e34cf978ea68d34b8e6f394ee81ae7e9821f59bb83719b78e10698880d664cf754d41d5dbd51d8eba17c01be1860dd9d47c7562ffc95ef9ca52453a9ceea24fc3ed687777fe79eba955cc1a7eeb10bce325d95e0169ad17567df1c2ae100d6e3b768bf8a58210e678025e1a0f4aa49e79ad2bfebc55bcaf1e32f144ce84cd050f30c502673c0938bb7b13d310b39d7866994f1ca860ecb294a26da39f298c8f2ed07b89180c8367d07ac8400b9ee9e17f5477191a1a2da18cb6e003e86979c537be9c09a19b5bc0a31ac40c349cdda1ae263d24a9147b3d9ba446398761b92c1f538d598d600650d6d6b16a249059776a95c06e0533858075f8e957eea704c0dff4e98fdcc7a04436acb7a59a20ab641d9a1d59a5c7a7ec83a102a75736e4e7b645d0bff9edb5ed8e65a8f2dcfcc171362b041fe78b330b44915cd696ff91ad3b62c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T514 : Nat := 264196
private def S514 : Nat := 514
private def exps514 : List (Nat × Nat) := [(2, 2), (257, 2)]
private def certs514 : List (Nat × Gap) := [(1,⟨rootFrom (F514*1) (3213851683 <<< 1906) 16, 169, 410, 54, 131⟩), (257,⟨rootFrom (F514*257) (3220122619 <<< 1910) 16, 13, 36, 173, 479⟩), (2,⟨rootFrom (F514*2) (2272536319 <<< 1907) 16, 17, 71, 108, 451⟩), (514,⟨rootFrom (F514*514) (2276970540 <<< 1911) 16, 3, 28, 55, 513⟩)]
private theorem check514 : (certs514.all fun (r,w) => w.check (F514*r) S514) = true := by decide +kernel
private theorem sBound514 : T514 < (S514+1)^2 := by decide +kernel
private theorem matches514 : (certs514.map Prod.fst) = cores (exps514.map Prod.fst) := by decide +kernel
private theorem T_eq_514 : divProd 514 = T514 := by decide +kernel
private theorem fact_514_checked : F514*T514 = factorial 514 := by
  change F514*T514 = factFrom 1 0 (500+14)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_514 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 514) : factorial 514/Q+1 ≠ y^2 := by
  rw [T_eq_514] at hd
  exact exclude exps514 certs514 fact_514_checked (by decide +kernel) (by decide +kernel)
    sBound514 matches514 check514 hQ hd
#print axioms exclude_514
private def F515 : Nat := 0x11f3e75fa596b02782cf4b39d0851b2c9f353fa2bf5b8a56ffdfb843668ae144149bac9b3f503061a51e10c6b46a0c8ab1a40f73e74833a64d0478aa3b4b872a02131deeb0418c563b52442abefda778ad0274bafd0a068f868ffdf2b16a003c85a491209ac6ad1714339df22fad4234985c303f42bf32fe097219083bd71556bf065571e3cd992d01c49707a9d4a8b5b960e5d341a31fc6adde34ea61d56e88f8c3e03b314484d78890e2a13670686371a1212993b2e0dc4a93d89f95288b7927fb3974889c240f7446aaabb02d6d1f578f0e214c0df2df4b57f87d80a9b601ca9a603c4df6889539fa1749676fc3ef690d3a12a1dddb98385953cf45a5c9f9214bb2283e394b5a83a381057ede493a1546be3b10a5bee8724cbae28fdd29e1a9eb6362d2666707457fe7258ae900a132cbc1fb4f7855de492ccdef4b63bee2ff88b3547deaaf944a3826c3852391f990e41f36f241a6c92a24478d76709e2284bbc91f3c8bddff2363837986461a12d8c88a52f66cb9d61895284cb67edd0590fa594f3d4960847c5c04388b34860e3dd324fc963f476bd2a6001c215641df39796a2fc5d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T515 : Nat := 265225
private def S515 : Nat := 515
private def exps515 : List (Nat × Nat) := [(5, 2), (103, 2)]
private def certs515 : List (Nat × Gap) := [(1,⟨rootFrom (F515*1) (2274758815 <<< 1911) 16, 276, 359, 143, 186⟩), (103,⟨rootFrom (F515*103) (2885785069 <<< 1914) 16, 292, 515, 55, 97⟩), (5,⟨rootFrom (F515*5) (2543257671 <<< 1912) 16, 85, 269, 79, 250⟩), (515,⟨rootFrom (F515*515) (3226405791 <<< 1915) 16, 185, 213, 337, 388⟩)]
private theorem check515 : (certs515.all fun (r,w) => w.check (F515*r) S515) = true := by decide +kernel
private theorem sBound515 : T515 < (S515+1)^2 := by decide +kernel
private theorem matches515 : (certs515.map Prod.fst) = cores (exps515.map Prod.fst) := by decide +kernel
private theorem T_eq_515 : divProd 515 = T515 := by decide +kernel
private theorem fact_515_checked : F515*T515 = factorial 515 := by
  change F515*T515 = factFrom 1 0 (500+15)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_515 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 515) : factorial 515/Q+1 ≠ y^2 := by
  rw [T_eq_515] at hd
  exact exclude exps515 certs515 fact_515_checked (by decide +kernel) (by decide +kernel)
    sBound515 matches515 check515 hQ hd
#print axioms exclude_515
private def F516 : Nat := 0x22f0ed16ef8d01d1c647b6c4f5c1e4e4903e609108da60f6117e07cc4fa1870863911f797d540ffb7cb96a498709e63d04429164651d93bd875009dd6568a93fdd87ddabf94eb4692770daf43462b998e75e1020ccd089b7919fc2b901cbbafd037cf285a5a15fed93c70a92dbb8c9df106c8504f2650d4f4d230ab655f0b8770dcc1afbeaf7782b887a21dfddd21c2b9b3a968c3c03096d1b4b0f58b38b32728bb4dc86fcdd27a0f82c3b169364e31084fc2c33da392d04ed83775459dd63965be8527e5db26c82ffb64e9db35a5316021723ae1c83ff4dbd3e4044c6d752b924a1c3de48e4fcd18a1fa27a85caa18c35bcb6cf44f4edff36a5f8ea7a2d8349119fb585eaaefb7087f79f6face6ce1a75b1a9790b2e9b593f6ec4638d19a9bd603cee6ed5b889d36b90da624255a3dac3897cc8ab460092fa444ff9a4355e28ac550ab9ac8ca0603f25ce969066e5748a88aac0f1aec572e08e8bed495bb6e9abf722aa0162a7caff74ccca1c3857343d0bf7928bfaff43752ee077027b80209bd357c2c4d541d902258654aacafb835ae526d65e2c75ce577da957a2c5f1853809388400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T516 : Nat := 18875488922505216
private def S516 : Nat := 137388096
private def exps516 : List (Nat × Nat) := [(2, 12), (3, 6), (43, 6)]
private def certs516 : List (Nat × Gap) := [(1,⟨rootFrom (F516*1) (3173498306 <<< 1897) 16, 8438153, 41083716, 27538397, 134079067⟩), (43,⟨rootFrom (F516*43) (2601252507 <<< 1900) 16, 95193445, 131661458, 6555312, 9066611⟩), (3,⟨rootFrom (F516*3) (2748330152 <<< 1898) 16, 6227191, 23638296, 30665093, 116404097⟩), (129,⟨rootFrom (F516*129) (2252750752 <<< 1901) 16, 11601956, 28327553, 55636305, 135842644⟩), (2,⟨rootFrom (F516*2) (2244002173 <<< 1898) 16, 1928799, 32846969, 7467584, 127171105⟩), (86,⟨rootFrom (F516*86) (3678726574 <<< 1900) 16, 399508, 25157511, 2161299, 136099661⟩), (6,⟨rootFrom (F516*6) (3886725775 <<< 1898) 16, 24771551, 28846347, 98280836, 114447541⟩), (258,⟨rootFrom (F516*258) (3185870666 <<< 1901) 16, 3099482, 3467183, 120752127, 135077320⟩)]
private theorem check516 : (certs516.all fun (r,w) => w.check (F516*r) S516) = true := by decide +kernel
private theorem sBound516 : T516 < (S516+1)^2 := by decide +kernel
private theorem matches516 : (certs516.map Prod.fst) = cores (exps516.map Prod.fst) := by decide +kernel
private theorem T_eq_516 : divProd 516 = T516 := by decide +kernel
private theorem fact_516_checked : F516*T516 = factorial 516 := by
  change F516*T516 = factFrom 1 0 (500+16)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_516 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 516) : factorial 516/Q+1 ≠ y^2 := by
  rw [T_eq_516] at hd
  exact exclude exps516 certs516 fact_516_checked (by decide +kernel) (by decide +kernel)
    sBound516 matches516 check516 hQ hd
#print axioms exclude_516
private def F517 : Nat := 0x4883b403fee65894fa7dc83e7004b8d5bf8fe8cca7336bde6472576cc9dab10bd4161635c9e06813e3a2ac38125dcb05225dcb2c43907ff40c09c2ad66bcc82aa1ccaef82e3746f5f6003344b9609d8ea93bb839392db4936d28c1c32fb0fda03c3e00741c53a73e4accba60b5facbb0fa5575b46cb01120325c7b40b21e229e1779dd0b4e6ebf5270ae685da11fdeb30baba8a2621c4787f9f5ab7d8f03f44823939046625b0d696298222b6c2b57abba3c289aa66673539f49d12d2d25ecb1307ff2a2b85fa1b65eca49952da8e30a7999e282657464a0584284b73e3ee5ece30d2da909e2f7d7e58907b4ac3ead09dd63d7511bd360137d2368bd83db05633514cda34f3282c8e888c987b6e10d92035ee626fd67b7c9bd2b12637662724e77d12bac304af2c92baeddda42ee6e4b1e2e60f8c72db6010788f164178b74f9e80457119ff164a83c8b9f7b97e73638870008ce20e88e47ca0b6ae56fb043155d75b37ccc172bb0b60a3ae94258dea28fed47fe47abd1a890813e3209dd9e7de1ca8e4a8916fce89f75f2f23dadeb746a5a29fdb798337ba9d02c39d6fc93a7c167bc650fd145b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T517 : Nat := 267289
private def S517 : Nat := 517
private def exps517 : List (Nat × Nat) := [(11, 2), (47, 2)]
private def certs517 : List (Nat × Gap) := [(1,⟨rootFrom (F517*1) (2285873558 <<< 1920) 16, 56, 59, 467, 492⟩), (47,⟨rootFrom (F517*47) (3917789893 <<< 1922) 16, 105, 346, 61, 201⟩), (11,⟨rootFrom (F517*11) (3790692455 <<< 1921) 16, 45, 176, 101, 395⟩), (517,⟨rootFrom (F517*517) (3248459771 <<< 1924) 16, 201, 215, 359, 384⟩)]
private theorem check517 : (certs517.all fun (r,w) => w.check (F517*r) S517) = true := by decide +kernel
private theorem sBound517 : T517 < (S517+1)^2 := by decide +kernel
private theorem matches517 : (certs517.map Prod.fst) = cores (exps517.map Prod.fst) := by decide +kernel
private theorem T_eq_517 : divProd 517 = T517 := by decide +kernel
private theorem fact_517_checked : F517*T517 = factorial 517 := by
  change F517*T517 = factFrom 1 0 (500+17)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_517 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 517) : factorial 517/Q+1 ≠ y^2 := by
  rw [T_eq_517] at hd
  exact exclude exps517 certs517 fact_517_checked (by decide +kernel) (by decide +kernel)
    sBound517 matches517 check517 hQ hd
#print axioms exclude_517
private def F518 : Nat := 0x23b2f3ab0609e30e4881f46aa9dd91de278e38a44accd5f99ce26e29523bcfc2de97dae73576c8b270d4645308e547bec3e220cda187fb28393f1f8deba85f22aa528b407d70bf40c8995969d59c53a9dd1f6adf5b4eab490d35fceabe3311459f84840ba2021a0d3c7ecadf732f31a663d9e15c88e45aab7284ecc9690dbb2829b4ac0a8456ac780ef1cb1cd0f885973f1fcbc2873bf9b14bc2254469756ba8782b323a1e7f8934f9d4797ede6849310b1fd980ff323896b8bc718e5a092d315e9677b20885de4551118c6480c982047ce9cfd45162de820042e55226c127dd73a23be653ad3cff284288a87780a861a15f8c1540463a3323bd9f924a29ab107f24b03b38aa60cfc71d9cc49311f4e666657fdb8704a86d5bbef78181039cb93935e094599cb07f2713189a30d5af869b6160b10f2a776f615678f5f223a596ace406e91323c5e282158c16012e8331db72ba8f5e2efe87c2222acc566239b93fe7d654e4599d7b956ebfb9748a84468bcc1ac271346c14b4e74106e6b18b2cc0b6ab830571c002194449382d67cc5aa7fd9130d36ac0a5c34871007347c6663abdf60c46921f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T518 : Nat := 71997768976
private def S518 : Nat := 268324
private def exps518 : List (Nat × Nat) := [(2, 4), (7, 4), (37, 4)]
private def certs518 : List (Nat × Gap) := [(1,⟨rootFrom (F518*1) (3207732067 <<< 1915) 16, 66260, 105599, 130359, 207754⟩), (37,⟨rootFrom (F518*37) (2438984053 <<< 1918) 16, 57165, 91631, 138086, 221341⟩), (7,⟨rootFrom (F518*7) (4243430661 <<< 1916) 16, 14283, 118504, 22681, 188181⟩), (259,⟨rootFrom (F518*259) (3226472628 <<< 1919) 16, 105254, 268279, 133, 339⟩), (2,⟨rootFrom (F518*2) (2268209097 <<< 1916) 16, 56637, 124441, 88204, 193799⟩), (74,⟨rootFrom (F518*74) (3449244326 <<< 1918) 16, 23167, 105713, 48149, 219708⟩), (14,⟨rootFrom (F518*14) (3000558596 <<< 1917) 16, 132838, 240395, 21207, 38378⟩), (518,⟨rootFrom (F518*518) (2281460675 <<< 1920) 16, 21107, 27699, 192643, 252808⟩)]
private theorem check518 : (certs518.all fun (r,w) => w.check (F518*r) S518) = true := by decide +kernel
private theorem sBound518 : T518 < (S518+1)^2 := by decide +kernel
private theorem matches518 : (certs518.map Prod.fst) = cores (exps518.map Prod.fst) := by decide +kernel
private theorem T_eq_518 : divProd 518 = T518 := by decide +kernel
private theorem fact_518_checked : F518*T518 = factorial 518 := by
  change F518*T518 = factFrom 1 0 (500+18)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_518 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 518) : factorial 518/Q+1 ≠ y^2 := by
  rw [T_eq_518] at hd
  exact exclude exps518 certs518 fact_518_checked (by decide +kernel) (by decide +kernel)
    sBound518 matches518 check518 hQ hd
#print axioms exclude_518
theorem band_509_519 {n Q y : Nat} (lo : 509 ≤ n) (hi : n < 519) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn509 : n=509
  · subst n; exact exclude_509 hQ hd
  by_cases hn510 : n=510
  · subst n; exact exclude_510 hQ hd
  by_cases hn511 : n=511
  · subst n; exact exclude_511 hQ hd
  by_cases hn512 : n=512
  · subst n; exact exclude_512 hQ hd
  by_cases hn513 : n=513
  · subst n; exact exclude_513 hQ hd
  by_cases hn514 : n=514
  · subst n; exact exclude_514 hQ hd
  by_cases hn515 : n=515
  · subst n; exact exclude_515 hQ hd
  by_cases hn516 : n=516
  · subst n; exact exclude_516 hQ hd
  by_cases hn517 : n=517
  · subst n; exact exclude_517 hQ hd
  by_cases hn518 : n=518
  · subst n; exact exclude_518 hQ hd
  omega
end KihelFarey
