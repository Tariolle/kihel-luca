module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F559 : Nat := 0x7fbffc902178e0fc4ebab112459bb01e22ab58f966ece366039be57acb40e9bc8a3fb34ab6b80f069810bb5ac863c860b4c0ab49176d1f6a980b15ebf7d38532f0b5415fd6b578e0247c652ddaee7f0ce483bc33b18c3d09b03c3828509e48ba74222f1186a5479329477171d2a974dd9d9f9eb077f1c014ab1c99a16a43b75a57086fc606bc851e8c534f1bfe65b8f38d758c276f4822e71986e7ffadecc1610390eb030b75eef3e08fa1056a749c78dbfaf0e5f90a73d21cfa82e362599b95535e7d8f5eacb70e2b2098e099b86fc12687808454f36e83abc28924a192c85db506d4144ba8bfc097bc8c426ed0e1facc1a1cf693421fa33600dc2b5cb4893cf996e4ed143c48ee52550f44e1dd38b0c93d17f9c82e0945b7d5efa0bb25048ee060224e65486a1f01fe422c6c36adeacc2228a6f84efb73eb1a0b141970959ad74227386fa033b82cd95d9623c252e19c0a7539d03a93e4ae83ccef4e9c3b648ef465f5c4579d27384cc4b964ce115fba6ff99f1f71c87eda23dcc779af5dfcdd7d432654852691cbb9f907e09af6bf7a50401b0b626c589b08e9123139031260875bdcaab5c7f1dbb913b6e448b999cc584d28121cdf65902c5be79c7f0e743dda61d82c0b6242c378f015e950514014e5e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T559 : Nat := 312481
private def S559 : Nat := 559
private def exps559 : List (Nat × Nat) := [(13, 2), (43, 2)]
private def certs559 : List (Nat × Gap) := [(1,⟨rootFrom (F559*1) (3034032607 <<< 2110) 16, 113, 165, 276, 403⟩), (43,⟨rootFrom (F559*43) (2486935288 <<< 2113) 16, 29, 85, 188, 551⟩), (13,⟨rootFrom (F559*13) (2734840034 <<< 2112) 16, 105, 481, 31, 142⟩), (559,⟨rootFrom (F559*559) (2241693175 <<< 2115) 16, 243, 287, 359, 424⟩)]
private theorem check559 : (certs559.all fun (r,w) => w.check (F559*r) S559) = true := by decide +kernel
private theorem sBound559 : T559 < (S559+1)^2 := by decide +kernel
private theorem matches559 : (certs559.map Prod.fst) = cores (exps559.map Prod.fst) := by decide +kernel
private theorem T_eq_559 : divProd 559 = T559 := by decide +kernel
private theorem fact_559_checked : F559*T559 = factorial 559 := by
  change F559*T559 = factFrom 1 0 (500+59)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_559 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 559) : factorial 559/Q+1 ≠ y^2 := by
  rw [T_eq_559] at hd
  exact exclude exps559 certs559 fact_559_checked (by decide +kernel) (by decide +kernel)
    sBound559 matches559 check559 hQ hd
#print axioms exclude_559
private def F560 : Nat := 0x87f5d04d6f2de181d1c82424149d3010cf0a30e42bc81d925e20afe116be299d59a2bbab0ba239a9fd09cf035cde97b8108547f3920311b5c2ace4770e129514bc1b8a564555cdfbf90aa068ec0b076588bbbce20bf83759296e6b2118a8665ad28cf1b07e885ae1434a90db391ae9f61e767c9bae3447e356df5d36ed90faa1cba5ab40543a16b34bd52ac0ba30f6b52fedb6f903348f9d7b0b395914b1710790b82a344112a0d8167f3382f6320d50ce498fa5b1cc51ab328273608d685c195611ebc4386500d9937be9c2275b21e749a5e4a25d603b8456344b4a42ff1ee0371c70e71b6f23c39c34a6924a905422fe161b13e13fdf173fa6ece78fed4f7b9723b6da2cb02427e7d65d93281c0f11b8be7d2710bcb33caabfea0d0f4968fe38c31f45f9880c2dbfddcd8101b9683f9dc5dea65cdd97ebbd103506bedde644ccff2ea4dfc1cbfe582f02cd90da3c951555c9a3e428b539a291a223f66aa99500f2d86f6636814e7d17b2ed83cada78feb709f98fe848371830284d351e3a0323ecfac103b813edab8e4d9b63a8dc113e036a442cc6f8de89c7b6d17839676c77eff6d6ee67637f1a1d6a4c7690d164d3fb3185744d0c82f340bc03c67eada037364653c7d98d0bbf04375297af0a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T560 : Nat := 3033054890961141760000000000
private def S560 : Nat := 55073177600000
private def exps560 : List (Nat × Nat) := [(2, 40), (5, 10), (7, 10)]
private def certs560 : List (Nat × Gap) := [(1,⟨rootFrom (F560*1) (3130010479 <<< 2078) 16, 27365011080445, 50748069073106, 13194195510116, 24468469723731⟩), (7,⟨rootFrom (F560*7) (4140614664 <<< 2079) 16, 10446375119093, 36630081423673, 14587992249888, 51152609190211⟩), (5,⟨rootFrom (F560*5) (3499458101 <<< 2079) 16, 5549998582811, 28841601075524, 8240694292198, 42824302351541⟩), (35,⟨rootFrom (F560*35) (2314673965 <<< 2081) 16, 6924568128343, 9443524013606, 39069681451218, 53282091843149⟩), (2,⟨rootFrom (F560*2) (2213251635 <<< 2079) 16, 4955176951873, 18084354173184, 11654113798057, 42532713472319⟩), (14,⟨rootFrom (F560*14) (2927856707 <<< 2080) 16, 40121149608567, 46696484926294, 21397126950418, 24903838146573⟩), (10,⟨rootFrom (F560*10) (2474490554 <<< 2080) 16, 12260553740795, 26380418300394, 18948562576974, 40770671336689⟩), (70,⟨rootFrom (F560*70) (3273443313 <<< 2081) 16, 7148403016277, 34628430346829, 8646024066133, 41883234824528⟩)]
private theorem check560 : (certs560.all fun (r,w) => w.check (F560*r) S560) = true := by decide +kernel
private theorem sBound560 : T560 < (S560+1)^2 := by decide +kernel
private theorem matches560 : (certs560.map Prod.fst) = cores (exps560.map Prod.fst) := by decide +kernel
private theorem T_eq_560 : divProd 560 = T560 := by decide +kernel
private theorem fact_560_checked : F560*T560 = factorial 560 := by
  change F560*T560 = factFrom 1 0 (500+60)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_560 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 560) : factorial 560/Q+1 ≠ y^2 := by
  rw [T_eq_560] at hd
  exact exclude exps560 certs560 fact_560_checked (by decide +kernel) (by decide +kernel)
    sBound560 matches560 check560 hQ hd
#print axioms exclude_560
private def F561 : Nat := 0x7e9d5677d2a113a998a771ae4ed33cb1352451488c96cb41bfd04119f968ecf980e6ecda1760dfa010da2d4a93c0e04d4724bf5a66d6295b9cd66861d4bcfc3501a93c623e52d613ee3229a90e4786c219b59f51865a99c8125f7109554f353369595054aef65722594bf915f6e2f15511209144b8a179b464c23413410beeff2a026c2822674ef464318410808b20a0a1c479f28cfc924580dff0d6dd6342b7c156adf4d96fee16754429628f50fb25dbcbacabb35389add703b57bfb999de5996f87f3b20cf1ebd207148b3f4c4b1ec629afc1390a8f1b646a22f72f4007bbc874aae5c6bb7a81846db32e0fc21d5c32ffd629d1ea4d4b0bf480fffd1a97de3f5af86ea97bb46e9bff27d15a57994db1479f49c88b33e64efa2b6fed5c37f0dd3d539372ede51a8a1373a1500c7dfda9e33156f22dc8029150bcee9302e084f629d591adb4ddfa69c68a81968aa3a134b8bcba4a78cfc9acfb66e80da36d1a638127fd57a0e359b1df5a7f574d21008216babf9f471d7c3775d62b8142d7a59b61d27c51c33e3161f2c9c14e504e23c197ab0828bd5b7dcb9013059367b2148af77c4a65c3eb22dfde4ff4119453e4a9ad1846be856f32ce3293c3161ddafbf71f7593e01a0c9fc0afccaef2900956087a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T561 : Nat := 99049307841
private def S561 : Nat := 314721
private def exps561 : List (Nat × Nat) := [(3, 4), (11, 4), (17, 4)]
private def certs561 : List (Nat × Gap) := [(1,⟨rootFrom (F561*1) (3020520401 <<< 2110) 16, 199519, 238166, 74899, 89407⟩), (17,⟨rootFrom (F561*17) (3113481165 <<< 2112) 16, 161584, 302629, 15341, 28732⟩), (11,⟨rootFrom (F561*11) (2504483211 <<< 2112) 16, 19115, 78788, 74202, 305845⟩), (187,⟨rootFrom (F561*187) (2581562204 <<< 2114) 16, 63651, 255256, 16108, 64597⟩), (3,⟨rootFrom (F561*3) (2615847400 <<< 2111) 16, 150469, 252930, 173302, 291311⟩), (51,⟨rootFrom (F561*51) (2696353783 <<< 2113) 16, 29830, 160891, 30361, 163755⟩), (33,⟨rootFrom (F561*33) (2168946084 <<< 2113) 16, 149582, 164007, 187763, 205870⟩), (561,⟨rootFrom (F561*561) (2235698450 <<< 2115) 16, 45123, 183844, 45298, 184557⟩)]
private theorem check561 : (certs561.all fun (r,w) => w.check (F561*r) S561) = true := by decide +kernel
private theorem sBound561 : T561 < (S561+1)^2 := by decide +kernel
private theorem matches561 : (certs561.map Prod.fst) = cores (exps561.map Prod.fst) := by decide +kernel
private theorem T_eq_561 : divProd 561 = T561 := by decide +kernel
private theorem fact_561_checked : F561*T561 = factorial 561 := by
  change F561*T561 = factFrom 1 0 (500+61)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_561 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 561) : factorial 561/Q+1 ≠ y^2 := by
  rw [T_eq_561] at hd
  exact exclude exps561 certs561 fact_561_checked (by decide +kernel) (by decide +kernel)
    sBound561 matches561 check561 hQ hd
#print axioms exclude_561
private def F562 : Nat := 0x5321577c17a4b41efc815d99f2693a6b9d00a5d5e8fefa792577d7eab3c7c6123db0a78ba83e370c9f9bb842ed6a2a3dceafb86542742f25f5d0c62db77150045fb83989984de9414eaaa39ca175e6cc871c3ad4497604eb361f89eb311d45e3ca97b5c0f1130b50babbeac2a36c478936ef5b6c0d3e0f6c05a87b1b5c22c114ba7ec01547ec9ba59bf3b686c424884f9519325e91850e7196c9fdbe07804ce8ff8cf7e9d1e76d588ed13e8e14ab0d7aeeb81a099d6435943a82da6ffbbe22ce9d73b3f058ca87515714876ab4b261e9047af56d38c638bd8c3b5a308714c20529734ec594dbd2bd8771994e5e9a999963adeec50c7f427186f376a122bbeed2702a2a0ac48ec1560ff36cd45d528fa1bb9f46d430aae7a12f938edfce37871b3e29aeeea61ecb9e69c497e83658cf10835b87729f0953d937398d9dfac91ecb13a3842a8c550ef205c8f0479258831ce7ce7a1055101656d9293ec2384d20307cf6da3f022672f3e3fd8254e19420779fc1c32df7ba8ed0ef57fddf9754b3d2130021293e246a18a7908ed5e825ca47867288e0e225b70672a51a7618775cea7111d8165a2e522425c288f24cce481829ee545f97f13796723baf0a3c38cf77242adc09b75ee89dae0adb9e2d260908d364c3396850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T562 : Nat := 315844
private def S562 : Nat := 562
private def exps562 : List (Nat × Nat) := [(2, 2), (281, 2)]
private def certs562 : List (Nat × Gap) := [(1,⟨rootFrom (F562*1) (2447481394 <<< 2124) 16, 26, 49, 277, 522⟩), (281,⟨rootFrom (F562*281) (2564204017 <<< 2128) 16, 64, 553, 25, 216⟩), (2,⟨rootFrom (F562*2) (3461261380 <<< 2124) 16, 219, 475, 148, 321⟩), (562,⟨rootFrom (F562*562) (3626332097 <<< 2128) 16, 102, 211, 175, 362⟩)]
private theorem check562 : (certs562.all fun (r,w) => w.check (F562*r) S562) = true := by decide +kernel
private theorem sBound562 : T562 < (S562+1)^2 := by decide +kernel
private theorem matches562 : (certs562.map Prod.fst) = cores (exps562.map Prod.fst) := by decide +kernel
private theorem T_eq_562 : divProd 562 = T562 := by decide +kernel
private theorem fact_562_checked : F562*T562 = factorial 562 := by
  change F562*T562 = factFrom 1 0 (500+62)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_562 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 562) : factorial 562/Q+1 ≠ y^2 := by
  rw [T_eq_562] at hd
  exact exclude exps562 certs562 fact_562_checked (by decide +kernel) (by decide +kernel)
    sBound562 matches562 check562 hQ hd
#print axioms exclude_562
private def F563 : Nat := 0x190a33be3a8e261a325e466de226a6af10994533a3efa77994236e6b2bb96d5f181171237ec4076c5f26735b36cba1abc07ce95a8e2987809ee02be59eb893526545f962bc3e7dc1a21e418aaa9947ae3cb5668f58059ac0ca3c3576b5f9f9807a52bce8d70d54c147d320d933221a372a6a4e6956a820bcb15f4cded07b5ee90aa1b44318fb5aacfceec38b6d5e2207faa0c82e40b494470263a51c6879eb0a919399dfafb005ad73fab267e3653aee369e37a5c3e6c26c7f34d0a44993b8337ca8ad23e5fab70ce5eb08bf09e01822644fba636f6122f0c61893ad4c7c2665f68981aadf13cba503275d65bd5a70c2962890c2de00e8073a9e5f0c4eba9c1266758f4c60cf20e7b88b7a58a281218fff07dca1638dc6878ad8e201d5393543da7425b755cd18249e0b4da29bb8b594d11506972c3bdaffd654a7b2651d6af4bad1198c21e791e1b1f293b20aea85b429a9af3fe1e339be9666dead97dde93162f009e289198d518afd28ed29b7725c9040a8d69d55b34b1a8be0d20470ed2f07a5a2bd107e0f6e1f9ef8aa19ee3c0315d5094f3ed64cb662f1cfadb0e41a1e84e15836d19762516fd8ade87dd70572b9474fed90401216a2b60ebc24fe3babbac6a1e9b43a083098bfb8c14fc8ec2a26cea296cf75d2d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T563 : Nat := 563
private def S563 : Nat := 23
private def exps563 : List (Nat × Nat) := [(563, 1)]
private def certs563 : List (Nat × Gap) := [(1,⟨rootFrom (F563*1) (2686493248 <<< 2133) 16, 2, 9, 5, 22⟩), (563,⟨rootFrom (F563*563) (3984005857 <<< 2137) 16, 1, 13, 1, 12⟩)]
private theorem check563 : (certs563.all fun (r,w) => w.check (F563*r) S563) = true := by decide +kernel
private theorem sBound563 : T563 < (S563+1)^2 := by decide +kernel
private theorem matches563 : (certs563.map Prod.fst) = cores (exps563.map Prod.fst) := by decide +kernel
private theorem T_eq_563 : divProd 563 = T563 := by decide +kernel
private theorem fact_563_checked : F563*T563 = factorial 563 := by
  change F563*T563 = factFrom 1 0 (500+63)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_563 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 563) : factorial 563/Q+1 ≠ y^2 := by
  rw [T_eq_563] at hd
  exact exclude exps563 certs563 fact_563_checked (by decide +kernel) (by decide +kernel)
    sBound563 matches563 check563 hQ hd
#print axioms exclude_563
private def F564 : Nat := 0x10f9bf3d99ba8ce355d4485403ecde16b9d2e98642ecc4175e4d97d0c622c4f483194e1bee11c408d12546cb5c8657b3d530cbe4cfa57ebd132767b3327a54acca8c92776a9562f7f97272bf15811b052acd7049deffa7ecc1dd12e89535166f9d344b80f33d64af016505f56ae65c9ad1696343ba0741c21aefffa961f0b069949a24517ffc72b7fe5fc333bb011148e379cc6ac554fedfd2d3fa94d54b1ceb4aba65c9ee05a9ed487d1abb241d3d9a62776b62608d0becd4c0cc93f6718df7c85c10c18eb5072fe3c1ffa5a90fc6e553b7cd20f6885496e556bb8e6c4e8639cb38386d2bcefbe5dd4a2c0a6c215682bffddb9041be34e4b2310a0043ee2700e8548ae0e22eb609c81ab97ed6b6e4af7971d887257b3095997cdfdc6504b9d1693b972c9f08d0c3ed7466ed1004947186e6dafef6dec7212ee77ade09ed8516978320a230cd4f27d2dccc0e4986575eb468ba0791267ad974743afb79d93b76c4a8ed2029d051191c22c5659bc1cfbcdd2d0755fcf2b0afc328764d91a8607c3019a7a2b5ebcd79730ab0497c09fc0a722e0dbfb07b6e99df701a37a590f429ecd7fc601d393bbbed87bde10d47160368ae9108bdd8208d82ca5168364b0f109f9ad813b383f5b130ca54d13cccd65dc246485db00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T564 : Nat := 32186564504948736
private def S564 : Nat := 179406144
private def exps564 : List (Nat × Nat) := [(2, 12), (3, 6), (47, 6)]
private def certs564 : List (Nat × Gap) := [(1,⟨rootFrom (F564*1) (2211984671 <<< 2115) 16, 29518250, 145558019, 9610329, 47389681⟩), (47,⟨rootFrom (F564*47) (3791150720 <<< 2117) 16, 117467779, 148454872, 80072397, 101194877⟩), (3,⟨rootFrom (F564*3) (3831269835 <<< 2115) 16, 87638154, 100568759, 116561465, 133759571⟩), (141,⟨rootFrom (F564*141) (3283232833 <<< 2118) 16, 9292559, 50428186, 24376736, 132285905⟩), (2,⟨rootFrom (F564*2) (3128218721 <<< 2115) 16, 2188123, 16251621, 22438942, 166658447⟩), (94,⟨rootFrom (F564*94) (2680748383 <<< 2118) 16, 7898635, 167902041, 2185866, 46465163⟩), (6,⟨rootFrom (F564*6) (2709116881 <<< 2116) 16, 8431281, 154404682, 7786426, 142595251⟩), (282,⟨rootFrom (F564*282) (2321596201 <<< 2119) 16, 96048451, 174063024, 16779273, 30408101⟩)]
private theorem check564 : (certs564.all fun (r,w) => w.check (F564*r) S564) = true := by decide +kernel
private theorem sBound564 : T564 < (S564+1)^2 := by decide +kernel
private theorem matches564 : (certs564.map Prod.fst) = cores (exps564.map Prod.fst) := by decide +kernel
private theorem T_eq_564 : divProd 564 = T564 := by decide +kernel
private theorem fact_564_checked : F564*T564 = factorial 564 := by
  change F564*T564 = factFrom 1 0 (500+64)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_564 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 564) : factorial 564/Q+1 ≠ y^2 := by
  rw [T_eq_564] at hd
  exact exclude exps564 certs564 fact_564_checked (by decide +kernel) (by decide +kernel)
    sBound564 matches564 check564 hQ hd
#print axioms exclude_564
private def F565 : Nat := 0x36f87c4880ace43302e4b2fbb8d27578eb4cbd85363388fc69adecc6d090076ef8a3a0fa6068b2b425fbab140f7e6dc603aa025ad7490f866f5c6608279106c2da7668b6fe51b6699e83c458741203c158a8c4a0ee45395ca1b14dc0aa6a1ef931b17cf2ba5ffde17d37f10a5c4f8ba94a6ea14e929f44dde70f90ce1b24ed730afc68c82c011f0e4576e5b5859943d05ea0c8e7f9ac99a6d91343509f9c5ba8d9e9026ee89bc000ff98b0d1ee3aed57e96b61991cc1fd95b46630bf8bbfa4297f7715de84b216fec20fe448b745c78f4bc703d698cc22810b5a45d771299c9818d53fa8373fe920613974b0dfb6a70cb5cf4537b0df008ca443237aafb2268792c20a2060391f2ec52be9ae1f41a4ea7f583b95879293f8b22e6883717b929adf28d26e5e02d627e437fa9c8f80852bfd61dc6c1d436e3bc5252fe4faf6dc7ecc46aac49ed96b4f20a471890c9f70c7af9917f1afd8f1a9deecaa2afbeae978885f42aba60e102c4b74887b00223ca765f1105547b01908b50bd088dd8efd7b42942f06eaa0a3226a5c26c8dab9700ceb17e5902be1759e95e360e456a608609b3bedffa6b2c9762a25f0b3b62f744b0e59b6f3812c08723ea5fa04cfe185d7cab885f5365a8e82a4a118d54ba29cd485b7e20152805899700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T565 : Nat := 319225
private def S565 : Nat := 565
private def exps565 : List (Nat × Nat) := [(5, 2), (113, 2)]
private def certs565 : List (Nat × Gap) := [(1,⟨rootFrom (F565*1) (3980478627 <<< 2137) 16, 10, 331, 11, 364⟩), (113,⟨rootFrom (F565*113) (2644566763 <<< 2141) 16, 227, 318, 232, 325⟩), (5,⟨rootFrom (F565*5) (2225155198 <<< 2139) 16, 335, 491, 131, 192⟩), (565,⟨rootFrom (F565*565) (2956715526 <<< 2142) 16, 275, 402, 288, 421⟩)]
private theorem check565 : (certs565.all fun (r,w) => w.check (F565*r) S565) = true := by decide +kernel
private theorem sBound565 : T565 < (S565+1)^2 := by decide +kernel
private theorem matches565 : (certs565.map Prod.fst) = cores (exps565.map Prod.fst) := by decide +kernel
private theorem T_eq_565 : divProd 565 = T565 := by decide +kernel
private theorem fact_565_checked : F565*T565 = factorial 565 := by
  change F565*T565 = factFrom 1 0 (500+65)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_565 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 565) : factorial 565/Q+1 ≠ y^2 := by
  rw [T_eq_565] at hd
  exact exclude exps565 certs565 fact_565_checked (by decide +kernel) (by decide +kernel)
    sBound565 matches565 check565 hQ hd
#print axioms exclude_565
private def F566 : Nat := 0x791b8aacac3ce70e951f2df30116367c4a1d1de27793b298532a34bd7fc52535fb131c57d6bcc50785ec0940b22b9c9cbdb562852b81cefbaadda466a3f635cf22bf3c1509dd350f99e5185710b8cc58f81f0e1a7952a059655a91973ba123444c18f7c2753dbbba176c21bde8a5f85e71f34512b0e04045aa44864d5802c663e8a5a299de058b6b0b4c1a8ad2af000fe411769bcea0fbcef08bb6717956f6986aabe58839002430388a4ddacd352808797d2465d6575d981a86b7071a748c659bef1479ced484964ed9263eda5899db293fee79c40920c9902ddedcf5bf97cfdfcc78e02ed3224c98be0fc234decd37560e52173d86fa61b992ca9f80372c3d3659a1ee8df15a283d95f11bf0d827968067b71a1dfc831073d9a3a715cbe8d19685c3ce2e8cc699fd191318c58830edbe700fd71daa5cc5b695253736d299773b8374a520be4af9e53e05ac8a48f5255cac4b48a66d6e77567f6bd79f2e4f879289a18a15565f294df2b194fe5236822670d41cedd90663d5c7bbea482308f72bd8a600a2b1543d9809efe65d24c5fcc5912d090b3819ad59e8b2ff5ee7c0cc98a88faef1fc141ab9062d6e465846a378b20803ad7a8d8a85e61dffd214bddf335e3522477d1db7d94309c05cfd4d1c764b8edd4a8dfd50f4680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T566 : Nat := 320356
private def S566 : Nat := 566
private def exps566 : List (Nat × Nat) := [(2, 2), (283, 2)]
private def certs566 : List (Nat × Gap) := [(1,⟨rootFrom (F566*1) (2954102432 <<< 2142) 16, 485, 566, 6, 7⟩), (283,⟨rootFrom (F566*283) (3105980933 <<< 2146) 16, 349, 477, 379, 518⟩), (2,⟨rootFrom (F566*2) (4177731724 <<< 2142) 16, 497, 536, 51, 55⟩), (566,⟨rootFrom (F566*566) (2196260180 <<< 2147) 16, 11, 158, 36, 517⟩)]
private theorem check566 : (certs566.all fun (r,w) => w.check (F566*r) S566) = true := by decide +kernel
private theorem sBound566 : T566 < (S566+1)^2 := by decide +kernel
private theorem matches566 : (certs566.map Prod.fst) = cores (exps566.map Prod.fst) := by decide +kernel
private theorem T_eq_566 : divProd 566 = T566 := by decide +kernel
private theorem fact_566_checked : F566*T566 = factorial 566 := by
  change F566*T566 = factFrom 1 0 (500+66)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_566 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 566) : factorial 566/Q+1 ≠ y^2 := by
  rw [T_eq_566] at hd
  exact exclude exps566 certs566 fact_566_checked (by decide +kernel) (by decide +kernel)
    sBound566 matches566 check566 hQ hd
#print axioms exclude_566
private def F567 : Nat := 0x1899d7f10fa90c4b0947ca2bad9782242f3b61385d256a211c4e061967645d01613d274e96e69cd8be70e3feedacbbb3a10255a0de396ccc0d86fdcd3b177c351159de63f817dc413197064a148c6cd027aa2e0acc72a9746495583d5ac10a855b373af94d25e3503fc894ccfdad2660d2e1ba30ed7f7e3e6fd2e36371eef91ef0b10d75f878718985743741761b0cdfe910a62c636a05c055f2ce669b0b229b216f5735577f41fd21d0e7ed1562f8a6bf67ccc3da830170427874847bc2bafa43932ca7977fa406895e777723a09ccc4605b59437981c6c4b47b7b4be92424a47840c5490b7dfff13c93f907bca1da7658bfd315e178ea4900607f8938f2dc3027e69b1f0e8f9c363ac873077d7912d0cd8f97edfa31f35b5f8f80b32bd6b8f65d8d48c26afd50bbdb0800b85e47b06e76f72fd52e985986249578d13c46eb9bad5e7ac90a6a605f0c2f34b447a69629edcebe0161b08c43a0994a8e5014499f89825ba47a2c4a43dd2c50a4e677663fd0eca0a9f9694b8b72876222230c02f971934bee288253dc139b2e4e2c8c9c5e3390a9b2e3b1c323012bbb9b11bad4df8e01d18f44a5b7614dda1c7f4f0f824a2f7ebb5a12f2f43bd54195676ae5db4a12a673061ae6cf2dd14832d22b234f9fdf7b13d8790cca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T567 : Nat := 58602385427607
private def S567 : Nat := 7655219
private def exps567 : List (Nat × Nat) := [(3, 20), (7, 5)]
private def certs567 : List (Nat × Gap) := [(1,⟨rootFrom (F567*1) (2662844614 <<< 2133) 16, 4542993, 7516258, 3977275, 6580293⟩), (7,⟨rootFrom (F567*7) (3522612314 <<< 2134) 16, 529804, 4118623, 609503, 4738192⟩), (3,⟨rootFrom (F567*3) (2306091082 <<< 2134) 16, 4449036, 7633625, 59045, 101309⟩), (21,⟨rootFrom (F567*21) (3050671752 <<< 2135) 16, 242085, 383852, 4682288, 7424275⟩)]
private theorem check567 : (certs567.all fun (r,w) => w.check (F567*r) S567) = true := by decide +kernel
private theorem sBound567 : T567 < (S567+1)^2 := by decide +kernel
private theorem matches567 : (certs567.map Prod.fst) = cores (exps567.map Prod.fst) := by decide +kernel
private theorem T_eq_567 : divProd 567 = T567 := by decide +kernel
private theorem fact_567_checked : F567*T567 = factorial 567 := by
  change F567*T567 = factFrom 1 0 (500+67)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_567 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 567) : factorial 567/Q+1 ≠ y^2 := by
  rw [T_eq_567] at hd
  exact exclude exps567 certs567 fact_567_checked (by decide +kernel) (by decide +kernel)
    sBound567 matches567 check567 hQ hd
#print axioms exclude_567
private def F568 : Nat := 0x780b642c82d18510e80871ca7192712b9aaeebfb82193e2b3ba29145d9a1304b3b168c66cc6124df081f92be5c743ce82f21dd0609c82e6421b1e8279daf88fbf3745471a4c9159afbd5ece9dcbcbd418abba296d3a88df49cc863185ee1b4a6499fe30afb4050dfb8c4c79113040e22bae54efa9149735f479c0c972c8abadc8b12152d1f26c53c2ad382195b116fd304bed3e021a2db67e8312b34e32a98d84f139288f1b1e9f97cff9b7096cff12acd48aad88fc51bd033935a879253446bef21db51a7bf00232392046d3924626540238066705a0ff8dd3d20b478cd3f24adc612ea46ca3de9d6779f11d0e71026598beb52c8c049dffc638dedb70b99e450fa7a7d882c29f93938c8a3079c68badf49acd21b1b0293662004ce87666a0cf89dd925369d6b09a76a7db6d2c9d2b2954737a6ccb883394acf7f06bd8b130aec50d56ea6afd78d888cfe62c000649623d8ed4e5c174c943977e477beeadcf00670b5697875703efd96221c2879bfaa5c2184f0a12ca711317589537e450159e5776b772b6ff7eb3fbea40518a7798816264320bf004fbb3123b1111011e4493b860087cb303e69ebe3c1391a172479ce7c4ada6e07a12b9dd2e3bc641f7079dcb0509149e688563e12216a31402dea0e13f518edc1cab8939e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T568 : Nat := 104086245376
private def S568 : Nat := 322624
private def exps568 : List (Nat × Nat) := [(2, 12), (71, 4)]
private def certs568 : List (Nat × Gap) := [(1,⟨rootFrom (F568*1) (2941108236 <<< 2142) 16, 162950, 234573, 113587, 163513⟩), (71,⟨rootFrom (F568*71) (3097777312 <<< 2145) 16, 85038, 111763, 213583, 280706⟩), (2,⟨rootFrom (F568*2) (4159355155 <<< 2142) 16, 68490, 220909, 45799, 147721⟩), (142,⟨rootFrom (F568*142) (2190459344 <<< 2146) 16, 29593, 124004, 58298, 244287⟩)]
private theorem check568 : (certs568.all fun (r,w) => w.check (F568*r) S568) = true := by decide +kernel
private theorem sBound568 : T568 < (S568+1)^2 := by decide +kernel
private theorem matches568 : (certs568.map Prod.fst) = cores (exps568.map Prod.fst) := by decide +kernel
private theorem T_eq_568 : divProd 568 = T568 := by decide +kernel
private theorem fact_568_checked : F568*T568 = factorial 568 := by
  change F568*T568 = factFrom 1 0 (500+68)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_568 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 568) : factorial 568/Q+1 ≠ y^2 := by
  rw [T_eq_568] at hd
  exact exclude exps568 certs568 fact_568_checked (by decide +kernel) (by decide +kernel)
    sBound568 matches568 check568 hQ hd
#print axioms exclude_568
theorem band_559_569 {n Q y : Nat} (lo : 559 ≤ n) (hi : n < 569) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn559 : n=559
  · subst n; exact exclude_559 hQ hd
  by_cases hn560 : n=560
  · subst n; exact exclude_560 hQ hd
  by_cases hn561 : n=561
  · subst n; exact exclude_561 hQ hd
  by_cases hn562 : n=562
  · subst n; exact exclude_562 hQ hd
  by_cases hn563 : n=563
  · subst n; exact exclude_563 hQ hd
  by_cases hn564 : n=564
  · subst n; exact exclude_564 hQ hd
  by_cases hn565 : n=565
  · subst n; exact exclude_565 hQ hd
  by_cases hn566 : n=566
  · subst n; exact exclude_566 hQ hd
  by_cases hn567 : n=567
  · subst n; exact exclude_567 hQ hd
  by_cases hn568 : n=568
  · subst n; exact exclude_568 hQ hd
  omega
end KihelFarey
