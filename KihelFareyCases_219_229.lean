module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F219 : Nat := 0x14ffd15f6528d51317acc67c704915e918af9f8d9f6a3d1cf84ec22153bf19510c35a19c8cb086bf5925eb3cbae09b92c6b8fe94ba618b1402c4ac418ca12b020842ead11b5313a28888d8756a50e7097e7bc36ba6de894310fad6212afaf77ef593dc68446575075cd2f8f873b7ebf602e3aa3f60d9bc9b85599d0cbdaea66ad76fb1e0665c8240d664f1621bc9f7f7c9c600000000000000000000000000000000000000000000000000000
private def T219 : Nat := 47961
private def S219 : Nat := 219
private def exps219 : List (Nat × Nat) := [(3, 2), (73, 2)]
private def certs219 : List (Nat × Gap) := [(1,⟨rootFrom (F219*1) (2460209916 <<< 657) 16, 9, 62, 26, 179⟩), (73,⟨rootFrom (F219*73) (2627505342 <<< 660) 16, 19, 60, 51, 161⟩), (3,⟨rootFrom (F219*3) (4261208572 <<< 657) 16, 32, 175, 15, 82⟩), (219,⟨rootFrom (F219*219) (2275486375 <<< 661) 16, 4, 111, 7, 194⟩)]
private theorem check219 : (certs219.all fun (r,w) => w.check (F219*r) S219) = true := by decide +kernel
private theorem sBound219 : T219 < (S219+1)^2 := by decide +kernel
private theorem matches219 : (certs219.map Prod.fst) = cores (exps219.map Prod.fst) := by decide +kernel
private theorem T_eq_219 : divProd 219 = T219 := by decide +kernel
private theorem fact_219_checked : F219*T219 = factorial 219 := by
  change F219*T219 = factFrom 1 0 (200+19)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_219 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 219) : factorial 219/Q+1 ≠ y^2 := by
  rw [T_eq_219] at hd
  exact exclude exps219 certs219 fact_219_checked (by decide +kernel) (by decide +kernel)
    sBound219 matches219 check219 hQ hd
#print axioms exclude_219
private def F220 : Nat := 0x20c96d105f040f860ebf70a225040e5abf7d255004011d2afe65b8bb7a90f7407b666bbdf058bd89163a71ca2801322f827e9bf00d16e6316d1b5a6f59a544bc60497b88432cc87e5a3e2d522aaeb5766c40d21f88aa6f8e86e11fc3870f81505231f4bc2f4a92e92e2e9545f51372a5f87688b6ad5f970711a96654c80ccae032a6dcd6f50f9ae4a4dba78468726be6800000000000000000000000000000000000000000000000000
private def T220 : Nat := 113379904000000
private def S220 : Nat := 10648000
private def exps220 : List (Nat × Nat) := [(2, 12), (5, 6), (11, 6)]
private def certs220 : List (Nat × Gap) := [(1,⟨rootFrom (F220*1) (3074110862 <<< 645) 16, 1218197, 2943630, 3579792, 8650147⟩), (11,⟨rootFrom (F220*11) (2548918073 <<< 647) 16, 3718400, 5711271, 4087831, 6278698⟩), (5,⟨rootFrom (F220*5) (3436960428 <<< 646) 16, 660997, 3914731, 1498854, 8876909⟩), (55,⟨rootFrom (F220*55) (2849777040 <<< 648) 16, 3043333, 9573525, 550190, 1730753⟩), (2,⟨rootFrom (F220*2) (2173724637 <<< 646) 16, 8151873, 10157593, 511384, 637207⟩), (22,⟨rootFrom (F220*22) (3604714508 <<< 647) 16, 788481, 3022595, 2513186, 9634149⟩), (10,⟨rootFrom (F220*10) (2430298026 <<< 647) 16, 3482597, 3533085, 8659518, 8785057⟩), (110,⟨rootFrom (F220*110) (4030193340 <<< 648) 16, 930618, 6453991, 692191, 4800460⟩)]
private theorem check220 : (certs220.all fun (r,w) => w.check (F220*r) S220) = true := by decide +kernel
private theorem sBound220 : T220 < (S220+1)^2 := by decide +kernel
private theorem matches220 : (certs220.map Prod.fst) = cores (exps220.map Prod.fst) := by decide +kernel
private theorem T_eq_220 : divProd 220 = T220 := by decide +kernel
private theorem fact_220_checked : F220*T220 = factorial 220 := by
  change F220*T220 = factFrom 1 0 (200+20)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_220 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 220) : factorial 220/Q+1 ≠ y^2 := by
  rw [T_eq_220] at hd
  exact exclude exps220 certs220 fact_220_checked (by decide +kernel) (by decide +kernel)
    sBound220 matches220 check220 hQ hd
#print axioms exclude_220
private def F221 : Nat := 0xf4c5da6b26de9fe97dbfbb5cde91bfed675689a383a658850d0006bda95cec0e8c3bfc56c9c33ffd20d5ba774621544768a5ac63f2a25ee6e2b4d3ba459526f9a1867e1caa079259957cb05f09aef8c5890241a3ceebcfda5d692fcf0a6b09e02b1cb5f362eb2136e1e67b8b1a9234546c9f3cd2fed0b0995afb6484e081ebdba9c6066339670f076113f4f757476a09fdcb90800000000000000000000000000000000000000000000000000000
private def T221 : Nat := 48841
private def S221 : Nat := 221
private def exps221 : List (Nat × Nat) := [(13, 2), (17, 2)]
private def certs221 : List (Nat × Gap) := [(1,⟨rootFrom (F221*1) (4199731381 <<< 664) 16, 16, 109, 21, 143⟩), (17,⟨rootFrom (F221*17) (2164492011 <<< 667) 16, 63, 68, 164, 177⟩), (13,⟨rootFrom (F221*13) (3785586710 <<< 666) 16, 110, 221, 1, 2⟩), (221,⟨rootFrom (F221*221) (3902093465 <<< 668) 16, 167, 169, 84, 85⟩)]
private theorem check221 : (certs221.all fun (r,w) => w.check (F221*r) S221) = true := by decide +kernel
private theorem sBound221 : T221 < (S221+1)^2 := by decide +kernel
private theorem matches221 : (certs221.map Prod.fst) = cores (exps221.map Prod.fst) := by decide +kernel
private theorem T_eq_221 : divProd 221 = T221 := by decide +kernel
private theorem fact_221_checked : F221*T221 = factorial 221 := by
  change F221*T221 = factFrom 1 0 (200+21)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_221 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 221) : factorial 221/Q+1 ≠ y^2 := by
  rw [T_eq_221] at hd
  exact exclude exps221 certs221 fact_221_checked (by decide +kernel) (by decide +kernel)
    sBound221 matches221 check221 hQ hd
#print axioms exclude_221
private def F222 : Nat := 0x117b9334b21caed33a9127e3f440ab74c7b2e5ee127c051894a327aa42e2590fc1a8ff36ef1f7a6f58131a7a3bfba4b2adaf85a63bbff4dcfa4ab813d9123e2d12dfd17baf1e581e136c1ab445de9dae03e00ce21bd2e01ebc5663a73b3b09d9629ec2ab07c6717e59f97064c548ee5a60cc7ca81f537dfdc04a5c4057511b20d461cf21c1961c37ad992289a3de6e1ed4d14700000000000000000000000000000000000000000000000000000
private def T222 : Nat := 2428912656
private def S222 : Nat := 49284
private def exps222 : List (Nat × Nat) := [(2, 4), (3, 4), (37, 4)]
private def certs222 : List (Nat × Gap) := [(1,⟨rootFrom (F222*1) (2244782730 <<< 661) 16, 17699, 41478, 4253, 9967⟩), (37,⟨rootFrom (F222*37) (3413620069 <<< 663) 16, 36899, 46406, 5360, 6741⟩), (3,⟨rootFrom (F222*3) (3888077739 <<< 661) 16, 1678, 2561, 30757, 46942⟩), (111,⟨rootFrom (F222*111) (2956281699 <<< 664) 16, 6570, 22721, 14231, 49215⟩), (2,⟨rootFrom (F222*2) (3174602181 <<< 661) 16, 31881, 40859, 10685, 13694⟩), (74,⟨rootFrom (F222*74) (2413793899 <<< 664) 16, 35538, 38495, 19085, 20673⟩), (6,⟨rootFrom (F222*6) (2749286135 <<< 662) 16, 1090, 46173, 147, 6227⟩), (222,⟨rootFrom (F222*222) (4180813672 <<< 664) 16, 46189, 47374, 33755, 34621⟩)]
private theorem check222 : (certs222.all fun (r,w) => w.check (F222*r) S222) = true := by decide +kernel
private theorem sBound222 : T222 < (S222+1)^2 := by decide +kernel
private theorem matches222 : (certs222.map Prod.fst) = cores (exps222.map Prod.fst) := by decide +kernel
private theorem T_eq_222 : divProd 222 = T222 := by decide +kernel
private theorem fact_222_checked : F222*T222 = factorial 222 := by
  change F222*T222 = factFrom 1 0 (200+22)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_222 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 222) : factorial 222/Q+1 ≠ y^2 := by
  rw [T_eq_222] at hd
  exact exclude exps222 certs222 fact_222_checked (by decide +kernel) (by decide +kernel)
    sBound222 matches222 check222 hQ hd
#print axioms exclude_222
private def F223 : Nat := 0x9e30d0769c51720c88bfb774b5e5596be3cd20bc0c9aa93ddb99585140ac1920cec98b14959322aa2261805d08210d87b5ed23c5aa6b27668bd9da10704edfbdb225ac639cc7548137d53abfc94d0b356911a70e7f500b0626c6ed1dc87ab6347e9f0131a493c140ce28df17e5b672ee438cba3598ba446511bd457500803347321b2a0722213811d96f575a960941bd6b56441cdf07000000000000000000000000000000000000000000000000000000
private def T223 : Nat := 223
private def S223 : Nat := 14
private def exps223 : List (Nat × Nat) := [(223, 1)]
private def certs223 : List (Nat × Gap) := [(1,⟨rootFrom (F223*1) (3376216798 <<< 676) 16, 7, 8, 8, 9⟩), (223,⟨rootFrom (F223*223) (3151104277 <<< 680) 16, 5, 13, 2, 5⟩)]
private theorem check223 : (certs223.all fun (r,w) => w.check (F223*r) S223) = true := by decide +kernel
private theorem sBound223 : T223 < (S223+1)^2 := by decide +kernel
private theorem matches223 : (certs223.map Prod.fst) = cores (exps223.map Prod.fst) := by decide +kernel
private theorem T_eq_223 : divProd 223 = T223 := by decide +kernel
private theorem fact_223_checked : F223*T223 = factorial 223 := by
  change F223*T223 = factFrom 1 0 (200+23)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_223 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 223) : factorial 223/Q+1 ≠ y^2 := by
  rw [T_eq_223] at hd
  exact exclude exps223 certs223 fact_223_checked (by decide +kernel) (by decide +kernel)
    sBound223 matches223 check223 hQ hd
#print axioms exclude_223
private def F224 : Nat := 0x10ca95bd3b8fb47e2b7c7581335ed2660523fc1a3c77b01d98ac4006accca4ac114220f3171ca419accc47b04ff23486013ef6225addd8a65edf4cbf49edf5d7e8bf883ce630c9dd5ed58c59ff386ab71e8321601cde0b9e7fe3a47e6aab581c9a3e1db4efe9e8ad1672578ffe6da12e63048101ed4513a4ace7b09cd0f8c94328b3b18a1a130830cef5236cd9a7b1ae2512fb3649f800000000000000000000000000000000000000000000000
private def T224 : Nat := 126324651851776
private def S224 : Nat := 11239424
private def exps224 : List (Nat × Nat) := [(2, 30), (7, 6)]
private def certs224 : List (Nat × Gap) := [(1,⟨rootFrom (F224*1) (2199949173 <<< 661) 16, 2246897, 4495045, 3514930, 7031817⟩), (7,⟨rootFrom (F224*7) (2910259204 <<< 662) 16, 658307, 2594318, 2504189, 9868743⟩), (2,⟨rootFrom (F224*2) (3111197956 <<< 661) 16, 7775521, 9121093, 6854499, 8040686⟩), (14,⟨rootFrom (F224*14) (4115728036 <<< 662) 16, 6170302, 8762477, 2826405, 4013792⟩)]
private theorem check224 : (certs224.all fun (r,w) => w.check (F224*r) S224) = true := by decide +kernel
private theorem sBound224 : T224 < (S224+1)^2 := by decide +kernel
private theorem matches224 : (certs224.map Prod.fst) = cores (exps224.map Prod.fst) := by decide +kernel
private theorem T_eq_224 : divProd 224 = T224 := by decide +kernel
private theorem fact_224_checked : F224*T224 = factorial 224 := by
  change F224*T224 = factFrom 1 0 (200+24)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_224 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 224) : factorial 224/Q+1 ≠ y^2 := by
  rw [T_eq_224] at hd
  exact exclude exps224 certs224 fact_224_checked (by decide +kernel) (by decide +kernel)
    sBound224 matches224 check224 hQ hd
#print axioms exclude_224
private def F225 : Nat := 0xbd6ec4574604075f61d8f41e1910b8e4fee61e16d161b8e44276a1ffa4ebec76ce3128e7321468aa905762424ffc42415de10b13eb51ed85a5b3bc1a308a34560433d18ecd3c6c6de77ac773ef088d6b1b5ef3ab3fb86e81db0204f65bcac721508dd03e8c251ebee4c5871625c1fb763c848601930799a23a95eaf84052c832987e030ea273ef6aa85f2315303e513b418cdb820000000000000000000000000000000000000000000000000000000
private def T225 : Nat := 38443359375
private def S225 : Nat := 196069
private def exps225 : List (Nat × Nat) := [(3, 9), (5, 9)]
private def certs225 : List (Nat × Gap) := [(1,⟨rootFrom (F225*1) (3694599221 <<< 670) 16, 8339, 54824, 22477, 147773⟩), (5,⟨rootFrom (F225*5) (4130687504 <<< 671) 16, 6796, 156881, 3653, 84327⟩), (3,⟨rootFrom (F225*3) (3199616782 <<< 671) 16, 37133, 146476, 45748, 180459⟩), (15,⟨rootFrom (F225*15) (3577280313 <<< 672) 16, 134612, 173403, 87879, 113203⟩)]
private theorem check225 : (certs225.all fun (r,w) => w.check (F225*r) S225) = true := by decide +kernel
private theorem sBound225 : T225 < (S225+1)^2 := by decide +kernel
private theorem matches225 : (certs225.map Prod.fst) = cores (exps225.map Prod.fst) := by decide +kernel
private theorem T_eq_225 : divProd 225 = T225 := by decide +kernel
private theorem fact_225_checked : F225*T225 = factorial 225 := by
  change F225*T225 = factFrom 1 0 (200+25)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_225 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 225) : factorial 225/Q+1 ≠ y^2 := by
  rw [T_eq_225] at hd
  exact exclude exps225 certs225 fact_225_checked (by decide +kernel) (by decide +kernel)
    sBound225 matches225 check225 hQ hd
#print axioms exclude_225
private def F226 : Nat := 0x780a608d4e844781484a287da927ac74c857ce46c967280ae3257f73d4717f254250c70fca342c0043a03a3c0c09e6753b82f7410bbe1aef815ff60ce79181d5990049c04dce9571725d341c3650c3d1684db26248a0365b47bd08f883c5438fa02a93d488bb859e29ed8256ef374be3a74b188322fb576d9077e9ebea8be6fb7df5b1a0dc6b9ff126a1624839dbaebc5f05275165bbf3f0000000000000000000000000000000000000000000000000000000
private def T226 : Nat := 51076
private def S226 : Nat := 226
private def exps226 : List (Nat × Nat) := [(2, 2), (113, 2)]
private def certs226 : List (Nat × Gap) := [(1,⟨rootFrom (F226*1) (2941059707 <<< 684) 16, 99, 175, 43, 76⟩), (113,⟨rootFrom (F226*113) (3907986690 <<< 687) 16, 2, 11, 41, 225⟩), (2,⟨rootFrom (F226*2) (4159286524 <<< 684) 16, 33, 76, 76, 175⟩), (226,⟨rootFrom (F226*226) (2763363890 <<< 688) 16, 31, 32, 218, 225⟩)]
private theorem check226 : (certs226.all fun (r,w) => w.check (F226*r) S226) = true := by decide +kernel
private theorem sBound226 : T226 < (S226+1)^2 := by decide +kernel
private theorem matches226 : (certs226.map Prod.fst) = cores (exps226.map Prod.fst) := by decide +kernel
private theorem T_eq_226 : divProd 226 = T226 := by decide +kernel
private theorem fact_226_checked : F226*T226 = factorial 226 := by
  change F226*T226 = factFrom 1 0 (200+26)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_226 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 226) : factorial 226/Q+1 ≠ y^2 := by
  rw [T_eq_226] at hd
  exact exclude exps226 certs226 fact_226_checked (by decide +kernel) (by decide +kernel)
    sBound226 matches226 check226 hQ hd
#print axioms exclude_226
private def F227 : Nat := 0x5d8df667a0e54fca5ddaebb68f490f83b3f38e9f630f09511c2f4568c1ddc45b85c2fc63ea52d11ae4b46be2b451e73ff5b57dbb0daad4f611104dbee6a982f3fc121d7a83a3b4b03e656b90ccc4c9dcc00e2dba6121fcdcfbd4ef71ce92493b7b8faede6fe0458ed8253ec8c8c75481186da2c693cf6a8f3fcbb4ab00f7b0b09896efc3a24950d2ed5f5e9cd2379a1a86fe00388c0d8f8957c0000000000000000000000000000000000000000000000000000000
private def T227 : Nat := 227
private def S227 : Nat := 15
private def exps227 : List (Nat × Nat) := [(227, 1)]
private def certs227 : List (Nat × Gap) := [(1,⟨rootFrom (F227*1) (2596404272 <<< 692) 16, 13, 15, 7, 8⟩), (227,⟨rootFrom (F227*227) (2444923422 <<< 696) 16, 2, 7, 3, 10⟩)]
private theorem check227 : (certs227.all fun (r,w) => w.check (F227*r) S227) = true := by decide +kernel
private theorem sBound227 : T227 < (S227+1)^2 := by decide +kernel
private theorem matches227 : (certs227.map Prod.fst) = cores (exps227.map Prod.fst) := by decide +kernel
private theorem T_eq_227 : divProd 227 = T227 := by decide +kernel
private theorem fact_227_checked : F227*T227 = factorial 227 := by
  change F227*T227 = factFrom 1 0 (200+27)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_227 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 227) : factorial 227/Q+1 ≠ y^2 := by
  rw [T_eq_227] at hd
  exact exclude exps227 certs227 fact_227_checked (by decide +kernel) (by decide +kernel)
    sBound227 matches227 check227 hQ hd
#print axioms exclude_227
private def F228 : Nat := 0x940a00ac02d0cdb76b6e842f53f68eb63801abcc13085ae3c6f8278129106f3c49729ff0816d34be48977b983d8023b21029add975333a70ff083120e9685113ec407e0106cebb559d8627ef0227ab9e8f1bb05d986cdcd77b9c7d0ba637fc640f89e85499670120f39bed8d65bbdc9604206538c4115a545f94af09a4f1a2a43aae640b11f4c66bd383ccc72840595abb545ca125f4500000000000000000000000000000000000000000000000000000
private def T228 : Nat := 140478247931904
private def S228 : Nat := 11852352
private def exps228 : List (Nat × Nat) := [(2, 12), (3, 6), (19, 6)]
private def certs228 : List (Nat × Gap) := [(1,⟨rootFrom (F228*1) (3266089314 <<< 676) 16, 9891520, 10627089, 1547249, 1662308⟩), (19,⟨rootFrom (F228*19) (3559138315 <<< 678) 16, 2312486, 8121407, 1282651, 4504646⟩), (3,⟨rootFrom (F228*3) (2828516317 <<< 677) 16, 3300119, 11413788, 1333383, 4611637⟩), (57,⟨rootFrom (F228*57) (3082304197 <<< 679) 16, 5429953, 7056300, 6620308, 8603183⟩), (2,⟨rootFrom (F228*2) (2309473902 <<< 677) 16, 37597, 1550567, 285336, 11767763⟩), (38,⟨rootFrom (F228*38) (2516690838 <<< 679) 16, 4033967, 6152675, 7225724, 11020797⟩), (6,⟨rootFrom (F228*6) (4000126137 <<< 677) 16, 804823, 1974686, 4337880, 10643273⟩), (114,⟨rootFrom (F228*114) (2179518199 <<< 680) 16, 2582532, 5225819, 3358163, 6795328⟩)]
private theorem check228 : (certs228.all fun (r,w) => w.check (F228*r) S228) = true := by decide +kernel
private theorem sBound228 : T228 < (S228+1)^2 := by decide +kernel
private theorem matches228 : (certs228.map Prod.fst) = cores (exps228.map Prod.fst) := by decide +kernel
private theorem T_eq_228 : divProd 228 = T228 := by decide +kernel
private theorem fact_228_checked : F228*T228 = factorial 228 := by
  change F228*T228 = factFrom 1 0 (200+28)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_228 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 228) : factorial 228/Q+1 ≠ y^2 := by
  rw [T_eq_228] at hd
  exact exclude exps228 certs228 fact_228_checked (by decide +kernel) (by decide +kernel)
    sBound228 matches228 check228 hQ hd
#print axioms exclude_228
theorem band_219_229 {n Q y : Nat} (lo : 219 ≤ n) (hi : n < 229) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn219 : n=219
  · subst n; exact exclude_219 hQ hd
  by_cases hn220 : n=220
  · subst n; exact exclude_220 hQ hd
  by_cases hn221 : n=221
  · subst n; exact exclude_221 hQ hd
  by_cases hn222 : n=222
  · subst n; exact exclude_222 hQ hd
  by_cases hn223 : n=223
  · subst n; exact exclude_223 hQ hd
  by_cases hn224 : n=224
  · subst n; exact exclude_224 hQ hd
  by_cases hn225 : n=225
  · subst n; exact exclude_225 hQ hd
  by_cases hn226 : n=226
  · subst n; exact exclude_226 hQ hd
  by_cases hn227 : n=227
  · subst n; exact exclude_227 hQ hd
  by_cases hn228 : n=228
  · subst n; exact exclude_228 hQ hd
  omega
end KihelFarey
