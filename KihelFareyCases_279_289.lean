module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F279 : Nat := 0x231c214d675fd9bfef4f80fd44bb9fa98bcca87e6a1948414e1a906d34448b5527d5b8b12c56a504358ecca26d71af50937557ba1a614bb35dff3ee5e942e955f58f2bb9b9072eadc36407f25d24eff23d43958e65a482bed52d428fe72e3caa31551d70dd77a0834a19aa66f9401818ecf895d5202a82a0095631ce7139bde788d70544b8566f228efd9c2cb8f08cb34a1467c6a5ea55ab22d206588b43382d90836eecadfc214cca68c13aa0881824d7d4140461a8d68c41f901d780d8d7003c3ba14c2400000000000000000000000000000000000000000000000000000000000000000000
private def T279 : Nat := 21717639
private def S279 : Nat := 4660
private def exps279 : List (Nat × Nat) := [(3, 6), (31, 3)]
private def certs279 : List (Nat × Gap) := [(1,⟨rootFrom (F279*1) (3181153066 <<< 891) 16, 667, 1616, 1729, 4189⟩), (31,⟨rootFrom (F279*31) (2213988835 <<< 894) 16, 1998, 3637, 1063, 1935⟩), (3,⟨rootFrom (F279*3) (2754959369 <<< 892) 16, 505, 1561, 1021, 3156⟩), (93,⟨rootFrom (F279*93) (3834741148 <<< 894) 16, 1322, 1739, 2495, 3282⟩)]
private theorem check279 : (certs279.all fun (r,w) => w.check (F279*r) S279) = true := by decide +kernel
private theorem sBound279 : T279 < (S279+1)^2 := by decide +kernel
private theorem matches279 : (certs279.map Prod.fst) = cores (exps279.map Prod.fst) := by decide +kernel
private theorem T_eq_279 : divProd 279 = T279 := by decide +kernel
private theorem fact_279_checked : F279*T279 = factorial 279 := by
  change F279*T279 = factFrom 1 0 (200+79)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_279 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 279) : factorial 279/Q+1 ≠ y^2 := by
  rw [T_eq_279] at hd
  exact exclude exps279 certs279 fact_279_checked (by decide +kernel) (by decide +kernel)
    sBound279 matches279 check279 hQ hd
#print axioms exclude_279
private def F280 : Nat := 0x18457d6e323fef519f2b11076ffa227c8b12f47c556839c2afc902618ce341cd557c9e1cd1320b9a671140bbabaf7038c584f19b2672cf627fd367693b9f18a952ee4b79383995fc83a59bcfb5089e8561ee21f9e389905981bc7bb4ed50d6a683368fa33b3c8a1a0811db4ddbb24de10e9fe4c07d4e1c819a9c653372a96cd49784d3c6b07a490a591ff84399b907ec66ff9ea4be08c72a594990d0e2086a2ce94ec58dac8546323d50f9194544f69cd14b30006347ad9c81ed91f61ce3eecf91291fa000000000000000000000000000000000000000000000000000000000000000
private def T280 : Nat := 37780199833600000000
private def S280 : Nat := 6146560000
private def exps280 : List (Nat × Nat) := [(2, 24), (5, 8), (7, 8)]
private def certs280 : List (Nat × Gap) := [(1,⟨rootFrom (F280*1) (2644951374 <<< 875) 16, 3397787399, 3956607961, 4694343029, 5466402932⟩), (7,⟨rootFrom (F280*7) (3498941783 <<< 876) 16, 2394849154, 3832692911, 1956905569, 3131812327⟩), (5,⟨rootFrom (F280*5) (2957145535 <<< 876) 16, 118195741, 6102676757, 4788664, 247248067⟩), (35,⟨rootFrom (F280*35) (3911935838 <<< 877) 16, 914218866, 5442933313, 404622199, 2408976371⟩), (2,⟨rootFrom (F280*2) (3740526105 <<< 875) 16, 986487287, 2247947746, 2338554405, 5328956767⟩), (14,⟨rootFrom (F280*14) (2474125462 <<< 877) 16, 2301722723, 4028877763, 1219708188, 2134946641⟩), (10,⟨rootFrom (F280*10) (4182035321 <<< 876) 16, 4875344318, 5846228983, 405406187, 486139490⟩), (70,⟨rootFrom (F280*70) (2766156359 <<< 878) 16, 187518622, 5219852091, 111837467, 3113157668⟩)]
private theorem check280 : (certs280.all fun (r,w) => w.check (F280*r) S280) = true := by decide +kernel
private theorem sBound280 : T280 < (S280+1)^2 := by decide +kernel
private theorem matches280 : (certs280.map Prod.fst) = cores (exps280.map Prod.fst) := by decide +kernel
private theorem T_eq_280 : divProd 280 = T280 := by decide +kernel
private theorem fact_280_checked : F280*T280 = factorial 280 := by
  change F280*T280 = factFrom 1 0 (200+80)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_280 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 280) : factorial 280/Q+1 ≠ y^2 := by
  rw [T_eq_280] at hd
  exact exclude exps280 certs280 fact_280_checked (by decide +kernel) (by decide +kernel)
    sBound280 matches280 check280 hQ hd
#print axioms exclude_280
private def F281 : Nat := 0x31b5a78fe1c6ca821363065bb064c19e7e981ff31578474eb068cf82ca695e4b84b269667039994f2d2e7c12874fefef1cdb98f6b8bbc2fa110176e9798ace916a7f5d9a7855700d939f3709b548e6e49776127a39f7e6a798b8ed11c2f38715d8c3f8220826f07a3787ec17565add4d76b4c4678b7d3b2c787db44914597333000e833820a7d57d9a191c5d69ffc93d545408ffad4a5026dc273526e35d38d242b958e07617c332c68a66de54450607f572c1275e7d177e688561c287d1de00a459a6e8131b0563a000000000000000000000000000000000000000000000000000000000000000000000
private def T281 : Nat := 281
private def S281 : Nat := 16
private def exps281 : List (Nat × Nat) := [(281, 1)]
private def certs281 : List (Nat × Gap) := [(1,⟨rootFrom (F281*1) (3785209804 <<< 907) 16, 1, 15, 1, 14⟩), (281,⟨rootFrom (F281*281) (3965729917 <<< 911) 16, 8, 13, 5, 8⟩)]
private theorem check281 : (certs281.all fun (r,w) => w.check (F281*r) S281) = true := by decide +kernel
private theorem sBound281 : T281 < (S281+1)^2 := by decide +kernel
private theorem matches281 : (certs281.map Prod.fst) = cores (exps281.map Prod.fst) := by decide +kernel
private theorem T_eq_281 : divProd 281 = T281 := by decide +kernel
private theorem fact_281_checked : F281*T281 = factorial 281 := by
  change F281*T281 = factFrom 1 0 (200+81)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_281 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 281) : factorial 281/Q+1 ≠ y^2 := by
  rw [T_eq_281] at hd
  exact exclude exps281 certs281 fact_281_checked (by decide +kernel) (by decide +kernel)
    sBound281 matches281 check281 hQ hd
#print axioms exclude_281
private def F282 : Nat := 0x28d2110765ff6b6213c6d46011648570451e32efdf2fba47346da6c81bd9e9121b2d8db5e09fffe73e5a422176e8695c3613c0e7cf21c92bdc632ea20410acdf424ffc6dd5f5359a262504126a30aca222da52b1b0b02f4d7413c160c412bef1af640420259627c73a01edd2e82cc2bcbcb7863beba0e7696ac33491687a23eb1c004a8e8cddc39ab13c7e1d5625b25e6ae53af1e5ee917b5f19a1c7823d5d1d3dde0f35bf4d0e6ce2180186bcce8d76c39a7549ffe71f13a6a95db38232433b38459bdd71270400000000000000000000000000000000000000000000000000000000000000000000
private def T282 : Nat := 6324066576
private def S282 : Nat := 79524
private def exps282 : List (Nat × Nat) := [(2, 4), (3, 4), (47, 4)]
private def certs282 : List (Nat × Gap) := [(1,⟨rootFrom (F282*1) (3430120832 <<< 899) 16, 38815, 41117, 73128, 77465⟩), (47,⟨rootFrom (F282*47) (2939465458 <<< 902) 16, 58534, 73583, 12221, 15363⟩), (3,⟨rootFrom (F282*3) (2970571779 <<< 900) 16, 1189, 30811, 2909, 75382⟩), (141,⟨rootFrom (F282*141) (2545651760 <<< 903) 16, 50733, 50870, 31847, 31933⟩), (2,⟨rootFrom (F282*2) (2425461701 <<< 900) 16, 7004, 22697, 17961, 58204⟩), (94,⟨rootFrom (F282*94) (4157031917 <<< 902) 16, 4851, 21445, 15556, 68769⟩), (6,⟨rootFrom (F282*6) (4201022897 <<< 900) 16, 15938, 62795, 13723, 54068⟩), (282,⟨rootFrom (F282*282) (3600095244 <<< 903) 16, 67002, 67331, 46433, 46661⟩)]
private theorem check282 : (certs282.all fun (r,w) => w.check (F282*r) S282) = true := by decide +kernel
private theorem sBound282 : T282 < (S282+1)^2 := by decide +kernel
private theorem matches282 : (certs282.map Prod.fst) = cores (exps282.map Prod.fst) := by decide +kernel
private theorem T_eq_282 : divProd 282 = T282 := by decide +kernel
private theorem fact_282_checked : F282*T282 = factorial 282 := by
  change F282*T282 = factFrom 1 0 (200+82)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_282 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 282) : factorial 282/Q+1 ≠ y^2 := by
  rw [T_eq_282] at hd
  exact exclude exps282 certs282 fact_282_checked (by decide +kernel) (by decide +kernel)
    sBound282 matches282 check282 hQ hd
#print axioms exclude_282
private def F283 : Nat := 0x3c1b0f2cff14a7982b84fa0e1956b404ae3ddc91a1f3c0e86b599af8bad24b9dfbe0e16576ae0519363776d13f506db2f4ba9e0241fa378ef153ef51e9901028dfef24a3e883fe4eca80c142630cb7fe620b29f37ddb790aa1af89d63be30954306b6424d62f654126e8ff3d6fd03a19cc0a2e82db2f59ee9368ae5f64f4f044a88f8c357bac2f29b0b560c60b4ce1c981d8e42975fe1cce1cae004a976615d66be1b030d78a576b830414c5cf90bd7cdb8dd300a445ecca3e4d56e680cd881872b8ceca1829ea1227d44000000000000000000000000000000000000000000000000000000000000000000000
private def T283 : Nat := 283
private def S283 : Nat := 16
private def exps283 : List (Nat × Nat) := [(283, 1)]
private def certs283 : List (Nat × Gap) := [(1,⟨rootFrom (F283*1) (4162245622 <<< 915) 16, 5, 7, 8, 11⟩), (283,⟨rootFrom (F283*283) (2188119037 <<< 920) 16, 11, 16, 9, 13⟩)]
private theorem check283 : (certs283.all fun (r,w) => w.check (F283*r) S283) = true := by decide +kernel
private theorem sBound283 : T283 < (S283+1)^2 := by decide +kernel
private theorem matches283 : (certs283.map Prod.fst) = cores (exps283.map Prod.fst) := by decide +kernel
private theorem T_eq_283 : divProd 283 = T283 := by decide +kernel
private theorem fact_283_checked : F283*T283 = factorial 283 := by
  change F283*T283 = factFrom 1 0 (200+83)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_283 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 283) : factorial 283/Q+1 ≠ y^2 := by
  rw [T_eq_283] at hd
  exact exclude exps283 certs283 fact_283_checked (by decide +kernel) (by decide +kernel)
    sBound283 matches283 check283 hQ hd
#print axioms exclude_283
private def F284 : Nat := 0x35fd2fe90a17bb8f704511283d5b08620d66d88197eba7d7b972f7fab03d538330f5df54b046fe8950be6383bc598294746dbb9559e2bbef27afcad40334df225409d81680eb90fd97fbcd88f97228d986bc7b339576116a30d82d66649d6a094c595a4ee50de12bd8666ff48e7bc2a2d39cdffd48b6b1facf7744849c4b95716b7ab16f5e1311d5b7a91097138b98afb81fe7ceb4d70c8486701cb3557641a00c662b6360c2f42dfd8772fec51b6084770117b8aab68e8292dd4fd598d165e1a72fd3cc2078871743ec00000000000000000000000000000000000000000000000000000000000000000000
private def T284 : Nat := 22906304
private def S284 : Nat := 4786
private def exps284 : List (Nat × Nat) := [(2, 6), (71, 3)]
private def certs284 : List (Nat × Gap) := [(1,⟨rootFrom (F284*1) (3944777982 <<< 911) 16, 970, 2321, 1441, 3448⟩), (71,⟨rootFrom (F284*71) (4154911262 <<< 914) 16, 3211, 4748, 750, 1109⟩), (2,⟨rootFrom (F284*2) (2789379262 <<< 912) 16, 1499, 3299, 1250, 2751⟩), (142,⟨rootFrom (F284*142) (2937965929 <<< 915) 16, 223, 3864, 55, 953⟩)]
private theorem check284 : (certs284.all fun (r,w) => w.check (F284*r) S284) = true := by decide +kernel
private theorem sBound284 : T284 < (S284+1)^2 := by decide +kernel
private theorem matches284 : (certs284.map Prod.fst) = cores (exps284.map Prod.fst) := by decide +kernel
private theorem T_eq_284 : divProd 284 = T284 := by decide +kernel
private theorem fact_284_checked : F284*T284 = factorial 284 := by
  change F284*T284 = factFrom 1 0 (200+84)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_284 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 284) : factorial 284/Q+1 ≠ y^2 := by
  rw [T_eq_284] at hd
  exact exclude exps284 certs284 fact_284_checked (by decide +kernel) (by decide +kernel)
    sBound284 matches284 check284 hQ hd
#print axioms exclude_284
private def F285 : Nat := 0x356c35fa425e324e535b6cfeb871a6ffe13063578fbd70c9e9f9cb38e45096303736c443ec12ebd326605e3fa4a4c9a928b0abec44dc1fe60354c4e5be61af3a4520f7c12158088fa19b45d15e5e621875bd282287d844945560bf6342f71c1ce6d919aa8a19fdb96b8810ec55b0fc9902665b2f31a254ccd5790c55dfc8c702b7adebefd339387b12a01fd5f126c71c4b3c63e1b973865a90e2e0a2096395539ee0fb74c97ff6e3f7a2ad1915be16fe6b0b7c85dd9a4f63a26c43ebc13d73849f19c05ec23ee58da90000000000000000000000000000000000000000000000000000000000000000000000
private def T285 : Nat := 6597500625
private def S285 : Nat := 81225
private def exps285 : List (Nat × Nat) := [(3, 4), (5, 4), (19, 4)]
private def certs285 : List (Nat × Gap) := [(1,⟨rootFrom (F285*1) (3924034216 <<< 911) 16, 5701, 80314, 2269, 31965⟩), (19,⟨rootFrom (F285*19) (4276117149 <<< 913) 16, 15382, 19291, 49719, 62354⟩), (5,⟨rootFrom (F285*5) (2193601813 <<< 913) 16, 17928, 39971, 23387, 52142⟩), (95,⟨rootFrom (F285*95) (2390422157 <<< 915) 16, 12827, 14396, 70152, 78733⟩), (3,⟨rootFrom (F285*3) (3398313316 <<< 912) 16, 299, 834, 28984, 80845⟩), (57,⟨rootFrom (F285*57) (3703226081 <<< 914) 16, 45667, 52732, 31815, 36737⟩), (15,⟨rootFrom (F285*15) (3799429792 <<< 913) 16, 9673, 31051, 18770, 60253⟩), (285,⟨rootFrom (F285*285) (4140332626 <<< 915) 16, 64732, 81225, 6421, 8057⟩)]
private theorem check285 : (certs285.all fun (r,w) => w.check (F285*r) S285) = true := by decide +kernel
private theorem sBound285 : T285 < (S285+1)^2 := by decide +kernel
private theorem matches285 : (certs285.map Prod.fst) = cores (exps285.map Prod.fst) := by decide +kernel
private theorem T_eq_285 : divProd 285 = T285 := by decide +kernel
private theorem fact_285_checked : F285*T285 = factorial 285 := by
  change F285*T285 = factFrom 1 0 (200+85)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_285 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 285) : factorial 285/Q+1 ≠ y^2 := by
  rw [T_eq_285] at hd
  exact exclude exps285 certs285 fact_285_checked (by decide +kernel) (by decide +kernel)
    sBound285 matches285 check285 hQ hd
#print axioms exclude_285
private def F286 : Nat := 0x3ada51b47947149ccd40ea6db4959bb435ce88276525476e7b5d292cd1473dc9c02bfd6b796d311b8aa4c3563565fd1599cce41f73fdb8b0fd5d7a2f85e6bececbc41dd9ec2ae83a0f3cda08f345b3224e4ee510eabe3396fe636addfe75f8117d64bf14894a85c3325568c5441da552fcf4f1e3a823ca5485a62225ba8b6a2e559366168f7fe5da4504d60f11cd3d1280e24e6eb892e6abdfcb0038c409ebdf57f45999b0c37669f04b0cddd8661902c4d3535d423f83c923b21aa96a0ea4e39939d6aa68ec6bafc21ae000000000000000000000000000000000000000000000000000000000000000000000
private def T286 : Nat := 6690585616
private def S286 : Nat := 81796
private def exps286 : List (Nat × Nat) := [(2, 4), (11, 4), (13, 4)]
private def certs286 : List (Nat × Gap) := [(1,⟨rootFrom (F286*1) (4118636588 <<< 915) 16, 55843, 73913, 21920, 29013⟩), (13,⟨rootFrom (F286*13) (3712488851 <<< 917) 16, 56999, 75458, 8961, 11863⟩), (11,⟨rootFrom (F286*11) (3414993053 <<< 917) 16, 2246, 22083, 8001, 78667⟩), (143,⟨rootFrom (F286*143) (3078233139 <<< 919) 16, 7071, 18226, 28819, 74283⟩), (2,⟨rootFrom (F286*2) (2912315861 <<< 916) 16, 8684, 51027, 12643, 74290⟩), (26,⟨rootFrom (F286*26) (2625126042 <<< 918) 16, 68345, 71823, 40107, 42148⟩), (22,⟨rootFrom (F286*22) (2414764745 <<< 918) 16, 9100, 54183, 7747, 46127⟩), (286,⟨rootFrom (F286*286) (2176639527 <<< 920) 16, 51310, 53041, 63641, 65788⟩)]
private theorem check286 : (certs286.all fun (r,w) => w.check (F286*r) S286) = true := by decide +kernel
private theorem sBound286 : T286 < (S286+1)^2 := by decide +kernel
private theorem matches286 : (certs286.map Prod.fst) = cores (exps286.map Prod.fst) := by decide +kernel
private theorem T_eq_286 : divProd 286 = T286 := by decide +kernel
private theorem fact_286_checked : F286*T286 = factorial 286 := by
  change F286*T286 = factFrom 1 0 (200+86)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_286 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 286) : factorial 286/Q+1 ≠ y^2 := by
  rw [T_eq_286] at hd
  exact exclude exps286 certs286 fact_286_checked (by decide +kernel) (by decide +kernel)
    sBound286 matches286 check286 hQ hd
#print axioms exclude_286
private def F287 : Nat := 0x51c6d546601c31ce4ccdfa48c4854ec3af72a2cd8edafde4840cf762c0d8b9a53012e2e038d865673efc805e0d7cf99e590fdc141a3e17a11a7ee8101753ff2c2a056bc9a39164ad5548eba7d8e9bd2a1f5b9787138d1f8ae31d59c77f95c39565074af81b6934d3751a698004dbfb48dad9d1731571fcd277a531c25b239b5a3a293109630b5d0b497f1c08b9916db8cb79ec4301a5cce731c4236db55994fd41e593c90f7b13f29e023e958d1a1e5a87f7235ffa0c90d242f4cc324e7204c6085b67edabb8616a50b32ba6120000000000000000000000000000000000000000000000000000000000000000000000
private def T287 : Nat := 82369
private def S287 : Nat := 287
private def exps287 : List (Nat × Nat) := [(7, 2), (41, 2)]
private def certs287 : List (Nat × Gap) := [(1,⟨rootFrom (F287*1) (2427474338 <<< 928) 16, 178, 241, 65, 88⟩), (41,⟨rootFrom (F287*41) (3885854943 <<< 930) 16, 17, 29, 163, 278⟩), (7,⟨rootFrom (F287*7) (3211246706 <<< 929) 16, 61, 116, 132, 251⟩), (287,⟨rootFrom (F287*287) (2570251452 <<< 932) 16, 208, 263, 87, 110⟩)]
private theorem check287 : (certs287.all fun (r,w) => w.check (F287*r) S287) = true := by decide +kernel
private theorem sBound287 : T287 < (S287+1)^2 := by decide +kernel
private theorem matches287 : (certs287.map Prod.fst) = cores (exps287.map Prod.fst) := by decide +kernel
private theorem T_eq_287 : divProd 287 = T287 := by decide +kernel
private theorem fact_287_checked : F287*T287 = factorial 287 := by
  change F287*T287 = factFrom 1 0 (200+87)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_287 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 287) : factorial 287/Q+1 ≠ y^2 := by
  rw [T_eq_287] at hd
  exact exclude exps287 certs287 fact_287_checked (by decide +kernel) (by decide +kernel)
    sBound287 matches287 check287 hQ hd
#print axioms exclude_287
private def F288 : Nat := 0x280ef1049d129fae97ac47c635b184e51982e5224520999238ffed7cd6ae1b1969fcaac6186d073a98e2a96c0c1eee809e3c49047c644e49fdea9013586944760f654bcf1b4a3168f0c1849bf313da8b41cec682e259e5d7d568f91d4163c2401ee1fcd379ff6328870a6b6142fd172af53913c38efbd90723bea30698256d1a95d2b355b55dfc323286df90073bf1f76a3c94ce5abac004f3d1baa20f756e5d06cb6759c9e3c39c8b471c212e4f254706191196fa00c50cef0e32552190e623735836302e2873b14b57e312000000000000000000000000000000000000000000000000000000000000
private def T288 : Nat := 13631146639813244878848
private def S288 : Nat := 116752501642
private def exps288 : List (Nat × Nat) := [(2, 45), (3, 18)]
private def certs288 : List (Nat × Gap) := [(1,⟨rootFrom (F288*1) (3397946094 <<< 903) 16, 12008380391, 20952197788, 56440357388, 98477021273⟩), (3,⟨rootFrom (F288*3) (2942707638 <<< 904) 16, 54200061919, 87769084094, 53213896603, 86172133399⟩), (2,⟨rootFrom (F288*2) (2402710725 <<< 904) 16, 58107122698, 71240203013, 60520429007, 74198952705⟩), (6,⟨rootFrom (F288*6) (4161617052 <<< 904) 16, 70595830420, 72759733461, 108444464841, 111768504035⟩)]
private theorem check288 : (certs288.all fun (r,w) => w.check (F288*r) S288) = true := by decide +kernel
private theorem sBound288 : T288 < (S288+1)^2 := by decide +kernel
private theorem matches288 : (certs288.map Prod.fst) = cores (exps288.map Prod.fst) := by decide +kernel
private theorem T_eq_288 : divProd 288 = T288 := by decide +kernel
private theorem fact_288_checked : F288*T288 = factorial 288 := by
  change F288*T288 = factFrom 1 0 (200+88)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_288 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 288) : factorial 288/Q+1 ≠ y^2 := by
  rw [T_eq_288] at hd
  exact exclude exps288 certs288 fact_288_checked (by decide +kernel) (by decide +kernel)
    sBound288 matches288 check288 hQ hd
#print axioms exclude_288
theorem band_279_289 {n Q y : Nat} (lo : 279 ≤ n) (hi : n < 289) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn279 : n=279
  · subst n; exact exclude_279 hQ hd
  by_cases hn280 : n=280
  · subst n; exact exclude_280 hQ hd
  by_cases hn281 : n=281
  · subst n; exact exclude_281 hQ hd
  by_cases hn282 : n=282
  · subst n; exact exclude_282 hQ hd
  by_cases hn283 : n=283
  · subst n; exact exclude_283 hQ hd
  by_cases hn284 : n=284
  · subst n; exact exclude_284 hQ hd
  by_cases hn285 : n=285
  · subst n; exact exclude_285 hQ hd
  by_cases hn286 : n=286
  · subst n; exact exclude_286 hQ hd
  by_cases hn287 : n=287
  · subst n; exact exclude_287 hQ hd
  by_cases hn288 : n=288
  · subst n; exact exclude_288 hQ hd
  omega
end KihelFarey
