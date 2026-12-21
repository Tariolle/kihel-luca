module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F249 : Nat := 0x1252e2210aa4c5a82fe10a6c2a0e74e2c57fd35e7dc005a78ba7d62aae24405fdd0879655ae61f995d27eba36ba7630b9342f1588a493576440b42ad0a45396308b3796ff692e6cc110bbfdc136fbe1cd5e8a1a48eea07de0289de61f034ad3ba7235e0043c55a39f77302c929178f37ca030b502e8998eb4f6b2e7644f2d2470d018c90c597016da5cb5e5791f99b9b73bf78cba7a0b669b73f3ab2d417633e07e201cb3ebd2d6377f4d038000000000000000000000000000000000000000000000000000000000000
private def T249 : Nat := 62001
private def S249 : Nat := 249
private def exps249 : List (Nat × Nat) := [(3, 2), (83, 2)]
private def certs249 : List (Nat × Gap) := [(1,⟨rootFrom (F249*1) (2298143836 <<< 775) 16, 46, 137, 45, 134⟩), (83,⟨rootFrom (F249*83) (2617135847 <<< 778) 16, 111, 173, 77, 120⟩), (3,⟨rootFrom (F249*3) (3980501887 <<< 775) 16, 18, 245, 5, 68⟩), (249,⟨rootFrom (F249*249) (2266506128 <<< 779) 16, 103, 137, 100, 133⟩)]
private theorem check249 : (certs249.all fun (r,w) => w.check (F249*r) S249) = true := by decide +kernel
private theorem sBound249 : T249 < (S249+1)^2 := by decide +kernel
private theorem matches249 : (certs249.map Prod.fst) = cores (exps249.map Prod.fst) := by decide +kernel
private theorem T_eq_249 : divProd 249 = T249 := by decide +kernel
private theorem fact_249_checked : F249*T249 = factorial 249 := by
  change F249*T249 = factFrom 1 0 (200+49)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_249 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 249) : factorial 249/Q+1 ≠ y^2 := by
  rw [T_eq_249] at hd
  exact exclude exps249 certs249 fact_249_checked (by decide +kernel) (by decide +kernel)
    sBound249 matches249 check249 hQ hd
#print axioms exclude_249
private def F250 : Nat := 0x129d1d188828eecae2402451cadca93bbad534ac962693ea126ffb952d4ff9da5ea31c6a26351dd878c40d87d970a64d381be9fa56908a56b91cc51829e0f0df7dfd92cc7bd2228ba0b743a9c9199134a9fb3e20906eee093266854100e338b84bdb584e9604e4a895521ae3a1596ad251cbd3269287376033e70a7f25ae626639dc493580bed002553b26cbb438bb2990bb570abdb073f61d8cf3287957d6b708e6029c7162f65bbbce0b000000000000000000000000000000000000000000000000000000000000
private def T250 : Nat := 3906250000
private def S250 : Nat := 62500
private def exps250 : List (Nat × Nat) := [(2, 4), (5, 12)]
private def certs250 : List (Nat × Gap) := [(1,⟨rootFrom (F250*1) (2316255820 <<< 771) 16, 16309, 22308, 37188, 50867⟩), (5,⟨rootFrom (F250*5) (2589652733 <<< 772) 16, 17682, 47251, 7561, 20205⟩), (2,⟨rootFrom (F250*2) (3275680394 <<< 771) 16, 18946, 43893, 19167, 44405⟩), (10,⟨rootFrom (F250*10) (3662322017 <<< 772) 16, 3601, 3936, 54058, 59087⟩)]
private theorem check250 : (certs250.all fun (r,w) => w.check (F250*r) S250) = true := by decide +kernel
private theorem sBound250 : T250 < (S250+1)^2 := by decide +kernel
private theorem matches250 : (certs250.map Prod.fst) = cores (exps250.map Prod.fst) := by decide +kernel
private theorem T_eq_250 : divProd 250 = T250 := by decide +kernel
private theorem fact_250_checked : F250*T250 = factorial 250 := by
  change F250*T250 = factFrom 1 0 (200+50)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_250 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 250) : factorial 250/Q+1 ≠ y^2 := by
  rw [T_eq_250] at hd
  exact exclude exps250 certs250 fact_250_checked (by decide +kernel) (by decide +kernel)
    sBound250 matches250 check250 hQ hd
#print axioms exclude_250
private def F251 : Nat := 0x10edd87ac1487b9881852e89aefef4f72da603731f45d58ede4bdd3edcc0e0302fa38d78c609f84b844411fc3a878fa2e505ed26214fa681b9c5e92c3acb6d129c913d333103f1e952ad546610ea5dfe05d87936849b02b5fba573b87cede1347f1fee1576a8d6e0aa9d0323cf310c13c7bcb0034c90f10359d8d44f13a5d8d1e1699673b5ef99d9672ab1392fb8607c7dc31ee79b9c5c25a85d1583bd046010e2853504be5e94130522c660a5f7b0000000000000000000000000000000000000000000000000000000000000
private def T251 : Nat := 251
private def S251 : Nat := 15
private def exps251 : List (Nat × Nat) := [(251, 1)]
private def certs251 : List (Nat × Gap) := [(1,⟨rootFrom (F251*1) (2208953686 <<< 787) 16, 2, 3, 9, 13⟩), (251,⟨rootFrom (F251*251) (2187275500 <<< 791) 16, 4, 5, 9, 11⟩)]
private theorem check251 : (certs251.all fun (r,w) => w.check (F251*r) S251) = true := by decide +kernel
private theorem sBound251 : T251 < (S251+1)^2 := by decide +kernel
private theorem matches251 : (certs251.map Prod.fst) = cores (exps251.map Prod.fst) := by decide +kernel
private theorem T_eq_251 : divProd 251 = T251 := by decide +kernel
private theorem fact_251_checked : F251*T251 = factorial 251 := by
  change F251*T251 = factFrom 1 0 (200+51)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_251 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 251) : factorial 251/Q+1 ≠ y^2 := by
  rw [T_eq_251] at hd
  exact exclude exps251 certs251 fact_251_checked (by decide +kernel) (by decide +kernel)
    sBound251 matches251 check251 hQ hd
#print axioms exclude_251
private def F252 : Nat := 0x12d3ba89cab374e34811403c95a9c7625b8217d3400a43c608529e916789d2da01453901840581ffc6166c4a0e8fdffc81aa8820bcdf5fb41240ce887136cd05fad7fca936e98066489ccecbf0af62eeb619842407ef03fecd8951bc35dfe72185a2e529dbc56437dd880cfdb861d509fa581fe7ddec71f9ba2f89eb8e3decf8bdaeaeed82a3fd224d6c021da6360509bc92f942ad0a51331ae4af27da30464c8b80d56a5873edf0f99000000000000000000000000000000000000000000000000000000000
private def T252 : Nat := 4098310578334288576512
private def S252 : Nat := 64018048848
private def exps252 : List (Nat × Nat) := [(2, 18), (3, 18), (7, 9)]
private def certs252 : List (Nat × Gap) := [(1,⟨rootFrom (F252*1) (2329491802 <<< 759) 16, 36268039713, 44692838558, 30471364934, 37549638867⟩), (7,⟨rootFrom (F252*7) (3081627995 <<< 760) 16, 10616724757, 38730915237, 11832326803, 43165557830⟩), (3,⟨rootFrom (F252*3) (4034798157 <<< 759) 16, 12218792665, 37815522873, 12227074822, 37841155037⟩), (21,⟨rootFrom (F252*21) (2668768129 <<< 761) 16, 3633767866, 63644158047, 393718477, 6895839773⟩), (2,⟨rootFrom (F252*2) (3294398900 <<< 759) 16, 6760421539, 48982827797, 6183745767, 44804506982⟩), (14,⟨rootFrom (F252*14) (2179040052 <<< 761) 16, 48687109736, 58705531265, 11076284881, 13355469074⟩), (6,⟨rootFrom (F252*6) (2853033138 <<< 760) 16, 15054880089, 21978141823, 35504701723, 51832187652⟩), (42,⟨rootFrom (F252*42) (3774208082 <<< 761) 16, 11804045954, 21172348649, 31129025145, 55834632976⟩)]
private theorem check252 : (certs252.all fun (r,w) => w.check (F252*r) S252) = true := by decide +kernel
private theorem sBound252 : T252 < (S252+1)^2 := by decide +kernel
private theorem matches252 : (certs252.map Prod.fst) = cores (exps252.map Prod.fst) := by decide +kernel
private theorem T_eq_252 : divProd 252 = T252 := by decide +kernel
private theorem fact_252_checked : F252*T252 = factorial 252 := by
  change F252*T252 = factFrom 1 0 (200+52)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_252 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 252) : factorial 252/Q+1 ≠ y^2 := by
  rw [T_eq_252] at hd
  exact exclude exps252 certs252 fact_252_checked (by decide +kernel) (by decide +kernel)
    sBound252 matches252 check252 hQ hd
#print axioms exclude_252
private def F253 : Nat := 0x108867aa591f671f2a60c0902b1afb37462d461eb447a97e01a98d0c1423c2a7f9a77cbccae3c2a022ecc906d8b784bb9675fe41145b867386f557764703e9df17cbc0a721afb1cc6a3e6d40d4c9d070c1c196a0f513252947dbdf319fd2bf1c947f3ae6012db5a47b9dab4db4d2fb6e5239548e9af2abe0b20955ca40e53cde0b0386fe60b687c0079d179ad604ad883fd087a6d5bd3cd60a827e8353a4ebcb2d6871e56844ef0f18bb258f6df8dcc0000000000000000000000000000000000000000000000000000000000000
private def T253 : Nat := 64009
private def S253 : Nat := 253
private def exps253 : List (Nat × Nat) := [(11, 2), (23, 2)]
private def certs253 : List (Nat × Gap) := [(1,⟨rootFrom (F253*1) (2182948541 <<< 791) 16, 204, 205, 205, 206⟩), (23,⟨rootFrom (F253*23) (2617263357 <<< 793) 16, 83, 231, 23, 64⟩), (11,⟨rootFrom (F253*11) (3620010623 <<< 792) 16, 61, 181, 30, 89⟩), (253,⟨rootFrom (F253*253) (2170120133 <<< 795) 16, 58, 95, 127, 208⟩)]
private theorem check253 : (certs253.all fun (r,w) => w.check (F253*r) S253) = true := by decide +kernel
private theorem sBound253 : T253 < (S253+1)^2 := by decide +kernel
private theorem matches253 : (certs253.map Prod.fst) = cores (exps253.map Prod.fst) := by decide +kernel
private theorem T_eq_253 : divProd 253 = T253 := by decide +kernel
private theorem fact_253_checked : F253*T253 = factorial 253 := by
  change F253*T253 = factFrom 1 0 (200+53)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_253 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 253) : factorial 253/Q+1 ≠ y^2 := by
  rw [T_eq_253] at hd
  exact exclude exps253 certs253 fact_253_checked (by decide +kernel) (by decide +kernel)
    sBound253 matches253 check253 hQ hd
#print axioms exclude_253
private def F254 : Nat := 0x104656b56adb83d6bcf4e33a03303dc25421f1f55dde0e264facfcad1b4e3dd58ccef49cfabb041a6e99a9f7b04158c4645024baf4133f0290fd50aaea56ff8622598353a40dde8bf7e073cabc8dabfe6e09f0c90d177ef487af9ded2924b6779025c384b8ae0a1227cff1b859036bcc2b83e8680c6d48f35f8264e55220664c93b7437b1fa2ecd5f921f175f55cd143af7ad87eaef63d8b404a62e88353a65d6f5b4e830f01ffe0e77d9c7b5a242daea0000000000000000000000000000000000000000000000000000000000000
private def T254 : Nat := 64516
private def S254 : Nat := 254
private def exps254 : List (Nat × Nat) := [(2, 2), (127, 2)]
private def certs254 : List (Nat × Gap) := [(1,⟨rootFrom (F254*1) (2165844030 <<< 795) 16, 7, 64, 22, 201⟩), (127,⟨rootFrom (F254*127) (3050977830 <<< 798) 16, 25, 218, 7, 61⟩), (2,⟨rootFrom (F254*2) (3062966001 <<< 795) 16, 168, 221, 149, 196⟩), (254,⟨rootFrom (F254*254) (2157367113 <<< 799) 16, 116, 151, 179, 233⟩)]
private theorem check254 : (certs254.all fun (r,w) => w.check (F254*r) S254) = true := by decide +kernel
private theorem sBound254 : T254 < (S254+1)^2 := by decide +kernel
private theorem matches254 : (certs254.map Prod.fst) = cores (exps254.map Prod.fst) := by decide +kernel
private theorem T_eq_254 : divProd 254 = T254 := by decide +kernel
private theorem fact_254_checked : F254*T254 = factorial 254 := by
  change F254*T254 = factFrom 1 0 (200+54)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_254 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 254) : factorial 254/Q+1 ≠ y^2 := by
  rw [T_eq_254] at hd
  exact exclude exps254 certs254 fact_254_checked (by decide +kernel) (by decide +kernel)
    sBound254 matches254 check254 hQ hd
#print axioms exclude_254
private def F255 : Nat := 0x1035efb16b229903d466be5be76c748bf489041b1e49aaa72e477a34d0e3dfdc0650a70fe4689f7f1cc16acf68956a4df6337b35ff050a62905756ec99b7931036efe1b8d80b8a9e897c486b459ddb83bacc392f5ac2bc9f1b9509ad6c7ba3135835170bc72761164e830505c3bfbbe2deb5ef6118f2b3e1307383bc6e05b0a3d9ed9417b98a6a06b50a54cc544be69640b193efdb8c220b516a914c07ac9ff43c8c82d5c21a1191febb0aee43b44580000000000000000000000000000000000000000000000000000000000000
private def T255 : Nat := 4228250625
private def S255 : Nat := 65025
private def exps255 : List (Nat × Nat) := [(3, 4), (5, 4), (17, 4)]
private def certs255 : List (Nat × Gap) := [(1,⟨rootFrom (F255*1) (2161576484 <<< 791) 16, 1327, 64072, 60, 2897⟩), (17,⟨rootFrom (F255*17) (2228102040 <<< 793) 16, 2783, 52626, 2151, 40675⟩), (5,⟨rootFrom (F255*5) (2416715978 <<< 792) 16, 6335, 13854, 25859, 56551⟩), (85,⟨rootFrom (F255*85) (2491093812 <<< 794) 16, 28451, 44004, 15999, 24745⟩), (3,⟨rootFrom (F255*3) (3743960295 <<< 791) 16, 41431, 44670, 31441, 33899⟩), (51,⟨rootFrom (F255*51) (3859185938 <<< 793) 16, 1633, 16637, 6282, 64001⟩), (15,⟨rootFrom (F255*15) (4185874862 <<< 792) 16, 7169, 14967, 27787, 58012⟩), (255,⟨rootFrom (F255*255) (2157350524 <<< 795) 16, 4127, 56008, 2292, 31105⟩)]
private theorem check255 : (certs255.all fun (r,w) => w.check (F255*r) S255) = true := by decide +kernel
private theorem sBound255 : T255 < (S255+1)^2 := by decide +kernel
private theorem matches255 : (certs255.map Prod.fst) = cores (exps255.map Prod.fst) := by decide +kernel
private theorem T_eq_255 : divProd 255 = T255 := by decide +kernel
private theorem fact_255_checked : F255*T255 = factorial 255 := by
  change F255*T255 = factFrom 1 0 (200+55)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_255 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 255) : factorial 255/Q+1 ≠ y^2 := by
  rw [T_eq_255] at hd
  exact exclude exps255 certs255 fact_255_checked (by decide +kernel) (by decide +kernel)
    sBound255 matches255 check255 hQ hd
#print axioms exclude_255
private def F256 : Nat := 0xff578f57c15bb743beaa77d27637e02b598dffa9aebd15889187fe6eb3bdca516c3fa1a52eabef31f33b4b8c2e5b5524f1aa4f3329393912f40dbbe23d7f39723e0be05b6696b11f8eea0abe365a11d9f2735ac7e5b4e015ab19b35b84893685b37a9a0a62a566d6571d7e00d4241687f5c804f37cde9bf311c0781f51cc007c5a01a94f6cfcecea640b8e9ab7bd43e73e5df5d0e1eeb4d9b6cc44be67b7cad80808b17869561b579ffe0bbdeca5c83139e458000000000000000000000000000000000000000000000000000000
private def T256 : Nat := 68719476736
private def S256 : Nat := 262144
private def exps256 : List (Nat × Nat) := [(2, 36)]
private def certs256 : List (Nat × Gap) := [(1,⟨rootFrom (F256*1) (4289444301 <<< 792) 16, 143851, 164301, 109376, 124925⟩), (2,⟨rootFrom (F256*2) (3033095153 <<< 793) 16, 13514, 92959, 26591, 182912⟩)]
private theorem check256 : (certs256.all fun (r,w) => w.check (F256*r) S256) = true := by decide +kernel
private theorem sBound256 : T256 < (S256+1)^2 := by decide +kernel
private theorem matches256 : (certs256.map Prod.fst) = cores (exps256.map Prod.fst) := by decide +kernel
private theorem T_eq_256 : divProd 256 = T256 := by decide +kernel
private theorem fact_256_checked : F256*T256 = factorial 256 := by
  change F256*T256 = factFrom 1 0 (200+56)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_256 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 256) : factorial 256/Q+1 ≠ y^2 := by
  rw [T_eq_256] at hd
  exact exclude exps256 certs256 fact_256_checked (by decide +kernel) (by decide +kernel)
    sBound256 matches256 check256 hQ hd
#print axioms exclude_256
private def F257 : Nat := 0xff578f57c15bb743beaa77d27637e02b598dffa9aebd15889187fe6eb3bdca516c3fa1a52eabef31f33b4b8c2e5b5524f1aa4f3329393912f40dbbe23d7f39723e0be05b6696b11f8eea0abe365a11d9f2735ac7e5b4e015ab19b35b84893685b37a9a0a62a566d6571d7e00d4241687f5c804f37cde9bf311c0781f51cc007c5a01a94f6cfcecea640b8e9ab7bd43e73e5df5d0e1eeb4d9b6cc44be67b7cad80808b17869561b579ffe0bbdeca5c83139e458000000000000000000000000000000000000000000000000000000000000000
private def T257 : Nat := 257
private def S257 : Nat := 16
private def exps257 : List (Nat × Nat) := [(257, 1)]
private def certs257 : List (Nat × Gap) := [(1,⟨rootFrom (F257*1) (4289444301 <<< 810) 16, 4, 5, 13, 16⟩), (257,⟨rootFrom (F257*257) (2148906979 <<< 815) 16, 0, 1, 1, 16⟩)]
private theorem check257 : (certs257.all fun (r,w) => w.check (F257*r) S257) = true := by decide +kernel
private theorem sBound257 : T257 < (S257+1)^2 := by decide +kernel
private theorem matches257 : (certs257.map Prod.fst) = cores (exps257.map Prod.fst) := by decide +kernel
private theorem T_eq_257 : divProd 257 = T257 := by decide +kernel
private theorem fact_257_checked : F257*T257 = factorial 257 := by
  change F257*T257 = factFrom 1 0 (200+57)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_257 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 257) : factorial 257/Q+1 ≠ y^2 := by
  rw [T_eq_257] at hd
  exact exclude exps257 certs257 fact_257_checked (by decide +kernel) (by decide +kernel)
    sBound257 matches257 check257 hQ hd
#print axioms exclude_257
private def F258 : Nat := 0xfa6c9675e38d68c8f7e7cce02eacd96397e2062cf07c3be028c403df96519611bdb435a4d18a63c19b591b2c9fd9b3146994e5d7dfd63022463fecdfc72d5458400411a107b5a147c37ca10f27e2c376c420259e33cc6b3edd48c22e69575076ef7a45ca95d7a39d1673edc9580995e7bbcaff9889fc547089ae2b1d4aa5815d69770400cf63d3b7f37d7fad5a39ffa384d7eded3cd55f6aeb02a5a9550422f74f842c7104f201e7e167cb1e31a548f70b000000000000000000000000000000000000000000000000000000000000000
private def T258 : Nat := 4430766096
private def S258 : Nat := 66564
private def exps258 : List (Nat × Nat) := [(2, 4), (3, 4), (43, 4)]
private def certs258 : List (Nat × Gap) := [(1,⟨rootFrom (F258*1) (4247936351 <<< 802) 16, 2422, 4097, 37909, 64126⟩), (43,⟨rootFrom (F258*43) (3481947685 <<< 805) 16, 11509, 22731, 26988, 53303⟩), (3,⟨rootFrom (F258*3) (3678820794 <<< 803) 16, 1347, 37588, 1126, 31421⟩), (129,⟨rootFrom (F258*129) (3015455150 <<< 806) 16, 2926, 58545, 2809, 56204⟩), (2,⟨rootFrom (F258*2) (3003744600 <<< 803) 16, 45575, 63031, 28346, 39203⟩), (86,⟨rootFrom (F258*86) (2462108820 <<< 806) 16, 20429, 25416, 35549, 44227⟩), (6,⟨rootFrom (F258*6) (2601319130 <<< 804) 16, 18772, 22151, 46955, 55407⟩), (258,⟨rootFrom (F258*258) (4264497569 <<< 806) 16, 8313, 24364, 21715, 63643⟩)]
private theorem check258 : (certs258.all fun (r,w) => w.check (F258*r) S258) = true := by decide +kernel
private theorem sBound258 : T258 < (S258+1)^2 := by decide +kernel
private theorem matches258 : (certs258.map Prod.fst) = cores (exps258.map Prod.fst) := by decide +kernel
private theorem T_eq_258 : divProd 258 = T258 := by decide +kernel
private theorem fact_258_checked : F258*T258 = factorial 258 := by
  change F258*T258 = factFrom 1 0 (200+58)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_258 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 258) : factorial 258/Q+1 ≠ y^2 := by
  rw [T_eq_258] at hd
  exact exclude exps258 certs258 fact_258_checked (by decide +kernel) (by decide +kernel)
    sBound258 matches258 check258 hQ hd
#print axioms exclude_258
theorem band_249_259 {n Q y : Nat} (lo : 249 ≤ n) (hi : n < 259) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn249 : n=249
  · subst n; exact exclude_249 hQ hd
  by_cases hn250 : n=250
  · subst n; exact exclude_250 hQ hd
  by_cases hn251 : n=251
  · subst n; exact exclude_251 hQ hd
  by_cases hn252 : n=252
  · subst n; exact exclude_252 hQ hd
  by_cases hn253 : n=253
  · subst n; exact exclude_253 hQ hd
  by_cases hn254 : n=254
  · subst n; exact exclude_254 hQ hd
  by_cases hn255 : n=255
  · subst n; exact exclude_255 hQ hd
  by_cases hn256 : n=256
  · subst n; exact exclude_256 hQ hd
  by_cases hn257 : n=257
  · subst n; exact exclude_257 hQ hd
  by_cases hn258 : n=258
  · subst n; exact exclude_258 hQ hd
  omega
end KihelFarey
