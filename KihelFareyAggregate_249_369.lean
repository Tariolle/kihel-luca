module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private noncomputable def F249 : Nat := 0x1252e2210aa4c5a82fe10a6c2a0e74e2c57fd35e7dc005a78ba7d62aae24405fdd0879655ae61f995d27eba36ba7630b9342f1588a493576440b42ad0a45396308b3796ff692e6cc110bbfdc136fbe1cd5e8a1a48eea07de0289de61f034ad3ba7235e0043c55a39f77302c929178f37ca030b502e8998eb4f6b2e7644f2d2470d018c90c597016da5cb5e5791f99b9b73bf78cba7a0b669b73f3ab2d417633e07e201cb3ebd2d6377f4d038000000000000000000000000000000000000000000000000000000000000
private noncomputable def T249 : Nat := 62001
private noncomputable def S249 : Nat := 249
private noncomputable def exps249 : List (Nat × Nat) := [(3, 2), (83, 2)]
private noncomputable def certs249 : List (Nat × Gap) := [(1,⟨rootShift (F249*1) 0xef37a269d2e825d33cddef4287b 807 3, 46, 137, 45, 134⟩), (83,⟨rootShift (F249*83) 0xd20f629f0f638e6902d28ed38f9 810 3, 111, 173, 77, 120⟩), (3,⟨rootShift (F249*3) 0x8a1cb82c044efb08778d5169d04 807 3, 18, 245, 5, 68⟩), (249,⟨rootShift (F249*249) 0x1e51ceebd4226b7bc1b9c820e6e2 811 3, 103, 137, 100, 133⟩)]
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
private noncomputable def F250 : Nat := 0x129d1d188828eecae2402451cadca93bbad534ac962693ea126ffb952d4ff9da5ea31c6a26351dd878c40d87d970a64d381be9fa56908a56b91cc51829e0f0df7dfd92cc7bd2228ba0b743a9c9199134a9fb3e20906eee093266854100e338b84bdb584e9604e4a895521ae3a1596ad251cbd3269287376033e70a7f25ae626639dc493580bed002553b26cbb438bb2990bb570abdb073f61d8cf3287957d6b708e6029c7162f65bbbce0b000000000000000000000000000000000000000000000000000000000000
private noncomputable def T250 : Nat := 3906250000
private noncomputable def S250 : Nat := 62500
private noncomputable def exps250 : List (Nat × Nat) := [(2, 4), (5, 12)]
private noncomputable def certs250 : List (Nat × Gap) := [(1,⟨rootShift (F250*1) 0xed58c542219daac7703499314b6 803 3, 16309, 22308, 37188, 50867⟩), (5,⟨rootShift (F250*5) 0xd44a15d75c21d0b9fead083e9bd 804 3, 17682, 47251, 7561, 20205⟩), (2,⟨rootShift (F250*2) 0xa7d45a564a639a54ccce9407ba6 803 3, 18946, 43893, 19167, 44405⟩), (10,⟨rootShift (F250*10) 0x961c7c4708339a4e52257baa016 804 3, 3601, 3936, 54058, 59087⟩)]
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
private noncomputable def F251 : Nat := 0x10edd87ac1487b9881852e89aefef4f72da603731f45d58ede4bdd3edcc0e0302fa38d78c609f84b844411fc3a878fa2e505ed26214fa681b9c5e92c3acb6d129c913d333103f1e952ad546610ea5dfe05d87936849b02b5fba573b87cede1347f1fee1576a8d6e0aa9d0323cf310c13c7bcb0034c90f10359d8d44f13a5d8d1e1699673b5ef99d9672ab1392fb8607c7dc31ee79b9c5c25a85d1583bd046010e2853504be5e94130522c660a5f7b0000000000000000000000000000000000000000000000000000000000000
private noncomputable def T251 : Nat := 251
private noncomputable def S251 : Nat := 15
private noncomputable def exps251 : List (Nat × Nat) := [(251, 1)]
private noncomputable def certs251 : List (Nat × Gap) := [(1,⟨rootShift (F251*1) 0x3e38124966e7cfd6b236a669e294 819 3, 2, 3, 9, 13⟩), (251,⟨rootShift (F251*251) 0x3ed5ef6d7f97abe6f3df8e3b8846 823 3, 4, 5, 9, 11⟩)]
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
private noncomputable def F252 : Nat := 0x12d3ba89cab374e34811403c95a9c7625b8217d3400a43c608529e916789d2da01453901840581ffc6166c4a0e8fdffc81aa8820bcdf5fb41240ce887136cd05fad7fca936e98066489ccecbf0af62eeb619842407ef03fecd8951bc35dfe72185a2e529dbc56437dd880cfdb861d509fa581fe7ddec71f9ba2f89eb8e3decf8bdaeaeed82a3fd224d6c021da6360509bc92f942ad0a51331ae4af27da30464c8b80d56a5873edf0f99000000000000000000000000000000000000000000000000000000000
private noncomputable def T252 : Nat := 4098310578334288576512
private noncomputable def S252 : Nat := 64018048848
private noncomputable def exps252 : List (Nat × Nat) := [(2, 18), (3, 18), (7, 9)]
private noncomputable def certs252 : List (Nat × Gap) := [(1,⟨rootShift (F252*1) 0x3affe219572ff7f0e701fc41776 791 3, 36268039713, 44692838558, 30471364934, 37549638867⟩), (7,⟨rootShift (F252*7) 0x2c997666e4c31f35223d5a8f6d3 792 3, 10616724757, 38730915237, 11832326803, 43165557830⟩), (3,⟨rootShift (F252*3) 0x22103b24d66e23efda63f3ffcd0 791 3, 12218792665, 37815522873, 12227074822, 37841155037⟩), (21,⟨rootShift (F252*21) 0x337fc006d711b7d1e9a8d08f7f1 793 3, 3633767866, 63644158047, 393718477, 6895839773⟩), (2,⟨rootShift (F252*2) 0x29b80ee8513883d746a9b6d1a91 791 3, 6760421539, 48982827797, 6183745767, 44804506982⟩), (14,⟨rootShift (F252*14) 0x3f12baf6a5af9907347a66458d5 793 3, 48687109736, 58705531265, 11076284881, 13355469074⟩), (6,⟨rootShift (F252*6) 0x302c44dc959cb3f8f6347462b5b 792 3, 15054880089, 21978141823, 35504701723, 51832187652⟩), (42,⟨rootShift (F252*42) 0x246a51b08e28a188a780f93e82c 793 3, 11804045954, 21172348649, 31129025145, 55834632976⟩)]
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
private noncomputable def F253 : Nat := 0x108867aa591f671f2a60c0902b1afb37462d461eb447a97e01a98d0c1423c2a7f9a77cbccae3c2a022ecc906d8b784bb9675fe41145b867386f557764703e9df17cbc0a721afb1cc6a3e6d40d4c9d070c1c196a0f513252947dbdf319fd2bf1c947f3ae6012db5a47b9dab4db4d2fb6e5239548e9af2abe0b20955ca40e53cde0b0386fe60b687c0079d179ad604ad883fd087a6d5bd3cd60a827e8353a4ebcb2d6871e56844ef0f18bb258f6df8dcc0000000000000000000000000000000000000000000000000000000000000
private noncomputable def T253 : Nat := 64009
private noncomputable def S253 : Nat := 253
private noncomputable def exps253 : List (Nat × Nat) := [(11, 2), (23, 2)]
private noncomputable def certs253 : List (Nat × Gap) := [(1,⟨rootShift (F253*1) 0x3ef5d1f8c5da14efea46b443871c 823 3, 204, 205, 205, 206⟩), (23,⟨rootShift (F253*23) 0x348330fbbf93897beb5425bf279e 825 3, 83, 231, 23, 64⟩), (11,⟨rootShift (F253*11) 0x25f76949c1682203751f0c15ba02 824 3, 61, 181, 30, 89⟩), (253,⟨rootShift (F253*253) 0x7eaa3294363932f7b3661e1d0bae 827 3, 58, 95, 127, 208⟩)]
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
private noncomputable def F254 : Nat := 0x104656b56adb83d6bcf4e33a03303dc25421f1f55dde0e264facfcad1b4e3dd58ccef49cfabb041a6e99a9f7b04158c4645024baf4133f0290fd50aaea56ff8622598353a40dde8bf7e073cabc8dabfe6e09f0c90d177ef487af9ded2924b6779025c384b8ae0a1227cff1b859036bcc2b83e8680c6d48f35f8264e55220664c93b7437b1fa2ecd5f921f175f55cd143af7ad87eaef63d8b404a62e88353a65d6f5b4e830f01ffe0e77d9c7b5a242daea0000000000000000000000000000000000000000000000000000000000000
private noncomputable def T254 : Nat := 64516
private noncomputable def S254 : Nat := 254
private noncomputable def exps254 : List (Nat × Nat) := [(2, 2), (127, 2)]
private noncomputable def certs254 : List (Nat × Gap) := [(1,⟨rootShift (F254*1) 0x7eea37bfc2832595b630b81b1f5e 827 3, 7, 64, 22, 201⟩), (127,⟨rootShift (F254*127) 0x5a1853322b86ab683c0825c6dbef 830 3, 25, 218, 7, 61⟩), (2,⟨rootShift (F254*2) 0x59be0da58af9f5a0a45a71d9876a 827 3, 168, 221, 149, 196⟩), (254,⟨rootShift (F254*254) 0x7f69e1964ea009fdcdf74e726569 831 3, 116, 151, 179, 233⟩)]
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
private noncomputable def F255 : Nat := 0x1035efb16b229903d466be5be76c748bf489041b1e49aaa72e477a34d0e3dfdc0650a70fe4689f7f1cc16acf68956a4df6337b35ff050a62905756ec99b7931036efe1b8d80b8a9e897c486b459ddb83bacc392f5ac2bc9f1b9509ad6c7ba3135835170bc72761164e830505c3bfbbe2deb5ef6118f2b3e1307383bc6e05b0a3d9ed9417b98a6a06b50a54cc544be69640b193efdb8c220b516a914c07ac9ff43c8c82d5c21a1191febb0aee43b44580000000000000000000000000000000000000000000000000000000000000
private noncomputable def T255 : Nat := 4228250625
private noncomputable def S255 : Nat := 65025
private noncomputable def exps255 : List (Nat × Nat) := [(3, 4), (5, 4), (17, 4)]
private noncomputable def certs255 : List (Nat × Gap) := [(1,⟨rootShift (F255*1) 0x3f952e62ba272eb8aebf6199b097 823 3, 1327, 64072, 60, 2897⟩), (17,⟨rootShift (F255*17) 0x3daf2f6d1f4e1e0e53696a12fe63 825 3, 2783, 52626, 2151, 40675⟩), (5,⟨rootShift (F255*5) 0x38dec0e246d1f7eb9ab8a7c2ddde 824 3, 6335, 13854, 25859, 56551⟩), (85,⟨rootShift (F255*85) 0x372c10c2e0e229aa65a16e211f28 826 3, 28451, 44004, 15999, 24745⟩), (3,⟨rootShift (F255*3) 0x24b5a28bb04a0d886a36f677b286 823 3, 41431, 44670, 31441, 33899⟩), (51,⟨rootShift (F255*51) 0x239d0b890d70ea217ce694555239 825 3, 1633, 16637, 6282, 64001⟩), (15,⟨rootShift (F255*15) 0x20d5800ebea3e8301839a5fa6a59 824 3, 7169, 14967, 27787, 58012⟩), (255,⟨rootShift (F255*255) 0x7f6a21cb99f48b872ed837d2a992 827 3, 4127, 56008, 2292, 31105⟩)]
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
private noncomputable def F256 : Nat := 0xff578f57c15bb743beaa77d27637e02b598dffa9aebd15889187fe6eb3bdca516c3fa1a52eabef31f33b4b8c2e5b5524f1aa4f3329393912f40dbbe23d7f39723e0be05b6696b11f8eea0abe365a11d9f2735ac7e5b4e015ab19b35b84893685b37a9a0a62a566d6571d7e00d4241687f5c804f37cde9bf311c0781f51cc007c5a01a94f6cfcecea640b8e9ab7bd43e73e5df5d0e1eeb4d9b6cc44be67b7cad80808b17869561b579ffe0bbdeca5c83139e458000000000000000000000000000000000000000000000000000000
private noncomputable def T256 : Nat := 68719476736
private noncomputable def S256 : Nat := 262144
private noncomputable def exps256 : List (Nat × Nat) := [(2, 36)]
private noncomputable def certs256 : List (Nat × Gap) := [(1,⟨rootShift (F256*1) 0x200a8c3f4f732e45b483024e72e2 824 3, 143851, 164301, 109376, 124925⟩), (2,⟨rootShift (F256*2) 0x2d502786f1539d5e1a605f3e99c0 825 3, 13514, 92959, 26591, 182912⟩)]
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
private noncomputable def F257 : Nat := 0xff578f57c15bb743beaa77d27637e02b598dffa9aebd15889187fe6eb3bdca516c3fa1a52eabef31f33b4b8c2e5b5524f1aa4f3329393912f40dbbe23d7f39723e0be05b6696b11f8eea0abe365a11d9f2735ac7e5b4e015ab19b35b84893685b37a9a0a62a566d6571d7e00d4241687f5c804f37cde9bf311c0781f51cc007c5a01a94f6cfcecea640b8e9ab7bd43e73e5df5d0e1eeb4d9b6cc44be67b7cad80808b17869561b579ffe0bbdeca5c83139e458000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T257 : Nat := 257
private noncomputable def S257 : Nat := 16
private noncomputable def exps257 : List (Nat × Nat) := [(257, 1)]
private noncomputable def certs257 : List (Nat × Gap) := [(1,⟨rootShift (F257*1) 0x802a30fd3dccb916d20c0939cb8b 842 3, 4, 5, 13, 16⟩), (257,⟨rootShift (F257*257) 0x1ffa92f329d265a56c5bedffb2260 847 3, 0, 1, 1, 16⟩)]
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
private noncomputable def F258 : Nat := 0xfa6c9675e38d68c8f7e7cce02eacd96397e2062cf07c3be028c403df96519611bdb435a4d18a63c19b591b2c9fd9b3146994e5d7dfd63022463fecdfc72d5458400411a107b5a147c37ca10f27e2c376c420259e33cc6b3edd48c22e69575076ef7a45ca95d7a39d1673edc9580995e7bbcaff9889fc547089ae2b1d4aa5815d69770400cf63d3b7f37d7fad5a39ffa384d7eded3cd55f6aeb02a5a9550422f74f842c7104f201e7e167cb1e31a548f70b000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T258 : Nat := 4430766096
private noncomputable def S258 : Nat := 66564
private noncomputable def exps258 : List (Nat × Nat) := [(2, 4), (3, 4), (43, 4)]
private noncomputable def certs258 : List (Nat × Gap) := [(1,⟨rootShift (F258*1) 0x40b56527dcca5219b8ab16acb098 834 3, 2422, 4097, 37909, 64126⟩), (43,⟨rootShift (F258*43) 0x9de32f6a12cb9d66e0d3f5714dc1 837 3, 11509, 22731, 26988, 53303⟩), (3,⟨rootShift (F258*3) 0x95702430f639cbc08f2e95eeae45 835 3, 1347, 37588, 1126, 31421⟩), (129,⟨rootShift (F258*129) 0xb6500e0f98e7d8b0deaa406acf2b 838 3, 2926, 58545, 2809, 56204⟩), (2,⟨rootShift (F258*2) 0xb7060350582c8b5138c59b15ad47 835 3, 45575, 63031, 28346, 39203⟩), (86,⟨rootShift (F258*86) 0xdf495c22e2a30b21c1540b9a046d 838 3, 20429, 25416, 35549, 44227⟩), (6,⟨rootShift (F258*6) 0xd3565a9df0d09520a0a0aee9a7e2 836 3, 18772, 22151, 46955, 55407⟩), (258,⟨rootShift (F258*258) 0x80ea2064409829c2dcd2976ec629 838 3, 8313, 24364, 21715, 63643⟩)]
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

private noncomputable def F259 : Nat := 0xff59881c919a7da8006cae835345a351a6fc678e01195e28dbba89dc677feb69b7ff3b575b700056644bffe5b8d44705f8de95b4444e4c4bbbdc3887c4ae27a6156a415048a74c7adf383df89ca3a1de09e0f6da63ca6adf0f190b866a8e30a9b482e8157581978efadee7fdd916e66098ee7d1b100c0d5c0eafcd9fc0bdcea9d290b03df406a9adf332e0bb72c1a63acb84fd75de9a75754dbae671d6e70c829df6f6ba076caa56d9023f1fde4caccef1211590000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T259 : Nat := 67081
private noncomputable def S259 : Nat := 259
private noncomputable def exps259 : List (Nat × Nat) := [(7, 2), (37, 2)]
private noncomputable def certs259 : List (Nat × Gap) := [(1,⟨rootShift (F259*1) 0x10053649fa6274e8f9aa648eb85e7 846 3, 202, 203, 203, 204⟩), (37,⟨rootShift (F259*37) 0x1511e1819350cdc15829f0cba49c7 849 3, 23, 151, 39, 256⟩), (7,⟨rootShift (F259*7) 0x18387328049c4935b36286b1a6fc0 848 3, 96, 247, 7, 18⟩), (259,⟨rootShift (F259*259) 0x3fb5901157285427c8e851c458267 851 3, 61, 236, 38, 147⟩)]
private theorem check259 : (certs259.all fun (r,w) => w.check (F259*r) S259) = true := by decide +kernel
private theorem sBound259 : T259 < (S259+1)^2 := by decide +kernel
private theorem matches259 : (certs259.map Prod.fst) = cores (exps259.map Prod.fst) := by decide +kernel
private theorem T_eq_259 : divProd 259 = T259 := by decide +kernel
private theorem fact_259_checked : F259*T259 = factorial 259 := by
  change F259*T259 = factFrom 1 0 (200+59)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_259 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 259) : factorial 259/Q+1 ≠ y^2 := by
  rw [T_eq_259] at hd
  exact exclude exps259 certs259 fact_259_checked (by decide +kernel) (by decide +kernel)
    sBound259 matches259 check259 hQ hd
private noncomputable def F260 : Nat := 0xf1df968655a05f803f218d58bde3ea0af847296d5d027bf8844574f51aa3bd5932b083f72c724ed5c27a63ee996e80b9d33709ce8531e6cd1b4f572f6a397279e6418c961dcae2441199635d78783b9f6721ec87ac17bb50395c1107da7492efb4bd532ccd71530860103e18c84250decbf096f273b9d406a42e2c867d23808e34ff1fc69aaa860d20d5443c8585c49bd7a7a85a774f8ebec0856d6e6802e7427307c513f4deac4141bed252283eeedfe3840000000000000000000000000000000000000000000000000000000000000
private noncomputable def T260 : Nat := 308915776000000
private noncomputable def S260 : Nat := 17576000
private noncomputable def exps260 : List (Nat × Nat) := [(2, 12), (5, 6), (13, 6)]
private noncomputable def certs260 : List (Nat × Gap) := [(1,⟨rootShift (F260*1) 0x41d7aa15cd12032f0bd69980d797 834 3, 2005485, 17539282, 62443, 546105⟩), (13,⟨rootShift (F260*13) 0x92175c840e214ae01cda51693de0 836 3, 658217, 10847323, 440036, 7251731⟩), (5,⟨rootShift (F260*5) 0xeb90a881bc0e8bf9bb98449eaca0 836 3, 9335939, 13648764, 4446042, 6499933⟩), (65,⟨rootShift (F260*65) 0x82ab01790b86e119349cbc95f684 837 3, 8081785, 17211613, 232897, 495996⟩), (2,⟨rootShift (F260*2) 0xba3b04b49c09ef5cfef829a432b0 835 3, 3044665, 15676737, 369453, 1902284⟩), (26,⟨rootShift (F260*26) 0xce9aaf214c3c5992bc3e48efba53 837 3, 16251854, 17360155, 592533, 632941⟩), (10,⟨rootShift (F260*10) 0xa691d5307fae4862a27b20c20931 836 3, 2653453, 6536843, 4806547, 11841040⟩), (130,⟨rootShift (F260*130) 0xb8caddb2ea1728b20f7a55bcff6f 838 3, 1586009, 12185359, 1340643, 10300204⟩)]
private theorem check260 : (certs260.all fun (r,w) => w.check (F260*r) S260) = true := by decide +kernel
private theorem sBound260 : T260 < (S260+1)^2 := by decide +kernel
private theorem matches260 : (certs260.map Prod.fst) = cores (exps260.map Prod.fst) := by decide +kernel
private theorem T_eq_260 : divProd 260 = T260 := by decide +kernel
private theorem fact_260_checked : F260*T260 = factorial 260 := by
  change F260*T260 = factFrom 1 0 (200+60)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_260 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 260) : factorial 260/Q+1 ≠ y^2 := by
  rw [T_eq_260] at hd
  exact exclude exps260 certs260 fact_260_checked (by decide +kernel) (by decide +kernel)
    sBound260 matches260 check260 hQ hd
private noncomputable def F261 : Nat := 0xff6157efdd0e2bdba0114cb69c10ab133ad3463e1bdb2ffba4ceb9bf66a3d45bdb6097198e8d04b12e49a61d03aba3060e33ca4853ec17fb6060820a3a8766184150fadda0209446cf831b2ae468c74b306a5dd4e5c995a3fe8359fc0aa2fa3048b9cb528b0228e65593ec630fa1a2b73d7582a96824ca3351cc8817fe7ebaa426386d98c4b9a11031782702f806e062f9080dcc830b83fb0d5dbfd25392e2ccadf2de05eaa5a471f7d3130a4deb0492e63032e240000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T261 : Nat := 17779581
private noncomputable def S261 : Nat := 4216
private noncomputable def exps261 : List (Nat × Nat) := [(3, 6), (29, 3)]
private noncomputable def certs261 : List (Nat × Gap) := [(1,⟨rootShift (F261*1) 0x1004f78fa9bc46481d4d4d300a2b6 850 3, 1580, 2121, 2021, 2713⟩), (29,⟨rootShift (F261*29) 0x2f987cc43b8eeaa3775a27ceccf8f 853 3, 681, 1244, 1841, 3363⟩), (3,⟨rootShift (F261*3) 0x24fec716963ccc8b703924c0823ba 851 3, 521, 3446, 324, 2143⟩), (87,⟨rootShift (F261*87) 0x36f56f22d3d1d9cef9636bbec6a0e 854 3, 2289, 3574, 1507, 2353⟩)]
private theorem check261 : (certs261.all fun (r,w) => w.check (F261*r) S261) = true := by decide +kernel
private theorem sBound261 : T261 < (S261+1)^2 := by decide +kernel
private theorem matches261 : (certs261.map Prod.fst) = cores (exps261.map Prod.fst) := by decide +kernel
private theorem T_eq_261 : divProd 261 = T261 := by decide +kernel
private theorem fact_261_checked : F261*T261 = factorial 261 := by
  change F261*T261 = factFrom 1 0 (200+61)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_261 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 261) : factorial 261/Q+1 ≠ y^2 := by
  rw [T_eq_261] at hd
  exact exclude exps261 certs261 fact_261_checked (by decide +kernel) (by decide +kernel)
    sBound261 matches261 check261 hQ hd
private noncomputable def F262 : Nat := 0x10870b609fa59c7d5439eba12ca6c002e864a87cbb6b350b827afdf6e631a56e12bce882d6ba5a40a8beb84e8e231c508c5c64b794627e52970bcb7afece614d5b0f3fc4507c01d04358fc9c3cade8fd3316ee5bf508d5b85bd1b0db128191f0f9f8e3accdd6cc434a23daf40d405eabc293a80bc923fae960347dacd53ebe690ee1a766fc2f403d9dc961334055a46fdeaaeb744db3d030106fadce05d8f5107a8e3aa2218f441a4d6fdbf8377fcb9653a92bfe2a30ee0000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T262 : Nat := 68644
private noncomputable def S262 : Nat := 262
private noncomputable def exps262 : List (Nat × Nat) := [(2, 2), (131, 2)]
private noncomputable def certs262 : List (Nat × Gap) := [(1,⟨rootShift (F262*1) 0x7df0d29c983da598be43d1961d9e6 859 3, 89, 119, 181, 242⟩), (131,⟨rootShift (F262*131) 0x5807266ad8489fa47502fa4fefd12 862 3, 14, 193, 9, 124⟩), (2,⟨rootShift (F262*2) 0x590db4512be735e48fb92191e1ec6 859 3, 173, 200, 141, 163⟩), (262,⟨rootShift (F262*262) 0x7c7d83cd9acc7372ab9679c696fa5 863 3, 124, 195, 131, 206⟩)]
private theorem check262 : (certs262.all fun (r,w) => w.check (F262*r) S262) = true := by decide +kernel
private theorem sBound262 : T262 < (S262+1)^2 := by decide +kernel
private theorem matches262 : (certs262.map Prod.fst) = cores (exps262.map Prod.fst) := by decide +kernel
private theorem T_eq_262 : divProd 262 = T262 := by decide +kernel
private theorem fact_262_checked : F262*T262 = factorial 262 := by
  change F262*T262 = factFrom 1 0 (200+62)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_262 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 262) : factorial 262/Q+1 ≠ y^2 := by
  rw [T_eq_262] at hd
  exact exclude exps262 certs262 fact_262_checked (by decide +kernel) (by decide +kernel)
    sBound262 matches262 check262 hQ hd
private noncomputable def F263 : Nat := 0x114fb2e6c0b7d31d35cc7ad1dd68d8760bb20e8a45be969b82371b2a2fb4582a7f1865f9ab3148b061bf63c427d8be944e44766e5927fa1839bd96ad600be2e2aa34c4e67bdd235647caa0f7157e985dd51730c1c973b4fb0e0c6ea2362e3f00cb93b558ebc9d00b2b13f642483140291fd9f0aff839f3bb99887af29b8bac28c25a52fb5a7cede589d90213528eb4303cd63e86ddb32b3b97f739a81f17f30fb69e2161f9eeb3711cc3fe02c901971a00b8ddd843e92809780000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T263 : Nat := 263
private noncomputable def S263 : Nat := 16
private noncomputable def exps263 : List (Nat × Nat) := [(263, 1)]
private noncomputable def certs263 : List (Nat × Gap) := [(1,⟨rootShift (F263*1) 0xf61cf76ca49f8dde46de6ca0786a5 867 3, 15, 16, 1, 1⟩), (263,⟨rootShift (F263*263) 0xf2d0d7baadd75f1bd1142d311dbc3 871 3, 11, 13, 6, 7⟩)]
private theorem check263 : (certs263.all fun (r,w) => w.check (F263*r) S263) = true := by decide +kernel
private theorem sBound263 : T263 < (S263+1)^2 := by decide +kernel
private theorem matches263 : (certs263.map Prod.fst) = cores (exps263.map Prod.fst) := by decide +kernel
private theorem T_eq_263 : divProd 263 = T263 := by decide +kernel
private theorem fact_263_checked : F263*T263 = factorial 263 := by
  change F263*T263 = factFrom 1 0 (200+63)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_263 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 263) : factorial 263/Q+1 ≠ y^2 := by
  rw [T_eq_263] at hd
  exact exclude exps263 certs263 fact_263_checked (by decide +kernel) (by decide +kernel)
    sBound263 matches263 check263 hQ hd
private noncomputable def F264 : Nat := 0xe569c4393e073060cb58abb931cef11758be41c8ed38d6032c60e73578efe20b14c816c7061a8d7e6161c3998658297c20d66631a1b332f07fe9c663b94001862b97bf7adcd2188dddb0831b700f81d95d223e8e80635d24e1d1d90ec3016566baf83ce0bb508c76496f29a140520a83326d328df37dabb25ce4c873309258b97dcd83cd477c649b3466bbc5403ead14f50ba2104ccbd1c85dceea626f5addb581e1dd44961136e583012631077b44900e56a71da400000000000000000000000000000000000000000000000000000000000
private noncomputable def T264 : Nat := 23595621172490797056
private noncomputable def S264 : Nat := 4857532416
private noncomputable def exps264 : List (Nat × Nat) := [(2, 24), (3, 8), (11, 8)]
private noncomputable def certs264 : List (Nat × Gap) := [(1,⟨rootShift (F264*1) 0x8736b719e19fd320c9331845e04f 842 3, 458270254, 708228723, 2700113249, 4172860319⟩), (11,⟨rootShift (F264*11) 0x14625d5acf3deb74aee5d76cedea4 844 3, 74146368, 3435511805, 64371797, 2982614988⟩), (3,⟨rootShift (F264*3) 0x1384342b98e7c6c7db752d8f8939f 843 3, 1885512855, 1894573822, 3306218983, 3322107255⟩), (33,⟨rootShift (F264*33) 0x1789a6037631bda52dea468d5c6d9 845 3, 1718634847, 2308603036, 2135438120, 2868485377⟩), (2,⟨rootShift (F264*2) 0x17e713312326d02e97ba9a80a54c2 843 3, 2252905627, 3076919243, 1600498290, 2185890047⟩), (22,⟨rootShift (F264*22) 0x1cd3e1d0581a64b6f7e74c3667b8c 845 3, 1056744548, 3253489251, 612263871, 1885028815⟩), (6,⟨rootShift (F264*6) 0x1b99b2fc2f652a1684182bd0b710e 844 3, 2062868059, 3114616759, 1961664639, 2961815000⟩), (66,⟨rootShift (F264*66) 0x10a4c6e37a99b4d3c7fc282b7f7be 845 3, 253407670, 812027781, 1430754301, 4584755624⟩)]
private theorem check264 : (certs264.all fun (r,w) => w.check (F264*r) S264) = true := by decide +kernel
private theorem sBound264 : T264 < (S264+1)^2 := by decide +kernel
private theorem matches264 : (certs264.map Prod.fst) = cores (exps264.map Prod.fst) := by decide +kernel
private theorem T_eq_264 : divProd 264 = T264 := by decide +kernel
private theorem fact_264_checked : F264*T264 = factorial 264 := by
  change F264*T264 = factFrom 1 0 (200+64)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_264 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 264) : factorial 264/Q+1 ≠ y^2 := by
  rw [T_eq_264] at hd
  exact exclude exps264 certs264 fact_264_checked (by decide +kernel) (by decide +kernel)
    sBound264 matches264 check264 hQ hd
private noncomputable def F265 : Nat := 0x11b7b28a89a5eb6b545fdc02ecf5c80be525b8d7f66a46a3ce996cfac8ac4a2cb386e34bef6bd444381634a0d1b7b3d627e48f4ef202b9f4bfaf2b736fac8708493064730462b84d58c070c1f437c131e7f2a1fde1b6268a7c6a7d6d1518ee6dc3cbbbafa06a791f3bf01d08ba5e9a4523777a2b679f0e312df3807d4feb996825580946bf0e885eb2d93d815c5fc2233dc81268c3533cd227844d650865954b294d9d6573eef58a22f715074212051f7931211e65a00bf718400000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T265 : Nat := 70225
private noncomputable def S265 : Nat := 265
private noncomputable def exps265 : List (Nat × Nat) := [(5, 2), (53, 2)]
private noncomputable def certs265 : List (Nat × Gap) := [(1,⟨rootShift (F265*1) 0xf34675d54cf5b3898bbecc082ec39 871 3, 2, 11, 47, 258⟩), (53,⟨rootShift (F265*53) 0x85aa6aeed7955b2c00439239c546c 873 3, 23, 262, 18, 205⟩), (5,⟨rootShift (F265*5) 0xd9978c5cf44e307fe1d3eb143c87d 872 3, 1, 3, 88, 263⟩), (265,⟨rootShift (F265*265) 0x1de37886d776c14ee858f1340f5d51 875 3, 220, 227, 63, 65⟩)]
private theorem check265 : (certs265.all fun (r,w) => w.check (F265*r) S265) = true := by decide +kernel
private theorem sBound265 : T265 < (S265+1)^2 := by decide +kernel
private theorem matches265 : (certs265.map Prod.fst) = cores (exps265.map Prod.fst) := by decide +kernel
private theorem T_eq_265 : divProd 265 = T265 := by decide +kernel
private theorem fact_265_checked : F265*T265 = factorial 265 := by
  change F265*T265 = factFrom 1 0 (200+65)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_265 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 265) : factorial 265/Q+1 ≠ y^2 := by
  rw [T_eq_265] at hd
  exact exclude exps265 certs265 fact_265_checked (by decide +kernel) (by decide +kernel)
    sBound265 matches265 check265 hQ hd
private noncomputable def F266 : Nat := 0x10ec6c5aa469f9c4a78615be348ebb5b3b4cfd3c17addb4c9519b1d0b21ad2207e92b8ebbacc7aa1c40aa21bfd96ca936ade22d9c2d915d0c677f802b790596e08a928f55ae9b45c0bb2d54f6bcf1998abfe58d4736d66c024343e06df8d0336006b084f3db67a1c833e76507510c8968b84f4262cee5219ef911a99c5e33f0c088ac3d998070c07f2a470d1c6f395e996543403a7280b3c7f1b9ab45d56561268e7334b52d6f19e3a14ed73d5adeceac33962987237992e280000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T266 : Nat := 5006411536
private noncomputable def S266 : Nat := 70756
private noncomputable def exps266 : List (Nat × Nat) := [(2, 4), (7, 4), (19, 4)]
private noncomputable def certs266 : List (Nat × Gap) := [(1,⟨rootShift (F266*1) 0xf8eabe53e149f0e9c720ab3a23eef 867 3, 11213, 56012, 4866, 24307⟩), (19,⟨rootShift (F266*19) 0xe46bfff4ae4ca16e6e5ec3035a1c9 869 3, 9605, 44566, 13126, 60903⟩), (7,⟨rootShift (F266*7) 0xbc29ddc646fed9c3ea5a5311c1955 868 3, 59186, 62537, 42089, 44472⟩), (133,⟨rootShift (F266*133) 0xacabb36f48c87f7125ca65baff8d3 870 3, 50898, 61981, 9961, 12130⟩), (2,⟨rootShift (F266*2) 0xb002c8b5a3fae679241ef98b06517 867 3, 50602, 68953, 11471, 15631⟩), (38,⟨rootShift (F266*38) 0xa184c6a8e37ba1d44b7f826e87a8a 869 3, 443, 18662, 1242, 52321⟩), (14,⟨rootShift (F266*14) 0x850d3d3698cddebcc839f42a5df87 868 3, 41816, 63953, 19513, 29843⟩), (266,⟨rootShift (F266*266) 0xf431792d0c86916ffb5df27a34bc9 871 3, 11445, 39926, 8921, 31121⟩)]
private theorem check266 : (certs266.all fun (r,w) => w.check (F266*r) S266) = true := by decide +kernel
private theorem sBound266 : T266 < (S266+1)^2 := by decide +kernel
private theorem matches266 : (certs266.map Prod.fst) = cores (exps266.map Prod.fst) := by decide +kernel
private theorem T_eq_266 : divProd 266 = T266 := by decide +kernel
private theorem fact_266_checked : F266*T266 = factorial 266 := by
  change F266*T266 = factFrom 1 0 (200+66)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_266 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 266) : factorial 266/Q+1 ≠ y^2 := by
  rw [T_eq_266] at hd
  exact exclude exps266 certs266 fact_266_checked (by decide +kernel) (by decide +kernel)
    sBound266 matches266 check266 hQ hd
private noncomputable def F267 : Nat := 0x12ea043b65803c442363ae48bbea6f7997c6933adce96acd309f4accf687677083c4a96f0032cd25a73654d7153900576b02b759ff6dd4ac53f2ba4a6986b636695d80d02dfb1eaaba72c59d438a91a1cac4209425315e9107d3175ec221db41e888176e14f7b7996ed05bb81b57cd735b0afda975b3b5f3d014b37b2dfe69b7816f79016ead4f36b88354f416fbe475f15c79a7d1bbe29eb2da9c12cb75dd403f1ccab7b44fdd55026c2de56aa62d2a560c1fead83ad00e1c757f800000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T267 : Nat := 71289
private noncomputable def S267 : Nat := 267
private noncomputable def exps267 : List (Nat × Nat) := [(3, 2), (89, 2)]
private noncomputable def certs267 : List (Nat × Gap) := [(1,⟨rootShift (F267*1) 0x1d6e8a6be2c2427900423bb4ef9fc6 879 3, 77, 265, 34, 117⟩), (89,⟨rootShift (F267*89) 0x18f5471a20e98ed0f127fdc08574b7 882 3, 5, 6, 221, 265⟩), (3,⟨rootShift (F267*3) 0x10fe11b0f4dca50fe9ca113998249e 879 3, 16, 37, 109, 252⟩), (267,⟨rootShift (F267*267) 0x39a367a766e472144bec113ee2b50b 883 3, 121, 205, 85, 144⟩)]
private theorem check267 : (certs267.all fun (r,w) => w.check (F267*r) S267) = true := by decide +kernel
private theorem sBound267 : T267 < (S267+1)^2 := by decide +kernel
private theorem matches267 : (certs267.map Prod.fst) = cores (exps267.map Prod.fst) := by decide +kernel
private theorem T_eq_267 : divProd 267 = T267 := by decide +kernel
private theorem fact_267_checked : F267*T267 = factorial 267 := by
  change F267*T267 = factFrom 1 0 (200+67)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_267 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 267) : factorial 267/Q+1 ≠ y^2 := by
  rw [T_eq_267] at hd
  exact exclude exps267 certs267 fact_267_checked (by decide +kernel) (by decide +kernel)
    sBound267 matches267 check267 hQ hd
private noncomputable def F268 : Nat := 0x12c5f312143b4ab39eb867e826455ef0c1b47f473cef3126ffdc616c01ae4795c498ebd2431db8bfefebf51b3d9bae649154d3d198b4357b0a6d2a9fe469c49dd1b476763c2e3f11c11441539948647fffb15d8aa89bbf7838288a601a1974d48fa2a6a732f8e8a425f71e3e6a9bb50c6064570dab2d41e53630c6a1b537d85b02d59c48fee858e81864ab9cf8b7507df996f4f1563dda9cc844d433f1edc86e438bfa85d72da322e4bd37595160ff1d17d9fc230106d97d8dab4c780000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T268 : Nat := 19248832
private noncomputable def S268 : Nat := 4387
private noncomputable def exps268 : List (Nat × Nat) := [(2, 6), (67, 3)]
private noncomputable def certs268 : List (Nat × Gap) := [(1,⟨rootShift (F268*1) 0x1d8ac28ce39bad2609d9035c71f5b5 879 3, 1923, 4346, 50, 113⟩), (67,⟨rootShift (F268*67) 0x1cdf8165c55cfccfe59bf801075463 882 3, 29, 3703, 16, 2043⟩), (2,⟨rootShift (F268*2) 0x14e3adc95d46bf21f05c10f1a28269 879 3, 2500, 3841, 2761, 4242⟩), (134,⟨rootShift (F268*134) 0x146a9568feaaafd4f5317fe8580fc3 882 3, 1609, 3905, 1698, 4121⟩)]
private theorem check268 : (certs268.all fun (r,w) => w.check (F268*r) S268) = true := by decide +kernel
private theorem sBound268 : T268 < (S268+1)^2 := by decide +kernel
private theorem matches268 : (certs268.map Prod.fst) = cores (exps268.map Prod.fst) := by decide +kernel
private theorem T_eq_268 : divProd 268 = T268 := by decide +kernel
private theorem fact_268_checked : F268*T268 = factorial 268 := by
  change F268*T268 = factFrom 1 0 (200+68)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_268 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 268) : factorial 268/Q+1 ≠ y^2 := by
  rw [T_eq_268] at hd
  exact exclude exps268 certs268 fact_268_checked (by decide +kernel) (by decide +kernel)
    sBound268 matches268 check268 hQ hd
theorem band_259_269 {n Q y : Nat} (lo : 259 ≤ n) (hi : n < 269) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn259 : n=259
  · subst n; exact exclude_259 hQ hd
  by_cases hn260 : n=260
  · subst n; exact exclude_260 hQ hd
  by_cases hn261 : n=261
  · subst n; exact exclude_261 hQ hd
  by_cases hn262 : n=262
  · subst n; exact exclude_262 hQ hd
  by_cases hn263 : n=263
  · subst n; exact exclude_263 hQ hd
  by_cases hn264 : n=264
  · subst n; exact exclude_264 hQ hd
  by_cases hn265 : n=265
  · subst n; exact exclude_265 hQ hd
  by_cases hn266 : n=266
  · subst n; exact exclude_266 hQ hd
  by_cases hn267 : n=267
  · subst n; exact exclude_267 hQ hd
  by_cases hn268 : n=268
  · subst n; exact exclude_268 hQ hd
  omega

private noncomputable def F269 : Nat := 0x1589f602f64fcdd328629d10e0c6b7af1411dd4664d88301f96e621329c6ab18042d1e11ff2a6deb509d953966b5697bd8a0d5bd19a603db0084a3372e115c89bcacff28e3c86432d7e8c3fa50dd87743e05c7ed39b61f5387587d50c5f9c4636f22b219d5328573f2a1efc64712d0dea8e8a743c9ecbefa216642a8e059083ddd36c1dcdcdbe61f1b9aa2482af85bfce497b2db92fd1bdd40a2be01effa1ae50805ede84652978b24f55a6c7d26dbfa6a514470ce29d2907585f08e2eaa000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T269 : Nat := 269
private noncomputable def S269 : Nat := 16
private noncomputable def exps269 : List (Nat × Nat) := [(269, 1)]
private noncomputable def certs269 : List (Nat × Gap) := [(1,⟨rootShift (F269*1) 0x6e522b8c7f7a3898712244ca9dea8d 891 3, 3, 16, 1, 5⟩), (269,⟨rootShift (F269*269) 0x6b9f49bd3d5dfafdd86be9cd78c236 895 3, 1, 5, 3, 14⟩)]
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
private noncomputable def F270 : Nat := 0xf9741210799ed052addd4cafe96c08395a3e29f8e23a01206a8efdd4926bd86aa22e9dfca7ecf207fc1689bf4971331ec8075b00236ff8303e17d6e2d3219e259ffd55d71564b53fb55361212a9c6eb87a2cfb366eabbebc29b486f2d7913f49b2ac0e233b44a787a46e04ac4684a95b2a174bdebc7cda16a1bff6d6f0f6659b80599edb1dd004e8aeb64a978722e1bdaf21e22e288dcba2a59b3b434e6f436178b1be0b599bb294ffb44254060601e2d7f08dce1c7c63ddc0000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T270 : Nat := 28242953648100000000
private noncomputable def S270 : Nat := 5314410000
private noncomputable def exps270 : List (Nat × Nat) := [(2, 8), (3, 24), (5, 8)]
private noncomputable def certs270 : List (Nat × Gap) := [(1,⟨rootShift (F270*1) 0x40d598c1444b7ed29069bfa38b325 866 3, 3135877066, 4258071179, 876572777, 1190260077⟩), (5,⟨rootShift (F270*5) 0xe7f55dfef1f8428ea68068eee509b 868 3, 3092013377, 3201779332, 3907027716, 4045726543⟩), (3,⟨rootShift (F270*3) 0x95ba81f7dc7dbc6e4428a9891a932 867 3, 2879582565, 5085918794, 2599531814, 4591293151⟩), (15,⟨rootShift (F270*15) 0x85ebd92b94fe67dc1ed3206d8e6e1 868 3, 468829417, 4843006326, 105464788, 1089450911⟩), (2,⟨rootShift (F270*2) 0xb76117bbc88da1c21d40826b31913 867 3, 3794592599, 5010277610, 1012025823, 1336251571⟩), (10,⟨rootShift (F270*10) 0xa404f7a7b99232b1025877eb4244e 868 3, 1419551098, 4371879369, 578905721, 1782891776⟩), (6,⟨rootShift (F270*6) 0xd3bf86196cddfb9c79034069411e3 868 3, 1361942219, 1999937696, 2786009132, 4091102109⟩), (30,⟨rootShift (F270*30) 0xbd64aeea89bb25b702f16cb056e0c 869 3, 1188728927, 3790457294, 717847534, 2288974685⟩)]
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
private noncomputable def F271 : Nat := 0x17ded30a2c655544c1c3b9bd527b7a5521a8045021870ac052245ae4e8ce52612fb0d85145df4fad476983fe8b599094e685ce9fffcac249d744feba0927f1a40d7f610f9ae0773b70d3d0210b5a623bcd347c1f61735c1b9c010b716247dbab8a8c5d8d2d0c6b720da78330a7885446a305464eda6a456e48bfca641411eb683f86cd3cfb2c1bb9fda1915526cf1a41f67e3691e3984dbf65bfdbbf39aa178a4eb24236e8df4c3e8ec78164377aeece378f6c6f5c1acd81649e9e2632ab1adc000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T271 : Nat := 271
private noncomputable def S271 : Nat := 16
private noncomputable def exps271 : List (Nat × Nat) := [(271, 1)]
private noncomputable def certs271 : List (Nat × Gap) := [(1,⟨rootShift (F271*1) 0xd196f9cf778be42e93a5e97c73d86e 899 3, 13, 16, 9, 11⟩), (271,⟨rootShift (F271*271) 0xcbb4ec32cbd3f3870e0abfaea44cb1 903 3, 5, 16, 1, 3⟩)]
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
private noncomputable def F272 : Nat := 0x13d3e757f973622272f1164f1e04c87851bafb5be1808c5c9fc11dfca13820f24514f0d326c19d337311a774f5a60a203d2114ada4aa457311cc94302546888d5843df6c34341d0b6cca49c939446da2eb7989d81fa29ecb5082179f6f297f37fba4ab5d6610ac5fc791019dea3610df6789a7a3442123677728a7fdded9d327d8d6e2b62d421f1146c20462f75395a7215fe8c495373caf46d678475fbdd6f1bc691ef14acc7a574a96308f8427b8507df0f6449931d8a673a23339a99de400000000000000000000000000000000000000000000000000000000000000
private noncomputable def T272 : Nat := 1488827973632
private noncomputable def S272 : Nat := 1220175
private noncomputable def exps272 : List (Nat × Nat) := [(2, 20), (17, 5)]
private noncomputable def certs272 : List (Nat × Gap) := [(1,⟨rootShift (F272*1) 0x397dcfa95606917addb6889909dea5 887 3, 20635, 574077, 28743, 799646⟩), (17,⟨rootShift (F272*17) 0x37c65fc72609c12e3d4e3763a5c8a3 889 3, 23737, 1001040, 6338, 267287⟩), (2,⟨rootShift (F272*2) 0x28a7106810c369032baf460741d743 887 3, 531, 234889, 2425, 1072704⟩), (34,⟨rootShift (F272*34) 0x277055cdece1029aa2469ad9f62170 889 3, 443849, 588878, 717848, 952407⟩)]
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
private noncomputable def F273 : Nat := 0x16237af6bd2501ed0c6ea3cbba62f9127a82670e61bd20d7d31813642ab56ea3e3ce1e4d34f7774ef231f4dd0e1ebee95e13e58067c37a2b1b81d87a0000d5da9c450632b8ba9f27ead20d5414f9913043c8746d6dc99c7694c99e0e5dd0af79bf20158df4af3cb0c99a49d6af5ad277944c633d11dfc61c8ec132a4d811f7cd8c33ca1ff4b8290caa2116c7beaf6ed9ec9b188c2681462f5ffcd623c0c9884e38c4f0e4aaf9755aa66030a6aa21746dd4d0bb85dfd7339891448995ed2640000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T273 : Nat := 5554571841
private noncomputable def S273 : Nat := 74529
private noncomputable def exps273 : List (Nat × Nat) := [(3, 4), (7, 4), (13, 4)]
private noncomputable def certs273 : List (Nat × Gap) := [(1,⟨rootShift (F273*1) 0x6cd1091941119e612382fb401227f7 895 3, 4177, 7903, 39186, 74141⟩), (13,⟨rootShift (F273*13) 0x78b89b2d74c435263a535435ad2b78 897 3, 16, 61913, 9, 34826⟩), (7,⟨rootShift (F273*7) 0x5241f08421888a7b0a9305091d005f 896 3, 35009, 70268, 15544, 31199⟩), (91,⟨rootShift (F273*91) 0x5b41afb5836e3e720a84b1bc96b340 898 3, 20677, 67359, 7587, 24716⟩), (3,⟨rootShift (F273*3) 0x7da688b02153a82633e5e62d8a6125 896 3, 14127, 17341, 48961, 60100⟩), (39,⟨rootShift (F273*39) 0x45b2c85e2d73427a964b7bb5e0c99f 897 3, 8341, 40329, 15112, 73067⟩), (21,⟨rootShift (F273*21) 0x5efb9d356d0fc487325d0fcb07174c 897 3, 9752, 14569, 45041, 67289⟩), (273,⟨rootShift (F273*273) 0xd2bf80eeb879e57523e190a0627a1b 899 3, 30697, 53264, 32785, 56887⟩)]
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
private noncomputable def F274 : Nat := 0x1ac019d4af51bd1ef11cc08f97baeefae67f325f27d4edfa3af5273d42421c5667767765eb7a384ef58c0b386d1ac7dec63312e48c57f4aef60a0877522e89daffb765db09e25ddbc9307f0537a1a021780303d4abdc94ac30881941f0da7bcbc4a51daafcae71c38b87fe665df419c541bf07e17f358bfec48b8e63ddb1e6de1339cca9cab422b25eaaf86ebf0407a8d3ec1405d9c32460c2afb95f7dc762a7cf6c22817ba64d834cba965cc56f90ecf2b865cf5ad0e436b0f5bf37462e80ffba20000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T274 : Nat := 75076
private noncomputable def S274 : Nat := 274
private noncomputable def exps274 : List (Nat × Nat) := [(2, 2), (137, 2)]
private noncomputable def certs274 : List (Nat × Gap) := [(1,⟨rootShift (F274*1) 0x18bf8ebd8406aa028df10b3ec37f269 907 3, 158, 191, 91, 110⟩), (137,⟨rootShift (F274*137) 0x10ea44055fea97144d1a05b004733ea 910 3, 163, 205, 66, 83⟩), (2,⟨rootShift (F274*2) 0x117fea6d141dec0dd40b45dcac1fc1a 907 3, 46, 47, 231, 236⟩), (274,⟨rootShift (F274*274) 0x17ebeba5554b231bf06878d385f5334 911 3, 19, 268, 10, 141⟩)]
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
private noncomputable def F275 : Nat := 0x1a8e6317fccd2d22d48496b0c2a61cac96b55ce6208597fbe5a4ee1ba9036c1e6fd8409605407590261598e41a4c3b88cd96cdf5b184e425e4b1104136ad457cc2f8efad1465d46cc87cb732d3ecc5123bad6e41433035c8e6bb7708fcf4f7899bfcbb941597cb4f85a9200aedfc4a815907740774a96ab56086ce512390d904c26c0e20060bbeb129b5fe5b7acf62bc1bface52c773bfc7601c213d86959e6176059987b7526f258e9230554ce914bf128ba436aef0c5cc021296912e64864dfc80000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T275 : Nat := 20796875
private noncomputable def S275 : Nat := 4560
private noncomputable def exps275 : List (Nat × Nat) := [(5, 6), (11, 3)]
private noncomputable def certs275 : List (Nat × Gap) := [(1,⟨rootShift (F275*1) 0x18d6ae17e69c2d6ef17f010243469f4 907 3, 97, 265, 1593, 4352⟩), (11,⟨rootShift (F275*11) 0x1df4db4ffa45198332621d4adec15f5 909 3, 2311, 3570, 815, 1259⟩), (5,⟨rootShift (F275*5) 0x16376057a86fe33c60af38a754ebb56 908 3, 2059, 2625, 1597, 2036⟩), (55,⟨rootShift (F275*55) 0x1acb3be3ed06c13a40740097ba7df9f 910 3, 2329, 2446, 2966, 3115⟩)]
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
private noncomputable def F276 : Nat := 0x169977ca347893c0a04c56e01940683e571745d9c9602291bc008bf26d3c0b12c41ff242b5a4c8b50844411868a275f095f3a5afd61c4e7c3ac3498f9cc72a3d7ce2e613f4815a8c7cf5e48e384f49967afc856fbcc3916cc90a8039f614d1bcfe97a6ed59b460ea3eecbf1a492a16bce2fe359668f7c1ea0df3e76532916dbd5208d5aeb68a69005a07bc63a36d06acf9dd0f5a880300853417fd8c76d2c9111ff3025198a704786a63142ca94ca1fcc30334296509357e653b26c7b9750788e00000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T276 : Nat := 442032795979776
private noncomputable def S276 : Nat := 21024576
private noncomputable def exps276 : List (Nat × Nat) := [(2, 12), (3, 6), (23, 6)]
private noncomputable def certs276 : List (Nat × Gap) := [(1,⟨rootShift (F276*1) 0xd76708c3594ac570dfd5c8224637eb 899 3, 153525, 1360052, 2336813, 20701431⟩), (23,⟨rootShift (F276*23) 0xb3a8784a91e4b1e77d59628462cb40 901 3, 12588473, 14940828, 15388627, 18264235⟩), (3,⟨rootShift (F276*3) 0xf8b9b0f9f6e3864e65f8f041270405 900 3, 15792172, 20927529, 317765, 421097⟩), (69,⟨rootShift (F276*69) 0xcf73879d194bcf65739f720b52bfde 902 3, 1120965, 13202942, 714923, 8420501⟩), (2,⟨rootShift (F276*2) 0x98500370ca45c6e3de6f8f8176df39 899 3, 5312143, 6168028, 16112436, 18708449⟩), (46,⟨rootShift (F276*46) 0xfe132cb7fcd550ac43ce3b576de119 902 3, 10676518, 13711583, 14467649, 18580437⟩), (6,⟨rootShift (F276*6) 0xafe019524236f07d68dd996c61983f 900 3, 3964743, 20579162, 218189, 1132519⟩), (138,⟨rootShift (F276*138) 0x92b0b1c4f990b8acc1340495712650 902 3, 8197929, 17533382, 4151495, 8879041⟩)]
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
private noncomputable def F277 : Nat := 0x237d975755dcaafc68cda06ade3ebec72fc6b745d3cba38337e3a2373e2defd31b60c6850b661c9f822797933374ca085291a8c0e0d5a5eb1abfd8f8d55c6171a12c0e7d42c7bf4b877fc47e7ad140dba6797c039d39ad08954262ab70bf998abbf19737b8df9278eb048212b669b598ce96c6eaa44c4b8f49bd21db7d0d3143579f8028cfe458b77dd16b556d1804e341b5fe69dde39dfab32e8890ca058d674c624fa6ae3fc7a62eb51f4a78d48402ab2cbe2a3f5f8f701c897bcfb434f19651905d4bfe00000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T277 : Nat := 277
private noncomputable def S277 : Nat := 16
private noncomputable def exps277 : List (Nat × Nat) := [(277, 1)]
private noncomputable def certs277 : List (Nat × Gap) := [(1,⟨rootShift (F277*1) 0x55f18d433ff6487836e05f234b0792f 923 3, 2, 13, 1, 6⟩), (277,⟨rootShift (F277*277) 0x529f1f3f880f619e1cf23cb71a18222 927 3, 0, 1, 1, 16⟩)]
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
private noncomputable def F278 : Nat := 0x235ce8c0eba7628b27f73f2656ffe69c1c4428ccf16c0eaa57eb1a43efaeb1439d1f0bca8d3318d62fbac9ad6064b6e37543c8606a27c1de499e01a16090899c805cb4314cab671ffa1e9e08277f76f4a4f47170435603e4a374cb4b0dcf7c715f2e6b64a4dec497cadce50ef6379a3d1783d1405be133587112179b28cd9afc318d6e33b733a3e88edca31ec9b5667b4d721dba859be45147b7931fec49ad200533ea11d274f5e51fce41401319bca10c2ba938d4533ece8e9f16fdebbb330533cd8b012100000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T278 : Nat := 77284
private noncomputable def S278 : Nat := 278
private noncomputable def exps278 : List (Nat × Nat) := [(2, 2), (139, 2)]
private noncomputable def certs278 : List (Nat × Gap) := [(1,⟨rootShift (F278*1) 0x56193ae2af43682043c9778039414f5 923 3, 61, 121, 121, 240⟩), (139,⟨rootShift (F278*139) 0x74d83424726427c79275efc44563526 927 3, 104, 241, 41, 95⟩), (2,⟨rootShift (F278*2) 0x79c301a53ed5465083b6a730213b95a 924 3, 61, 275, 2, 9⟩), (278,⟨rootShift (F278*278) 0x529f1f3f880f619e1cf23cb71a18222 927 3, 2, 69, 7, 241⟩)]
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

private noncomputable def F279 : Nat := 0x231c214d675fd9bfef4f80fd44bb9fa98bcca87e6a1948414e1a906d34448b5527d5b8b12c56a504358ecca26d71af50937557ba1a614bb35dff3ee5e942e955f58f2bb9b9072eadc36407f25d24eff23d43958e65a482bed52d428fe72e3caa31551d70dd77a0834a19aa66f9401818ecf895d5202a82a0095631ce7139bde788d70544b8566f228efd9c2cb8f08cb34a1467c6a5ea55ab22d206588b43382d90836eecadfc214cca68c13aa0881824d7d4140461a8d68c41f901d780d8d7003c3ba14c2400000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T279 : Nat := 21717639
private noncomputable def S279 : Nat := 4660
private noncomputable def exps279 : List (Nat × Nat) := [(3, 6), (31, 3)]
private noncomputable def certs279 : List (Nat × Gap) := [(1,⟨rootShift (F279*1) 0x566883d8731de4d12fc59651b88a4b0 923 3, 667, 1616, 1729, 4189⟩), (31,⟨rootShift (F279*31) 0x7c27b1ba75d81491484fbeb882035ce 926 3, 1998, 3637, 1063, 1935⟩), (3,⟨rootShift (F279*3) 0x63c692132404a30df9d99161e0d6e88 924 3, 505, 1561, 1021, 3156⟩), (93,⟨rootShift (F279*93) 0x47ae530df7ec628593fd88ce04b2cf5 926 3, 1322, 1739, 2495, 3282⟩)]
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
private noncomputable def F280 : Nat := 0x18457d6e323fef519f2b11076ffa227c8b12f47c556839c2afc902618ce341cd557c9e1cd1320b9a671140bbabaf7038c584f19b2672cf627fd367693b9f18a952ee4b79383995fc83a59bcfb5089e8561ee21f9e389905981bc7bb4ed50d6a683368fa33b3c8a1a0811db4ddbb24de10e9fe4c07d4e1c819a9c653372a96cd49784d3c6b07a490a591ff84399b907ec66ff9ea4be08c72a594990d0e2086a2ce94ec58dac8546323d50f9194544f69cd14b30006347ad9c81ed91f61ce3eecf91291fa000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T280 : Nat := 37780199833600000000
private noncomputable def S280 : Nat := 6146560000
private noncomputable def exps280 : List (Nat × Nat) := [(2, 24), (5, 8), (7, 8)]
private noncomputable def certs280 : List (Nat × Gap) := [(1,⟨rootShift (F280*1) 0x19fb3b78de615bb52117ca524614163 907 3, 3397787399, 3956607961, 4694343029, 5466402932⟩), (7,⟨rootShift (F280*7) 0x13a3dbe987ae1ff76cb5808eca4a672 908 3, 2394849154, 3832692911, 1956905569, 3131812327⟩), (5,⟨rootShift (F280*5) 0x173d0b044e64ad3cae63f803965e03b 908 3, 118195741, 6102676757, 4788664, 247248067⟩), (35,⟨rootShift (F280*35) 0x11910dc7dbe663327d9c65c7eebe181 909 3, 914218866, 5442933313, 404622199, 2408976371⟩), (2,⟨rootShift (F280*2) 0x125f21a822fad270eba50b0ea0a1aec 907 3, 986487287, 2247947746, 2338554405, 5328956767⟩), (14,⟨rootShift (F280*14) 0x1bc6776826464eaf8500fb7c94f2052 909 3, 2301722723, 4028877763, 1219708188, 2134946641⟩), (10,⟨rootShift (F280*10) 0x106e9bd1e0cb401a64a16752e11d193 908 3, 4875344318, 5846228983, 405406187, 486139490⟩), (70,⟨rootShift (F280*70) 0x18d7cb658d7242bfaa5a75fa30292fc 910 3, 187518622, 5219852091, 111837467, 3113157668⟩)]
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
private noncomputable def F281 : Nat := 0x31b5a78fe1c6ca821363065bb064c19e7e981ff31578474eb068cf82ca695e4b84b269667039994f2d2e7c12874fefef1cdb98f6b8bbc2fa110176e9798ace916a7f5d9a7855700d939f3709b548e6e49776127a39f7e6a798b8ed11c2f38715d8c3f8220826f07a3787ec17565add4d76b4c4678b7d3b2c787db44914597333000e833820a7d57d9a191c5d69ffc93d545408ffad4a5026dc273526e35d38d242b958e07617c332c68a66de54450607f572c1275e7d177e688561c287d1de00a459a6e8131b0563a000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T281 : Nat := 281
private noncomputable def S281 : Nat := 16
private noncomputable def exps281 : List (Nat × Nat) := [(281, 1)]
private noncomputable def certs281 : List (Nat × Gap) := [(1,⟨rootShift (F281*1) 0x12279ca403809586d5de31d36f522346 939 3, 1, 15, 1, 14⟩), (281,⟨rootShift (F281*281) 0x11540d6f84dd0d477d15be3932d39716 943 3, 8, 13, 5, 8⟩)]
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
private noncomputable def F282 : Nat := 0x28d2110765ff6b6213c6d46011648570451e32efdf2fba47346da6c81bd9e9121b2d8db5e09fffe73e5a422176e8695c3613c0e7cf21c92bdc632ea20410acdf424ffc6dd5f5359a262504126a30aca222da52b1b0b02f4d7413c160c412bef1af640420259627c73a01edd2e82cc2bcbcb7863beba0e7696ac33491687a23eb1c004a8e8cddc39ab13c7e1d5625b25e6ae53af1e5ee917b5f19a1c7823d5d1d3dde0f35bf4d0e6ce2180186bcce8d76c39a7549ffe71f13a6a95db38232433b38459bdd71270400000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T282 : Nat := 6324066576
private noncomputable def S282 : Nat := 79524
private noncomputable def exps282 : List (Nat × Nat) := [(2, 4), (3, 4), (47, 4)]
private noncomputable def certs282 : List (Nat × Gap) := [(1,⟨rootShift (F282*1) 0xa045e46ec7740892a88456c3fc2e571 931 3, 38815, 41117, 73128, 77465⟩), (47,⟨rootShift (F282*47) 0xbb069961e376c8fdc6325370caa717c 934 3, 58534, 73583, 12221, 15363⟩), (3,⟨rootShift (F282*3) 0xb9113d1e784948d92509efeb36d64e4 932 3, 1189, 30811, 2909, 75382⟩), (141,⟨rootShift (F282*141) 0xd7f571b81721d5054be9abe82d6b6e0 935 3, 50733, 50870, 31847, 31933⟩), (2,⟨rootShift (F282*2) 0xe2a907b98de20ffd6a1bcaac58ac203 932 3, 7004, 22697, 17961, 58204⟩), (94,⟨rootShift (F282*94) 0x843f4839d7cee7b9205fbb72b02533a 934 3, 4851, 21445, 15556, 68769⟩), (6,⟨rootShift (F282*6) 0x82dcc44c6f9b54f63e34fd8549fcc78 932 3, 15938, 62795, 13723, 54068⟩), (282,⟨rootShift (F282*282) 0x98b4b666c2dc0505fe4f9c580fe8a37 935 3, 67002, 67331, 46433, 46661⟩)]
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
private noncomputable def F283 : Nat := 0x3c1b0f2cff14a7982b84fa0e1956b404ae3ddc91a1f3c0e86b599af8bad24b9dfbe0e16576ae0519363776d13f506db2f4ba9e0241fa378ef153ef51e9901028dfef24a3e883fe4eca80c142630cb7fe620b29f37ddb790aa1af89d63be30954306b6424d62f654126e8ff3d6fd03a19cc0a2e82db2f59ee9368ae5f64f4f044a88f8c357bac2f29b0b560c60b4ce1c981d8e42975fe1cce1cae004a976615d66be1b030d78a576b830414c5cf90bd7cdb8dd300a445ecca3e4d56e680cd881872b8ceca1829ea1227d44000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T283 : Nat := 283
private noncomputable def S283 : Nat := 16
private noncomputable def exps283 : List (Nat × Nat) := [(283, 1)]
private noncomputable def certs283 : List (Nat × Gap) := [(1,⟨rootShift (F283*1) 0x210537f5f655396e8d774b5ebaedb1f7 947 3, 5, 7, 8, 11⟩), (283,⟨rootShift (F283*283) 0x3ecfbbe7fc0dda06205f066c61c2e6e5 952 3, 11, 16, 9, 13⟩)]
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
private noncomputable def F284 : Nat := 0x35fd2fe90a17bb8f704511283d5b08620d66d88197eba7d7b972f7fab03d538330f5df54b046fe8950be6383bc598294746dbb9559e2bbef27afcad40334df225409d81680eb90fd97fbcd88f97228d986bc7b339576116a30d82d66649d6a094c595a4ee50de12bd8666ff48e7bc2a2d39cdffd48b6b1facf7744849c4b95716b7ab16f5e1311d5b7a91097138b98afb81fe7ceb4d70c8486701cb3557641a00c662b6360c2f42dfd8772fec51b6084770117b8aab68e8292dd4fd598d165e1a72fd3cc2078871743ec00000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T284 : Nat := 22906304
private noncomputable def S284 : Nat := 4786
private noncomputable def exps284 : List (Nat × Nat) := [(2, 6), (71, 3)]
private noncomputable def certs284 : List (Nat × Gap) := [(1,⟨rootShift (F284*1) 0x116b9d1d56e7d777b2fa5ac80f1d0e09 943 3, 970, 2321, 1441, 3448⟩), (71,⟨rootShift (F284*71) 0x108a11f9ff4413ab4c7f6d06b874608a 946 3, 3211, 4748, 750, 1109⟩), (2,⟨rootShift (F284*2) 0x18a2d8a1c4f676906a194a25109a6746 944 3, 1499, 3299, 1250, 2751⟩), (142,⟨rootShift (F284*142) 0x2ec7c251d066ab288449b0a6d6c0c8c2 947 3, 223, 3864, 55, 953⟩)]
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
private noncomputable def F285 : Nat := 0x356c35fa425e324e535b6cfeb871a6ffe13063578fbd70c9e9f9cb38e45096303736c443ec12ebd326605e3fa4a4c9a928b0abec44dc1fe60354c4e5be61af3a4520f7c12158088fa19b45d15e5e621875bd282287d844945560bf6342f71c1ce6d919aa8a19fdb96b8810ec55b0fc9902665b2f31a254ccd5790c55dfc8c702b7adebefd339387b12a01fd5f126c71c4b3c63e1b973865a90e2e0a2096395539ee0fb74c97ff6e3f7a2ad1915be16fe6b0b7c85dd9a4f63a26c43ebc13d73849f19c05ec23ee58da90000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T285 : Nat := 6597500625
private noncomputable def S285 : Nat := 81225
private noncomputable def exps285 : List (Nat × Nat) := [(3, 4), (5, 4), (19, 4)]
private noncomputable def certs285 : List (Nat × Gap) := [(1,⟨rootShift (F285*1) 0x11833051dbd13638a138b357a8d65eb9 943 3, 5701, 80314, 2269, 31965⟩), (19,⟨rootShift (F285*19) 0x10120e5fb38d4d9e24583e9209f9eb4a 945 3, 15382, 19291, 49719, 62354⟩), (5,⟨rootShift (F285*5) 0x1f53c5973f392feed76d0051a87c99da 945 3, 17928, 39971, 23387, 52142⟩), (95,⟨rootShift (F285*95) 0x397ee50d63289d8edf88ca4c3c964be5 947 3, 12827, 14396, 70152, 78733⟩), (3,⟨rootShift (F285*3) 0x1438bd8eee45268a1db6f1552acd5601 944 3, 299, 834, 28984, 80845⟩), (57,⟨rootShift (F285*57) 0x128e80bab2778a0e431d8c4e73a0465d 946 3, 45667, 52732, 31815, 36737⟩), (15,⟨rootShift (F285*15) 0x121637a980719da6b2a27afa645bf56f 945 3, 9673, 31051, 18770, 60253⟩), (285,⟨rootShift (F285*285) 0x2131f534da786860d16beb0baf8102aa 947 3, 64732, 81225, 6421, 8057⟩)]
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
private noncomputable def F286 : Nat := 0x3ada51b47947149ccd40ea6db4959bb435ce88276525476e7b5d292cd1473dc9c02bfd6b796d311b8aa4c3563565fd1599cce41f73fdb8b0fd5d7a2f85e6bececbc41dd9ec2ae83a0f3cda08f345b3224e4ee510eabe3396fe636addfe75f8117d64bf14894a85c3325568c5441da552fcf4f1e3a823ca5485a62225ba8b6a2e559366168f7fe5da4504d60f11cd3d1280e24e6eb892e6abdfcb0038c409ebdf57f45999b0c37669f04b0cddd8661902c4d3535d423f83c923b21aa96a0ea4e39939d6aa68ec6bafc21ae000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T286 : Nat := 6690585616
private noncomputable def S286 : Nat := 81796
private noncomputable def exps286 : List (Nat × Nat) := [(2, 4), (11, 4), (13, 4)]
private noncomputable def certs286 : List (Nat × Gap) := [(1,⟨rootShift (F286*1) 0x215eb91fd771d8e25204650729482a7b 947 3, 55843, 73913, 21920, 29013⟩), (13,⟨rootShift (F286*13) 0x25054ce77003a99e5658c8c418373f9e 949 3, 56999, 75458, 8961, 11863⟩), (11,⟨rootShift (F286*11) 0x283ee9695929fac0644ecf5d52ffea65 949 3, 2246, 22083, 8001, 78667⟩), (143,⟨rootShift (F286*143) 0x2ca60dea2604e634f81e161157112629 951 3, 7071, 18226, 28819, 74283⟩), (2,⟨rootShift (F286*2) 0x2f313c242ffa2c8e4e205a82f1250bf3 948 3, 8684, 51027, 12643, 74290⟩), (26,⟨rootShift (F286*26) 0x345aed40c40152b2cd3feea6b14fe49f 950 3, 68345, 71823, 40107, 42148⟩), (22,⟨rootShift (F286*22) 0x38ea847e0a1f73e9a22642b2e2e8e0cf 950 3, 9100, 54183, 7747, 46127⟩), (286,⟨rootShift (F286*286) 0x3f2489b2e8d0c74810e293a54018c878 952 3, 51310, 53041, 63641, 65788⟩)]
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
private noncomputable def F287 : Nat := 0x51c6d546601c31ce4ccdfa48c4854ec3af72a2cd8edafde4840cf762c0d8b9a53012e2e038d865673efc805e0d7cf99e590fdc141a3e17a11a7ee8101753ff2c2a056bc9a39164ad5548eba7d8e9bd2a1f5b9787138d1f8ae31d59c77f95c39565074af81b6934d3751a698004dbfb48dad9d1731571fcd277a531c25b239b5a3a293109630b5d0b497f1c08b9916db8cb79ec4301a5cce731c4236db55994fd41e593c90f7b13f29e023e958d1a1e5a87f7235ffa0c90d242f4cc324e7204c6085b67edabb8616a50b32ba6120000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T287 : Nat := 82369
private noncomputable def S287 : Nat := 287
private noncomputable def exps287 : List (Nat × Nat) := [(7, 2), (41, 2)]
private noncomputable def certs287 : List (Nat × Gap) := [(1,⟨rootShift (F287*1) 0x713c75e94e98129fcb9963dbccb797c1 960 3, 178, 241, 65, 88⟩), (41,⟨rootShift (F287*41) 0x46bcf2a0e53b2c465a502222c440618a 962 3, 17, 29, 163, 278⟩), (7,⟨rootShift (F287*7) 0x5599376a04215ce7855fbdb2258ddba2 961 3, 61, 116, 132, 251⟩), (287,⟨rootShift (F287*287) 0xd5e44faaa82cfd7de0e3450bc9925f02 964 3, 208, 263, 87, 110⟩)]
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
private noncomputable def F288 : Nat := 0x280ef1049d129fae97ac47c635b184e51982e5224520999238ffed7cd6ae1b1969fcaac6186d073a98e2a96c0c1eee809e3c49047c644e49fdea9013586944760f654bcf1b4a3168f0c1849bf313da8b41cec682e259e5d7d568f91d4163c2401ee1fcd379ff6328870a6b6142fd172af53913c38efbd90723bea30698256d1a95d2b355b55dfc323286df90073bf1f76a3c94ce5abac004f3d1baa20f756e5d06cb6759c9e3c39c8b471c212e4f254706191196fa00c50cef0e32552190e623735836302e2873b14b57e312000000000000000000000000000000000000000000000000000000000000
private noncomputable def T288 : Nat := 13631146639813244878848
private noncomputable def S288 : Nat := 116752501642
private noncomputable def exps288 : List (Nat × Nat) := [(2, 45), (3, 18)]
private noncomputable def certs288 : List (Nat × Gap) := [(1,⟨rootShift (F288*1) 0xa1ca663d91ccae3bd7069734dcdc2b4 935 3, 12008380391, 20952197788, 56440357388, 98477021273⟩), (3,⟨rootShift (F288*3) 0xbad1d91a6bc2d6b43c78bb99e6e9688 936 3, 54200061919, 87769084094, 53213896603, 86172133399⟩), (2,⟨rootShift (F288*2) 0xe4ce764e32aa71133c610c34a326144 936 3, 58107122698, 71240203013, 60520429007, 74198952705⟩), (6,⟨rootShift (F288*6) 0x8419fb4231d52ce5b93af4c7051dd40 936 3, 70595830420, 72759733461, 108444464841, 111768504035⟩)]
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

private noncomputable def F289 : Nat := 0x6cd3bba4454f18294d5b3fe484e218c035429a5cc0b15ef44c70459e96835379fa0a640e5366172223b038ee29ed47c28cffcc2512e362d1d003a3c223589ca871fc4532b12e6d05333d9950f5444d6092ab391d785ef8a5cf573445f20d63381e53f9d37b9f16d28f726d451f9596845fe4d44e56ed297a4e263dee3b16bb62a02eff83d776263fd8b4d6ebba0af9c348d688a625acf8dd38276d228676fe05e0d43a4b43a38751cd73ef3c46d56df8e541012fa9c5946c2c4456fc61032ca5ca5a252ebe6a1b75623e8862dba40400000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T289 : Nat := 4913
private noncomputable def S289 : Nat := 70
private noncomputable def exps289 : List (Nat × Nat) := [(17, 3)]
private noncomputable def certs289 : List (Nat × Gap) := [(1,⟨rootShift (F289*1) 0xc451901ee83a20b83d63eb73b83135dd 970 3, 37, 54, 24, 35⟩), (17,⟨rootShift (F289*17) 0x17ce9fedea814d11b9d50f0479b3743da 972 3, 35, 38, 47, 51⟩)]
private theorem check289 : (certs289.all fun (r,w) => w.check (F289*r) S289) = true := by decide +kernel
private theorem sBound289 : T289 < (S289+1)^2 := by decide +kernel
private theorem matches289 : (certs289.map Prod.fst) = cores (exps289.map Prod.fst) := by decide +kernel
private theorem T_eq_289 : divProd 289 = T289 := by decide +kernel
private theorem fact_289_checked : F289*T289 = factorial 289 := by
  change F289*T289 = factFrom 1 0 (200+89)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_289 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 289) : factorial 289/Q+1 ≠ y^2 := by
  rw [T_eq_289] at hd
  exact exclude exps289 certs289 fact_289_checked (by decide +kernel) (by decide +kernel)
    sBound289 matches289 check289 hQ hd
private noncomputable def F290 : Nat := 0x59cb63e4a2983cedaa698c11b3627cc07a59a4b1dbfe419bc3d4e4f4893eba09d41c5c1da0d1a82de68147ab71c3331682a709ce7e906dd62608541868d223560e7591f1ef95bdbdfce9b1f16920e4199adea23b50209118d9b175911f1d4f2dc0d38fb5b904f953720253775880cde9f458a3fac97b8547d4c403a5180d9b1bc2a5800544073dfb495fde6b6284799d7bff7a23616bfb1ba7c146640ab494d65a1b4b41bcca689125235e7c6a58b64c4d7e4fdeaec41fc236fcf84cf2fb18568068c40936e981d0fa7bcecbfc080000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T290 : Nat := 7072810000
private noncomputable def S290 : Nat := 84100
private noncomputable def exps290 : List (Nat × Nat) := [(2, 4), (5, 4), (29, 4)]
private noncomputable def certs290 : List (Nat × Gap) := [(1,⟨rootShift (F290*1) 0xd82003169975ab5bff2e59fa4dcb4892 964 3, 14721, 52558, 20164, 71991⟩), (29,⟨rootShift (F290*29) 0xa0889d9acbc707ed53a8c0640d363cdd 966 3, 2107, 2658, 64774, 81713⟩), (5,⟨rootShift (F290*5) 0xc14ee0dfb77c15b43376dd4efd69ac3b 965 3, 33811, 83429, 1185, 2924⟩), (145,⟨rootShift (F290*145) 0x8f95ee348d908aa12c24be1379809c9c 967 3, 44316, 78661, 11089, 19683⟩), (2,⟨rootShift (F290*2) 0x98d2d0014b1c8cc9e31549296397f493 964 3, 40861, 65412, 46325, 74159⟩), (58,⟨rootShift (F290*58) 0xe30764265c012790133373db15c8c051 967 3, 25097, 76075, 2785, 8442⟩), (10,⟨rootShift (F290*10) 0x88b081decf12680c7115957edd07bf53 965 3, 1640, 4049, 33009, 81496⟩), (290,⟨rootShift (F290*290) 0xcb0f9056b212a06a03dd079ea4a048e0 968 3, 7673, 70277, 6434, 58929⟩)]
private theorem check290 : (certs290.all fun (r,w) => w.check (F290*r) S290) = true := by decide +kernel
private theorem sBound290 : T290 < (S290+1)^2 := by decide +kernel
private theorem matches290 : (certs290.map Prod.fst) = cores (exps290.map Prod.fst) := by decide +kernel
private theorem T_eq_290 : divProd 290 = T290 := by decide +kernel
private theorem fact_290_checked : F290*T290 = factorial 290 := by
  change F290*T290 = factFrom 1 0 (200+90)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_290 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 290) : factorial 290/Q+1 ≠ y^2 := by
  rw [T_eq_290] at hd
  exact exclude exps290 certs290 fact_290_checked (by decide +kernel) (by decide +kernel)
    sBound290 matches290 check290 hQ hd
private noncomputable def F291 : Nat := 0x8215e1bbc7b3a909e71fc62c0b5d62775be5d254b5e0db72bdac9d29feb4310fff5ca3510ea3391ca3b109f476ac39cf8a5476e8aa23e15ac8e00a97fe671adb8f94d3ec52543e8ada95e323e3c843e39bad3a41930eef78e3df56858e3402acd3e43a4e3f8b54ff9ac9db923499ff483fc4bb3ca246e86ad1a5717798eecc96fd26df77cb6bb2fec100d5c3b52a815fb96078d289885efea46676f383fd6a0812001709710565eb531078539e273bd21c9702bce7cb3b0a2a12eaf9ddf7d289ef106797503897cbb163b281395635e5800000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T291 : Nat := 84681
private noncomputable def S291 : Nat := 291
private noncomputable def exps291 : List (Nat × Nat) := [(3, 2), (97, 2)]
private noncomputable def certs291 : List (Nat × Gap) := [(1,⟨rootShift (F291*1) 0x1671ffad056e539dca0cbbdb0709bba9b 976 3, 107, 248, 85, 197⟩), (97,⟨rootShift (F291*97) 0x2476af37e8609f100f8135cc7117c458d 979 3, 13, 162, 11, 137⟩), (3,⟨rootShift (F291*3) 0x19eae867a51b6368aca1c3cb089112b36 977 3, 123, 133, 160, 173⟩), (291,⟨rootShift (F291*291) 0x2a1ac3e14985dbf4bfaf6a2eb17619f2f 980 3, 156, 253, 37, 60⟩)]
private theorem check291 : (certs291.all fun (r,w) => w.check (F291*r) S291) = true := by decide +kernel
private theorem sBound291 : T291 < (S291+1)^2 := by decide +kernel
private theorem matches291 : (certs291.map Prod.fst) = cores (exps291.map Prod.fst) := by decide +kernel
private theorem T_eq_291 : divProd 291 = T291 := by decide +kernel
private theorem fact_291_checked : F291*T291 = factorial 291 := by
  change F291*T291 = factFrom 1 0 (200+91)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_291 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 291) : factorial 291/Q+1 ≠ y^2 := by
  rw [T_eq_291] at hd
  exact exclude exps291 certs291 fact_291_checked (by decide +kernel) (by decide +kernel)
    sBound291 matches291 check291 hQ hd
private noncomputable def F292 : Nat := 0x81322d6137f527b320aece65d7271873cf855584fe31cb33215c8542454fe5a76e24ecbe97e87a6c7ac8b29434c7cb27617c13de345caff3acf75256f2cfef882edde84bbac4784d523a31d9efff3b0ac61edd8ab4300365f94d0de47f87dc7a50de91a3659541d5cdebe98a95dcfac0e1eba9f8bbc4de26aa6fa3e455ed30bd49d6af687d1dc5e899f78968f5b9cb5d391d79327f2ec2f6817fab497de259909274285d961b2660d7dc9ab76c70fcd0590691d3101644a31bb158ec08e3b228b9fb8f86162ab4ff928ba2b6a1689977980000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T292 : Nat := 24897088
private noncomputable def S292 : Nat := 4989
private noncomputable def exps292 : List (Nat × Nat) := [(2, 6), (73, 3)]
private noncomputable def certs292 : List (Nat × Gap) := [(1,⟨rootShift (F292*1) 0x1685be93395a78da271d7e0a67d4fba5e 976 3, 3938, 4173, 4491, 4759⟩), (73,⟨rootShift (F292*73) 0x2a2d44fd27d1f993fdf94d721d61d07a7 979 3, 1209, 2224, 1639, 3015⟩), (2,⟨rootShift (F292*2) 0x1fd9fe7530c075a3911354513ba510586 977 3, 1442, 2335, 1857, 3007⟩), (146,⟨rootShift (F292*146) 0x3ba5a51b338f97c8a7d427d51a6d82740 980 3, 2888, 3555, 3715, 4573⟩)]
private theorem check292 : (certs292.all fun (r,w) => w.check (F292*r) S292) = true := by decide +kernel
private theorem sBound292 : T292 < (S292+1)^2 := by decide +kernel
private theorem matches292 : (certs292.map Prod.fst) = cores (exps292.map Prod.fst) := by decide +kernel
private theorem T_eq_292 : divProd 292 = T292 := by decide +kernel
private theorem fact_292_checked : F292*T292 = factorial 292 := by
  change F292*T292 = factFrom 1 0 (200+92)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_292 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 292) : factorial 292/Q+1 ≠ y^2 := by
  rw [T_eq_292] at hd
  exact exclude exps292 certs292 fact_292_checked (by decide +kernel) (by decide +kernel)
    sBound292 matches292 check292 hQ hd
private noncomputable def F293 : Nat := 0xbfb97c903e888605263ef0c9e89fa41d3263cb480f31581db520babff778201b2de77b3419514e16b5d88f6407f04275c57e1f42d61fd0db01fc7858882dbb23cd9eadfe4b9d994fac475ca4fc92f7b7cdc0633f1ac3a537068c8d1f0791d75b22bcbdcb649a15f5fe68b82ef8c3713c167316d8ddf356b40c9a128c33546fbd52907f06f4f59c069c65f351ba71126e2c27413003f51e71cbedfba99c37936e1719b0bbdb6673bca42dbf37b5048ee7d630cc0c20e62fa4b5b336e7ab74178d4878b3fd592aa9dfa8d247fb79b8878815d876000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T293 : Nat := 293
private noncomputable def S293 : Nat := 17
private noncomputable def exps293 : List (Nat × Nat) := [(293, 1)]
private noncomputable def certs293 : List (Nat × Gap) := [(1,⟨rootShift (F293*1) 0x49f432d46fe7687738104faf8b30c538e 988 3, 8, 17, 1, 2⟩), (293,⟨rootShift (F293*293) 0x45207e5ba685fa8b551a123c451f605d8 992 3, 1, 4, 4, 15⟩)]
private theorem check293 : (certs293.all fun (r,w) => w.check (F293*r) S293) = true := by decide +kernel
private theorem sBound293 : T293 < (S293+1)^2 := by decide +kernel
private theorem matches293 : (certs293.map Prod.fst) = cores (exps293.map Prod.fst) := by decide +kernel
private theorem T_eq_293 : divProd 293 = T293 := by decide +kernel
private theorem fact_293_checked : F293*T293 = factorial 293 := by
  change F293*T293 = factFrom 1 0 (200+93)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_293 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 293) : factorial 293/Q+1 ≠ y^2 := by
  rw [T_eq_293] at hd
  exact exclude exps293 certs293 fact_293_checked (by decide +kernel) (by decide +kernel)
    sBound293 matches293 check293 hQ hd
private noncomputable def F294 : Nat := 0x6dd78fa3c8e92822a6ddc4a53d7e5cf8e9442db6052c8fe9778a27fd715f44cf89339353f2fd155c8fdaf5f1b8ffbb6457e2f16899c23e2fddd220c5a7c6876f7720798b169cf279afecb2379075e79d100dd57458f0793d0cd3587c438cbc116ed2f051f8ca4c29cf9dc3348f791a08c888f9c316e6af1d8c2987d098b6df5a566d399bba0bf52c022e4468f3174f0743b9d71e92f906013878c07c05569d85aea9072a8944003eb8c08ec41821be3486008b0272fce673f9cc2e72b070205259ab9e5f6fcfff9b1412f7b3abecbed00000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T294 : Nat := 645779095649856
private noncomputable def S294 : Nat := 25412184
private noncomputable def exps294 : List (Nat × Nat) := [(2, 6), (3, 6), (7, 12)]
private noncomputable def certs294 : List (Nat × Gap) := [(1,⟨rootShift (F294*1) 0x186d1a98ca5cad5027f96a3e35a5aca77 972 3, 1419403, 1633544, 20685127, 23805829⟩), (7,⟨rootShift (F294*7) 0x1276e6f8eddf290da8373a5918ed393d9 973 3, 5556586, 9514221, 9693843, 16598207⟩), (3,⟨rootShift (F294*3) 0x1c347661ff6409416ee58d909c3a4b95a 973 3, 6478198, 24637465, 269109, 1023458⟩), (21,⟨rootShift (F294*21) 0x155228141815548a90da89f8b70a92b6f 974 3, 10899442, 24209689, 5322699, 11822705⟩), (2,⟨rootShift (F294*2) 0x11459cb6f7495b959700845bc6fc8410f 972 3, 3418449, 12762386, 3455915, 12902261⟩), (14,⟨rootShift (F294*14) 0x1a1cd968720cfbd3d997c30ce4d52c83e 974 3, 6847564, 25079231, 371883, 1362023⟩), (6,⟨rootShift (F294*6) 0x13f1a350a973dac44bb026f79939d0cd9 973 3, 1980146, 21782585, 2172295, 23896319⟩), (42,⟨rootShift (F294*42) 0x1e26ffc04b1fe52380cca02939750f3ef 975 3, 7522894, 13118483, 13345399, 23271814⟩)]
private theorem check294 : (certs294.all fun (r,w) => w.check (F294*r) S294) = true := by decide +kernel
private theorem sBound294 : T294 < (S294+1)^2 := by decide +kernel
private theorem matches294 : (certs294.map Prod.fst) = cores (exps294.map Prod.fst) := by decide +kernel
private theorem T_eq_294 : divProd 294 = T294 := by decide +kernel
private theorem fact_294_checked : F294*T294 = factorial 294 := by
  change F294*T294 = factFrom 1 0 (200+94)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_294 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 294) : factorial 294/Q+1 ≠ y^2 := by
  rw [T_eq_294] at hd
  exact exclude exps294 certs294 fact_294_checked (by decide +kernel) (by decide +kernel)
    sBound294 matches294 check294 hQ hd
private noncomputable def F295 : Nat := 0xdab0ded60622ae82cbb324759a34168a100f6e24fe9e26214a1172bd119adf40a1160d91ce6ca01db6f9b2952503afb67c3f1f552385c4cd02f348370b8c9fc96a4da46b160c34c0acfa523274e625b81df3a84f8d9d08cc661efa459570efe3e49ea69e42149cc74fd372cb53d8e946cf70093a0a74d35db65fd30710d058b40d7e14b0ba84b5f36440e66e3bd149a0421b1f22cd847bc01489bd8f9a0c00be18bc6374c2c10b91678e302740387952fafeabacfe64ef5c88b8895897ea1857ab8696b041b700d4c05b31713d3506b07082e9cc000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T295 : Nat := 87025
private noncomputable def S295 : Nat := 295
private noncomputable def exps295 : List (Nat × Nat) := [(5, 2), (59, 2)]
private noncomputable def certs295 : List (Nat × Gap) := [(1,⟨rootShift (F295*1) 0x453e9069d7ba445d14660f7f9a9ad2f5b 992 3, 219, 236, 116, 125⟩), (59,⟨rootShift (F295*59) 0x903cd54f499fb3f0a 995 4, 47, 191, 63, 256⟩), (5,⟨rootShift (F295*5) 0x7bde3decd43cd36b5ee0bee9e480d6132 994 3, 138, 179, 101, 131⟩), (295,⟨rootShift (F295*295) 0x8102932af0a19b00d 996 4, 31, 154, 30, 149⟩)]
private theorem check295 : (certs295.all fun (r,w) => w.check (F295*r) S295) = true := by decide +kernel
private theorem sBound295 : T295 < (S295+1)^2 := by decide +kernel
private theorem matches295 : (certs295.map Prod.fst) = cores (exps295.map Prod.fst) := by decide +kernel
private theorem T_eq_295 : divProd 295 = T295 := by decide +kernel
private theorem fact_295_checked : F295*T295 = factorial 295 := by
  change F295*T295 = factFrom 1 0 (200+95)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_295 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 295) : factorial 295/Q+1 ≠ y^2 := by
  rw [T_eq_295] at hd
  exact exclude exps295 certs295 fact_295_checked (by decide +kernel) (by decide +kernel)
    sBound295 matches295 check295 hQ hd
private noncomputable def F296 : Nat := 0xbbdcbe07360810c5ddb9496ea1b87a64883ab359ad965c1d32afa3cefb68fcdbbafb75f8f61a29036cbdd455c5bca2bc7cadab92d8c99aef4417a1b13033e44f3ccc9d966b66f936eaf751895e4b6077668e2784e9dddfc68e2fdcdfc58d1849372519f2c28071dd8477d685cd98d16351237206492ee7e338cbb53dc9934ae8ff67c1978ebe4aee994bca519967b1b28023acf0edc3d4c72291931157de589e29fedc46c5ed50c5829986da9f87ab432fbfbb28a5651708838c5023e5be9863feb72cd26f8262ee43557fce82aa63258756cf3e0000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T296 : Nat := 7676563456
private noncomputable def S296 : Nat := 87616
private noncomputable def exps296 : List (Nat × Nat) := [(2, 12), (37, 4)]
private noncomputable def certs296 : List (Nat × Gap) := [(1,⟨rootShift (F296*1) 0x4ab5d2b46664a032c7220e9ab669410b5 988 3, 34671, 83665, 2227, 5374⟩), (37,⟨rootShift (F296*37) 0x624220a6e137e51f5a9c183f887ae42ef 991 3, 13385, 43172, 24778, 79919⟩), (2,⟨rootShift (F296*2) 0x69a7ff9532b96dd84fcfde9e9c0e171ef 989 3, 32917, 51268, 27125, 42247⟩), (74,⟨rootShift (F296*74) 0x457aa77737eaa094ef270eaee5c266552 991 3, 52053, 65879, 19694, 24925⟩)]
private theorem check296 : (certs296.all fun (r,w) => w.check (F296*r) S296) = true := by decide +kernel
private theorem sBound296 : T296 < (S296+1)^2 := by decide +kernel
private theorem matches296 : (certs296.map Prod.fst) = cores (exps296.map Prod.fst) := by decide +kernel
private theorem T_eq_296 : divProd 296 = T296 := by decide +kernel
private theorem fact_296_checked : F296*T296 = factorial 296 := by
  change F296*T296 = factFrom 1 0 (200+96)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_296 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 296) : factorial 296/Q+1 ≠ y^2 := by
  rw [T_eq_296] at hd
  exact exclude exps296 certs296 fact_296_checked (by decide +kernel) (by decide +kernel)
    sBound296 matches296 check296 hQ hd
private noncomputable def F297 : Nat := 0xd7076ee27c58c2c522c123d5ca98138e549fc434bfcc48175e4c31c37d17626568d1bac7b5d4f140ff716bc0d0e31a90286b2cb9b356d240f69a78d6fd6c3cedab77c3f443395e6571f3412c63ad588b0fe80502725e200f99e923cc14ceb432a1882433253a42d8d775fc9b8f3e32fb550cde879d35314be26ee7cdc75efe0da9ff4d1c8d264c3e38729f78cf36ea71c6eac33dbd5007019c373f63af11b40df69089e39649f017be13954494a31ba06e5ae2c763d8eeabffed8e1f86088493b4cc0eba7dec42d6f221cbf12f0865bc89c184e0000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T297 : Nat := 7780827681
private noncomputable def S297 : Nat := 88209
private noncomputable def exps297 : List (Nat × Nat) := [(3, 12), (11, 4)]
private noncomputable def certs297 : List (Nat × Gap) := [(1,⟨rootShift (F297*1) 0x45d4dd85930e13def38b6a13887c54874 992 3, 36667, 53631, 45730, 66887⟩), (11,⟨rootShift (F297*11) 0x54384f9067a23b843602e9ad0b760e1f7 994 3, 11517, 46708, 19201, 77871⟩), (3,⟨rootShift (F297*3) 0x50a26d0eeb104b779ffc074d8209c0868 993 3, 46795, 61412, 41343, 54257⟩), (33,⟨rootShift (F297*33) 0xc27f67ac21f0d599b 995 4, 1791, 26908, 4540, 68209⟩)]
private theorem check297 : (certs297.all fun (r,w) => w.check (F297*r) S297) = true := by decide +kernel
private theorem sBound297 : T297 < (S297+1)^2 := by decide +kernel
private theorem matches297 : (certs297.map Prod.fst) = cores (exps297.map Prod.fst) := by decide +kernel
private theorem T_eq_297 : divProd 297 = T297 := by decide +kernel
private theorem fact_297_checked : F297*T297 = factorial 297 := by
  change F297*T297 = factFrom 1 0 (200+97)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_297 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 297) : factorial 297/Q+1 ≠ y^2 := by
  rw [T_eq_297] at hd
  exact exclude exps297 certs297 fact_297_checked (by decide +kernel) (by decide +kernel)
    sBound297 matches297 check297 hQ hd
private noncomputable def F298 : Nat := 0x14ea5981fec2599d6aea3f14a31c67785e1d6cbf88949756ad132024e008e9762a30b0ccfba427d968d667e43c356810368dfe96413e1e37074e7b4aea2c59a4a4be99c5b609edb272b8a5877a634b5039a14fd0c2aaeb1d2086deac2886d39c4ee4489ed6e93f4b2ccd2c483cb399be7e50c89013e60ad897ead3d7b48e3370246a94c7791ef554d4face943df8cf646a73bbf7d8bf73eb74a016ceeb822aeddd3b156ae89eaf758fd075b9fe790f413b89f647ff514111e4635dbe0075304b46c8ddcb4e692f116c924ad2d07591e06b444d639b2e2b0000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T298 : Nat := 88804
private noncomputable def S298 : Nat := 298
private noncomputable def exps298 : List (Nat × Nat) := [(2, 2), (149, 2)]
private noncomputable def certs298 : List (Nat × Gap) := [(1,⟨rootShift (F298*1) 0xdfe80c2362d92bfe6 1005 4, 277, 287, 194, 201⟩), (149,⟨rootShift (F298*149) 0x92bebae2bf60198fa 1008 4, 2, 17, 35, 297⟩), (2,⟨rootShift (F298*2) 0x9e5364ebeebc5053b 1005 4, 91, 107, 165, 194⟩), (298,⟨rootShift (F298*298) 0xcf87610c26f2ca649 1009 4, 119, 184, 130, 201⟩)]
private theorem check298 : (certs298.all fun (r,w) => w.check (F298*r) S298) = true := by decide +kernel
private theorem sBound298 : T298 < (S298+1)^2 := by decide +kernel
private theorem matches298 : (certs298.map Prod.fst) = cores (exps298.map Prod.fst) := by decide +kernel
private theorem T_eq_298 : divProd 298 = T298 := by decide +kernel
private theorem fact_298_checked : F298*T298 = factorial 298 := by
  change F298*T298 = factFrom 1 0 (200+98)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_298 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 298) : factorial 298/Q+1 ≠ y^2 := by
  rw [T_eq_298] at hd
  exact exclude exps298 certs298 fact_298_checked (by decide +kernel) (by decide +kernel)
    sBound298 matches298 check298 hQ hd
theorem band_289_299 {n Q y : Nat} (lo : 289 ≤ n) (hi : n < 299) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn289 : n=289
  · subst n; exact exclude_289 hQ hd
  by_cases hn290 : n=290
  · subst n; exact exclude_290 hQ hd
  by_cases hn291 : n=291
  · subst n; exact exclude_291 hQ hd
  by_cases hn292 : n=292
  · subst n; exact exclude_292 hQ hd
  by_cases hn293 : n=293
  · subst n; exact exclude_293 hQ hd
  by_cases hn294 : n=294
  · subst n; exact exclude_294 hQ hd
  by_cases hn295 : n=295
  · subst n; exact exclude_295 hQ hd
  by_cases hn296 : n=296
  · subst n; exact exclude_296 hQ hd
  by_cases hn297 : n=297
  · subst n; exact exclude_297 hQ hd
  by_cases hn298 : n=298
  · subst n; exact exclude_298 hQ hd
  omega

private noncomputable def F299 : Nat := 0x1843f3c0240b9e93c13e58f181ffb5a289561fd6aa8964edf6aea838e892e6b89f79e84d7e6f4a8a21ab5e7f92f66a598d6b740f41ed37ca4dd08cdf840ab45cc7bf374c5926240cbe0f2f3d3e90decd0fb4194b8c71582ee3a9be231aa13cdca96326124992f7adc8c7aae13d1cf13b69a342ccef0f1a26039efb421b8590d73a4d78babd862d8245b3837e2733c767f6d8d0296e2e106d243dd9d1bf6fe2d93bcf1a2c270e4179b74a57fe7ca6529156f625726e9e93883fe2a3b330aa34c747ac8b459f4a7c6649daafe0cec5677d34f4bd95724196e40000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T299 : Nat := 89401
private noncomputable def S299 : Nat := 299
private noncomputable def exps299 : List (Nat × Nat) := [(13, 2), (23, 2)]
private noncomputable def certs299 : List (Nat × Gap) := [(1,⟨rootShift (F299*1) 0xcfe071bfcd0410784 1009 4, 199, 271, 47, 64⟩), (23,⟨rootShift (F299*23) 0x15ac32a6919a907ce9 1011 4, 298, 299, 1, 1⟩), (13,⟨rootShift (F299*13) 0x1cd3cb03e9e264266c 1011 4, 242, 269, 251, 279⟩), (299,⟨rootShift (F299*299) 0x180b2c41a6f6ad1999 1013 4, 165, 266, 116, 187⟩)]
private theorem check299 : (certs299.all fun (r,w) => w.check (F299*r) S299) = true := by decide +kernel
private theorem sBound299 : T299 < (S299+1)^2 := by decide +kernel
private theorem matches299 : (certs299.map Prod.fst) = cores (exps299.map Prod.fst) := by decide +kernel
private theorem T_eq_299 : divProd 299 = T299 := by decide +kernel
private theorem fact_299_checked : F299*T299 = factorial 299 := by
  change F299*T299 = factFrom 1 0 (200+99)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_299 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 299) : factorial 299/Q+1 ≠ y^2 := by
  rw [T_eq_299] at hd
  exact exclude exps299 certs299 fact_299_checked (by decide +kernel) (by decide +kernel)
    sBound299 matches299 check299 hQ hd
private noncomputable def F300 : Nat := 0x94e8a48e7ff7ba966a42938686223f28e7bdd739f4e7d3c08eb02166f25097ed0df08168d4426020009e3ae98289c304243245f3b810f2c015e88fb1dca8e6ae6479c9ba404f9d6484835fc01470dabe6894b4747ba387982f24bdcd7ead5a9a22e5121886fbb30e87422cac350366defa50dccc7feb1e6e3dc93a218a25a8837e846be8b32f4f8297a55e0a449520cbec598eb46a3e4921dbbfb0d899d74b649e5e264077a8d41d74a82445a0f108200e1c1f72d8133e2a937d43550872f411695674ae2ff2c61933a4af713dd070eaf35ef44000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T300 : Nat := 19683000000000000000000
private noncomputable def S300 : Nat := 140296115413
private noncomputable def exps300 : List (Nat × Nat) := [(2, 18), (3, 9), (5, 18)]
private noncomputable def certs300 : List (Nat × Gap) := [(1,⟨rootShift (F300*1) 0x29f52031a13e5dce0e970b4cbfe8bd7bd 984 3, 73166354629, 136497542509, 23560581782, 43954103353⟩), (5,⟨rootShift (F300*5) 0x258727aa199e485a17f4874365ddb99a7 985 3, 4734087515, 10856724782, 57028038068, 130782904245⟩), (3,⟨rootShift (F300*3) 0x3072c8a037fe937c0c2a75c7ff86472ea 985 3, 12161266858, 14209515331, 110388443015, 128980499458⟩), (15,⟨rootShift (F300*15) 0x2b5563112a468d85d55ebd8778b631870 986 3, 11486710350, 15637687849, 97057328149, 132131145890⟩), (2,⟨rootShift (F300*2) 0x3b563ee794400532390525331f0bb1b46 985 3, 52915638739, 66429646650, 77141931395, 96843038591⟩), (10,⟨rootShift (F300*10) 0x3512919d97f378b470914eec66c0d8ef7 986 3, 3350732037, 73496962931, 5348472626, 117316601265⟩), (6,⟨rootShift (F300*6) 0x224217ab34afa706842535c1e4da106f0 985 3, 104255993723, 126526027588, 67947166249, 82461302457⟩), (30,⟨rootShift (F300*30) 0x7a90d62e220114865ce2394b689b27306 987 3, 23800571052, 66875124295, 33306998071, 93586394672⟩)]
private theorem check300 : (certs300.all fun (r,w) => w.check (F300*r) S300) = true := by decide +kernel
private theorem sBound300 : T300 < (S300+1)^2 := by decide +kernel
private theorem matches300 : (certs300.map Prod.fst) = cores (exps300.map Prod.fst) := by decide +kernel
private theorem T_eq_300 : divProd 300 = T300 := by decide +kernel
private theorem fact_300_checked : F300*T300 = factorial 300 := by
  change F300*T300 = factFrom 1 0 (300+0)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_300 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 300) : factorial 300/Q+1 ≠ y^2 := by
  rw [T_eq_300] at hd
  exact exclude exps300 certs300 fact_300_checked (by decide +kernel) (by decide +kernel)
    sBound300 matches300 check300 hQ hd
private noncomputable def F301 : Nat := 0x20fde345dffcf172959784d73c6fd0fa6ac162cc60cdb65da6d860a5b65a785d79132534e9c9b8622b12b9ac06cceb5536c074a363f0ca85524e7503bfa8908f429d2dc88069c60ede5fa21b8bda137a7d468bf1d5554e75df21c22bb67c31c29110635a88589e21ce05327c78396ea99892ef5e2466578b914a22b623e48f77633f47885a5884dfbea8d14e9fddc3ec24f5d030ccebd67ec5ad21e69bd4d8f0d491d60354277aa07856090e930d5c4d2c2aa3ec7903ae92f213adc92be1d0a5ac81fa659960289675481be75bcf2f8f3b059f59e72cb1c1fa700000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T301 : Nat := 90601
private noncomputable def S301 : Nat := 301
private noncomputable def exps301 : List (Nat × Nat) := [(7, 2), (43, 2)]
private noncomputable def certs301 : List (Nat × Gap) := [(1,⟨rootShift (F301*1) 0x1648e3cdc8fc2bf0b5 1017 4, 38, 73, 139, 267⟩), (43,⟨rootShift (F301*43) 0x1b2fe67f3c2d9a7d03 1020 4, 100, 171, 131, 224⟩), (7,⟨rootShift (F301*7) 0x10d87dcaf485710506 1018 4, 47, 66, 193, 271⟩), (301,⟨rootShift (F301*301) 0x148d30ae2f6a4bf430 1021 4, 155, 206, 76, 101⟩)]
private theorem check301 : (certs301.all fun (r,w) => w.check (F301*r) S301) = true := by decide +kernel
private theorem sBound301 : T301 < (S301+1)^2 := by decide +kernel
private theorem matches301 : (certs301.map Prod.fst) = cores (exps301.map Prod.fst) := by decide +kernel
private theorem T_eq_301 : divProd 301 = T301 := by decide +kernel
private theorem fact_301_checked : F301*T301 = factorial 301 := by
  change F301*T301 = factFrom 1 0 (300+1)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_301 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 301) : factorial 301/Q+1 ≠ y^2 := by
  rw [T_eq_301] at hd
  exact exclude exps301 certs301 fact_301_checked (by decide +kernel) (by decide +kernel)
    sBound301 matches301 check301 hQ hd
private noncomputable def F302 : Nat := 0x26a9a24d501180f9dc06d9ec3eed8355321e5e4ceb3b2358425ff9646be2f10211d2bb1bd385e15a025317cac3c54d25e260d0872bac122721c4be868095eed68f76fbebc6d489a440905467dd2c12f06d8b45a965f3f5af6c780fa7d7a9d39fdaccd3003923d99abc0efc0e0e7732bf37bae4b447f2a607bd588d00a2229cb22f0ee875eec69a18f8d508b3a39a87a10273c99500d55e7276a42744876e79f3bc7211a9dac2fe52f934b0fdbec257ae2206c712e0b748f6436dbe57cb1c3e13cb280aa8af700df990aa88914efa47556fae2ccc4b1975a65ed6c80000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T302 : Nat := 91204
private noncomputable def S302 : Nat := 302
private noncomputable def exps302 : List (Nat × Nat) := [(2, 2), (151, 2)]
private noncomputable def certs302 : List (Nat × Gap) := [(1,⟨rootShift (F302*1) 0x1495ec245a18677e18 1021 4, 153, 191, 149, 186⟩), (151,⟨rootShift (F302*151) 0x1acdc3668461a662a0 1025 4, 20, 59, 99, 292⟩), (2,⟨rootShift (F302*2) 0x1d1ccbb7c2c1d63073 1022 4, 73, 109, 144, 215⟩), (302,⟨rootShift (F302*302) 0x12f3ffd54ad4c543ca 1025 4, 205, 293, 7, 10⟩)]
private theorem check302 : (certs302.all fun (r,w) => w.check (F302*r) S302) = true := by decide +kernel
private theorem sBound302 : T302 < (S302+1)^2 := by decide +kernel
private theorem matches302 : (certs302.map Prod.fst) = cores (exps302.map Prod.fst) := by decide +kernel
private theorem T_eq_302 : divProd 302 = T302 := by decide +kernel
private theorem fact_302_checked : F302*T302 = factorial 302 := by
  change F302*T302 = factFrom 1 0 (300+2)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_302 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 302) : factorial 302/Q+1 ≠ y^2 := by
  rw [T_eq_302] at hd
  exact exclude exps302 certs302 fact_302_checked (by decide +kernel) (by decide +kernel)
    sBound302 matches302 check302 hQ hd
private noncomputable def F303 : Nat := 0x2d75947f42a54470fa604b15790a24f118c701dc86cd12781410220d6d95c0ffe978a25d45bcb74a5f976073261b5a247a6608322766fae379f657333e2259862e0b771269b7a80433e32777da1cc25c68eee9137e8ad8ad60af8b1ee4886842551aff02d631e000d3bec46e41c63644c4427e7782e7f54d9d74f65ee8e1c0b7af8ac1ab4c5aea124c9a0fca07cbe9be0a4a11cfa1ff1a349af1759dc39f5980b57b15d9e46675d4dc2b7c4da040fec6ec34c63dc983707e9913dfc3b7255da3133d60b44e625df32080103b6f0a28487497f9b755ecddac06d31ce00000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T303 : Nat := 91809
private noncomputable def S303 : Nat := 303
private noncomputable def exps303 : List (Nat × Nat) := [(3, 2), (101, 2)]
private noncomputable def certs303 : List (Nat × Gap) := [(1,⟨rootShift (F303*1) 0x12fc069c32c240106a 1025 4, 89, 161, 157, 284⟩), (101,⟨rootShift (F303*101) 0x3c72e68da72b2eb017 1029 4, 202, 271, 41, 55⟩), (3,⟨rootShift (F303*3) 0x15ebdfdac54e18e4c1 1026 4, 33, 241, 10, 73⟩), (303,⟨rootShift (F303*303) 0x22e670228102617887 1029 4, 183, 199, 103, 112⟩)]
private theorem check303 : (certs303.all fun (r,w) => w.check (F303*r) S303) = true := by decide +kernel
private theorem sBound303 : T303 < (S303+1)^2 := by decide +kernel
private theorem matches303 : (certs303.map Prod.fst) = cores (exps303.map Prod.fst) := by decide +kernel
private theorem T_eq_303 : divProd 303 = T303 := by decide +kernel
private theorem fact_303_checked : F303*T303 = factorial 303 := by
  change F303*T303 = factFrom 1 0 (300+3)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_303 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 303) : factorial 303/Q+1 ≠ y^2 := by
  rw [T_eq_303] at hd
  exact exclude exps303 certs303 fact_303_checked (by decide +kernel) (by decide +kernel)
    sBound303 matches303 check303 hQ hd
private noncomputable def F304 : Nat := 0x20067bd0ca5ed9f3b590e1cad0e008211eb7ffc4f179f9d031aa7061f080f0ab23bf32e973845297c95dc4942f35db2043e165eda769747d509ed9efeb78f24d6163d8d15846a45956a4bc28b466cebdfb17d9949187d6ea19800ccc9f25ad8f3df90a16781e6aed5b78a44ad871c1a1aa7bc5e317b6221cf174f69b8eda1dac0f6147bd6711c2cea46afa6683d96d7af751cb385d3c92633e73a8d0ea54259dd0d9f934c29b69913be903e00c98d0bb5f8cd446e85690764a5a175af80908f9a2652acf46896425f05345c37d93364a7687c9915ff7675f1d615ae0000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T304 : Nat := 2596377985024
private noncomputable def S304 : Nat := 1611328
private noncomputable def exps304 : List (Nat × Nat) := [(2, 20), (19, 5)]
private noncomputable def certs304 : List (Nat × Gap) := [(1,⟨rootShift (F304*1) 0x169e53ea418b574f8b 1017 4, 855460, 916229, 1362649, 1459447⟩), (19,⟨rootShift (F304*19) 0x14c191b7197031d3b8 1019 4, 10085, 895361, 10236, 908767⟩), (2,⟨rootShift (F304*2) 0x1ffcc295a28c89302d 1018 4, 364123, 778353, 422142, 902375⟩), (38,⟨rootShift (F304*38) 0x1d5a85895ff7b8b1ab 1020 4, 99650, 163323, 932337, 1528069⟩)]
private theorem check304 : (certs304.all fun (r,w) => w.check (F304*r) S304) = true := by decide +kernel
private theorem sBound304 : T304 < (S304+1)^2 := by decide +kernel
private theorem matches304 : (certs304.map Prod.fst) = cores (exps304.map Prod.fst) := by decide +kernel
private theorem T_eq_304 : divProd 304 = T304 := by decide +kernel
private theorem fact_304_checked : F304*T304 = factorial 304 := by
  change F304*T304 = factFrom 1 0 (300+4)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_304 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 304) : factorial 304/Q+1 ≠ y^2 := by
  rw [T_eq_304] at hd
  exact exclude exps304 certs304 fact_304_checked (by decide +kernel) (by decide +kernel)
    sBound304 matches304 check304 hQ hd
private noncomputable def F305 : Nat := 0x3f7990c421dc25d703484e75995f19e71aecd6f29b7abba7c6655f233c70f7f29d8d89ff13b263ad572a68007969eb89d44080c90d2079601b6c27a22d711bdce6e9975524d30b87c8051e5235a30309540e92a8de3a3e70fcc8bcdb650db36b0812cafae35d18c01608a70421a2051c33f47465980a83a55fb102087bcb7e1e57c501186d5bf6047806a6d7bf47830db75b1f128df8e96b6ded470c4a113ba84e3707275253059ed538255f19ff349259f82b1e596bb7025be966d17870b23a2b45058deb4a30fae3c3264583e91cfe8ee229cfa4a841029a39a572aa000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T305 : Nat := 93025
private noncomputable def S305 : Nat := 305
private noncomputable def exps305 : List (Nat × Nat) := [(5, 2), (61, 2)]
private noncomputable def certs305 : List (Nat × Gap) := [(1,⟨rootShift (F305*1) 0x2021d11ecbd41f5856 1033 4, 8, 9, 265, 298⟩), (61,⟨rootShift (F305*61) 0x20e9a9d6029a323a5a 1036 4, 61, 290, 4, 19⟩), (5,⟨rootShift (F305*5) 0x397ac9df5c241ed959 1035 4, 89, 253, 19, 54⟩), (305,⟨rootShift (F305*305) 0x3ae048f163d0549b37 1038 4, 82, 109, 161, 214⟩)]
private theorem check305 : (certs305.all fun (r,w) => w.check (F305*r) S305) = true := by decide +kernel
private theorem sBound305 : T305 < (S305+1)^2 := by decide +kernel
private theorem matches305 : (certs305.map Prod.fst) = cores (exps305.map Prod.fst) := by decide +kernel
private theorem T_eq_305 : divProd 305 = T305 := by decide +kernel
private theorem fact_305_checked : F305*T305 = factorial 305 := by
  change F305*T305 = factFrom 1 0 (300+5)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_305 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 305) : factorial 305/Q+1 ≠ y^2 := by
  rw [T_eq_305] at hd
  exact exclude exps305 certs305 fact_305_checked (by decide +kernel) (by decide +kernel)
    sBound305 matches305 check305 hQ hd
private noncomputable def F306 : Nat := 0x24eca9d6a6222be4a5cf1ffdd09573aefaf1f637f284f066a8f0b2e48bc78bec0c7d1d1c0f2358003f2dc4ccfccec62283c04625e2afa5cad9604374e2ceb88216003bdebfb41e93e0fddc4698cad39d2d6e1839e5c767b1b680bf97e578ea92e5bb49d9d8f73a241972f40bca3a92696c4e6c8ef022da7d04d14b06e760311b061cf2beecf7acf2ec7365cc4d2402ae71c978a7e8fc150e9bc398d768e349e85ea3039a289ebf9e37fbf3808fe1abc84d0ad65d460816a9649e021e1e59c8788b39ad3575a06a1ff3ddd76d659ed379d2138753c9ce65f2c5d9d00000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T306 : Nat := 820972403643456
private noncomputable def S306 : Nat := 28652616
private noncomputable def exps306 : List (Nat × Nat) := [(2, 6), (3, 12), (17, 6)]
private noncomputable def certs306 : List (Nat × Gap) := [(1,⟨rootShift (F306*1) 0x15108879c9e1080665 1021 4, 17984669, 21690706, 7966134, 9607687⟩), (17,⟨rootShift (F306*17) 0x146f868a90de0bd572 1023 4, 4953417, 12109051, 10244155, 25042712⟩), (3,⟨rootShift (F306*3) 0x1852c2c941bfad64d8 1022 4, 16474359, 20288699, 8910050, 10973011⟩), (51,⟨rootShift (F306*51) 0x1798d86a4048dca998 1024 4, 734381, 13651134, 1125038, 20912911⟩), (2,⟨rootShift (F306*2) 0x1dca31866c12dcdd40 1022 4, 6859625, 13010244, 9905979, 18788083⟩), (34,⟨rootShift (F306*34) 0x1ce67e902aeda31a9d 1024 4, 10258949, 23862222, 2375597, 5525617⟩), (6,⟨rootShift (F306*6) 0x1132fc1ed5c104dfa0 1022 4, 11432434, 24442619, 2177563, 4655644⟩), (102,⟨rootShift (F306*102) 0x10af85d16104a7a63f 1024 4, 2633197, 17981251, 1667800, 11388867⟩)]
private theorem check306 : (certs306.all fun (r,w) => w.check (F306*r) S306) = true := by decide +kernel
private theorem sBound306 : T306 < (S306+1)^2 := by decide +kernel
private theorem matches306 : (certs306.map Prod.fst) = cores (exps306.map Prod.fst) := by decide +kernel
private theorem T_eq_306 : divProd 306 = T306 := by decide +kernel
private theorem fact_306_checked : F306*T306 = factorial 306 := by
  change F306*T306 = factFrom 1 0 (300+6)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_306 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 306) : factorial 306/Q+1 ≠ y^2 := by
  rw [T_eq_306] at hd
  exact exclude exps306 certs306 fact_306_checked (by decide +kernel) (by decide +kernel)
    sBound306 matches306 check306 hQ hd
private noncomputable def F307 : Nat := 0x6bb264b0c07065b1c715fa40ff10b6f5b37a5831e91f76c7b1106e13a3a6d6c24cd613173585669f27430e750c5039e8ad686f6697e4ac77d3a3bdb6f5e2dc841b9b1c0cc61613bab4339243c02cb785f79dbf290c17a22e50db00eb5c1ec175c780d847aa8e0a414187e8fb3f5645c8bfb7266dc91bb890112aae716abe0a94a6912e5105ed036d09993aa00d00aedb6a8030af6582e176935d07dad60095255c8195322aff8a36b501756f4b76976ca31a596d09e8633c72a3df568033f12f1c0f0b50c67abc407fa73108a1f9c5e50023ba9459dbc65c10d1ce5167777eb4000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T307 : Nat := 307
private noncomputable def S307 : Nat := 17
private noncomputable def exps307 : List (Nat × Nat) := [(307, 1)]
private noncomputable def certs307 : List (Nat × Gap) := [(1,⟨rootShift (F307*1) 0x62ac4b9a5ba13afaa2 1046 4, 16, 17, 1, 1⟩), (307,⟨rootShift (F307*307) 0x5a1ae634c1d945a884 1050 4, 3, 4, 13, 17⟩)]
private theorem check307 : (certs307.all fun (r,w) => w.check (F307*r) S307) = true := by decide +kernel
private theorem sBound307 : T307 < (S307+1)^2 := by decide +kernel
private theorem matches307 : (certs307.map Prod.fst) = cores (exps307.map Prod.fst) := by decide +kernel
private theorem T_eq_307 : divProd 307 = T307 := by decide +kernel
private theorem fact_307_checked : F307*T307 = factorial 307 := by
  change F307*T307 = factFrom 1 0 (300+7)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_307 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 307) : factorial 307/Q+1 ≠ y^2 := by
  rw [T_eq_307] at hd
  exact exclude exps307 certs307 fact_307_checked (by decide +kernel) (by decide +kernel)
    sBound307 matches307 check307 hQ hd
private noncomputable def F308 : Nat := 0x333b955ef8d3aebe40b70909e2db8c410410c5db3adb9da76064d64520a06b712a72c4e17537df9c8dba2996e0c1d8e1f4977eca249a3f75fafe84c5db6742207a10380e8b8ac931239a44f963618bafc194d150ed92456330b761279f4ce9fe23ab7cf8b9e1735d8ad6ca95e245ebd9682e2376120e9d20f8bf9bd10442db64a594024ad064261c20682984057c481e6101045fff93983c92d784a41a93e650e805f47d732a4fd05fae9d5a0150a2a49f31f2514634d4e17895970f60c30147bb15073b0988f3e18fe1baa389278397a0f907d404dea67979fcb592230000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T308 : Nat := 853698068844544
private noncomputable def S308 : Nat := 29218112
private noncomputable def exps308 : List (Nat × Nat) := [(2, 12), (7, 6), (11, 6)]
private noncomputable def certs308 : List (Nat × Gap) := [(1,⟨rootShift (F308*1) 0x23c401bbda91b915a3 1029 4, 27814171, 28138681, 12895178, 13045627⟩), (11,⟨rootShift (F308*11) 0x2b228f4559e6848f09 1031 4, 19216401, 27062515, 5033632, 7088879⟩), (7,⟨rootShift (F308*7) 0x361294c2e4319b40c6 1031 4, 6032353, 28308074, 2179432, 10227439⟩), (77,⟨rootShift (F308*77) 0x209b63f66f7644392f 1032 4, 2157105, 3292312, 17823373, 27203175⟩), (2,⟨rootShift (F308*2) 0x32948c885225a578aa 1030 4, 2491139, 4317170, 15674724, 27164461⟩), (22,⟨rootShift (F308*22) 0x3d0089a1ab41b178d8 1032 4, 667015, 786638, 24741387, 29178527⟩), (14,⟨rootShift (F308*14) 0x263c2ed6bc1251038c 1031 4, 20739101, 23706476, 13539335, 15476559⟩), (154,⟨rootShift (F308*154) 0x2e1cfe29d6a75387cf 1033 4, 15380878, 16912435, 20547325, 22593333⟩)]
private theorem check308 : (certs308.all fun (r,w) => w.check (F308*r) S308) = true := by decide +kernel
private theorem sBound308 : T308 < (S308+1)^2 := by decide +kernel
private theorem matches308 : (certs308.map Prod.fst) = cores (exps308.map Prod.fst) := by decide +kernel
private theorem T_eq_308 : divProd 308 = T308 := by decide +kernel
private theorem fact_308_checked : F308*T308 = factorial 308 := by
  change F308*T308 = factFrom 1 0 (300+8)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_308 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 308) : factorial 308/Q+1 ≠ y^2 := by
  rw [T_eq_308] at hd
  exact exclude exps308 certs308 fact_308_checked (by decide +kernel) (by decide +kernel)
    sBound308 matches308 check308 hQ hd
theorem band_299_309 {n Q y : Nat} (lo : 299 ≤ n) (hi : n < 309) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn299 : n=299
  · subst n; exact exclude_299 hQ hd
  by_cases hn300 : n=300
  · subst n; exact exclude_300 hQ hd
  by_cases hn301 : n=301
  · subst n; exact exclude_301 hQ hd
  by_cases hn302 : n=302
  · subst n; exact exclude_302 hQ hd
  by_cases hn303 : n=303
  · subst n; exact exclude_303 hQ hd
  by_cases hn304 : n=304
  · subst n; exact exclude_304 hQ hd
  by_cases hn305 : n=305
  · subst n; exact exclude_305 hQ hd
  by_cases hn306 : n=306
  · subst n; exact exclude_306 hQ hd
  by_cases hn307 : n=307
  · subst n; exact exclude_307 hQ hd
  by_cases hn308 : n=308
  · subst n; exact exclude_308 hQ hd
  omega

private noncomputable def F309 : Nat := 0x80bbeece415e95ef42fc0b47c387ab44afa3159df03a1a1c9a15cd1b3ac7144ee874232b5764ad09594cdaaa9774de483cf3733ee480941cbf7aad66a5d6e0d5792dfa583a1660696348fc27f308b6c3910896252b3b29a4133674d70e62f37effe92552de863d2a0ab1ab37680bb1c8db1e90548d1e0422c8ebdc31d992e0f899b165d96b6b81567df22d35a8659e79dffd8ddf1ef206a4d19ff0e262adc555b53e284804fa06acc254a162470ef5f610af4d5a8ee29c36820b1b2f2d7740e0ff7b406300190da2118be6f2cc4845996f6dd097846bc443ed37e3a7c08838cff0000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T309 : Nat := 95481
private noncomputable def S309 : Nat := 309
private noncomputable def exps309 : List (Nat × Nat) := [(3, 2), (103, 2)]
private noncomputable def certs309 : List (Nat × Gap) := [(1,⟨rootShift (F309*1) 0x5a4050ae75fcd96a7c 1050 4, 271, 309, 107, 122⟩), (103,⟨rootShift (F309*103) 0x4724495b018b472a66 1053 4, 131, 199, 79, 120⟩), (3,⟨rootShift (F309*3) 0x683690ae18f4bf66e2 1051 4, 179, 307, 7, 12⟩), (309,⟨rootShift (F309*309) 0x5225bcb12d446ba197 1054 4, 31, 71, 131, 300⟩)]
private theorem check309 : (certs309.all fun (r,w) => w.check (F309*r) S309) = true := by decide +kernel
private theorem sBound309 : T309 < (S309+1)^2 := by decide +kernel
private theorem matches309 : (certs309.map Prod.fst) = cores (exps309.map Prod.fst) := by decide +kernel
private theorem T_eq_309 : divProd 309 = T309 := by decide +kernel
private theorem fact_309_checked : F309*T309 = factorial 309 := by
  change F309*T309 = factFrom 1 0 (300+9)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_309 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 309) : factorial 309/Q+1 ≠ y^2 := by
  rw [T_eq_309] at hd
  exact exclude exps309 certs309 fact_309_checked (by decide +kernel) (by decide +kernel)
    sBound309 matches309 check309 hQ hd
private noncomputable def F310 : Nat := 0x699fec4e8d2a113052b80915de7626fb73967b5f0ef86ebea253b7cd116e150877efc20ed173641263321a2eb71bfa0c6365f461e34bc9002d41b1ceb1e2b18baa396c95f930fb2306d5f1da6f08eade4e8c2e0dcb68d6b725e5ff822e72fa310615c5e224f6758bd4a5fbb199189aa2c930eadbccb9eab776aa30cacac91477cd7dc4d41fc09c27e665258988aed87aab056aee20d4edcbd0f838a84b5b08b3d974a7d20fbf64a87b0f86fa423fea99fdd624bcb4f3f96e8be966b7e5e875fb37229cfb8b6f003523dceb64b11fe5c92548009c2c04c84210f42b113d76961a000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T310 : Nat := 9235210000
private noncomputable def S310 : Nat := 96100
private noncomputable def exps310 : List (Nat × Nat) := [(2, 4), (5, 4), (31, 4)]
private noncomputable def certs310 : List (Nat × Gap) := [(1,⟨rootShift (F310*1) 0x63a2dedee30d4041d0 1046 4, 38495, 94929, 5369, 13240⟩), (31,⟨rootShift (F310*31) 0x4794ad41aa1b8898d9 1048 4, 34482, 35779, 61387, 63696⟩), (5,⟨rootShift (F310*5) 0x591e09e2741a3991ae 1047 4, 22733, 55192, 31865, 77363⟩), (155,⟨rootShift (F310*155) 0x400616d4940f4e664a 1049 4, 33609, 90383, 30716, 82603⟩), (2,⟨rootShift (F310*2) 0x467414c6e643dbb38a 1046 4, 3111, 66256, 3898, 83017⟩), (62,⟨rootShift (F310*62) 0x653b01a5967b883ada 1049 4, 14404, 20611, 54091, 77400⟩), (10,⟨rootShift (F310*10) 0x7e07ec3dbdf3d42d21 1048 4, 33267, 45506, 47162, 64513⟩), (310,⟨rootShift (F310*310) 0x5a8b161edec2045f3a 1050 4, 58831, 69609, 24885, 29444⟩)]
private theorem check310 : (certs310.all fun (r,w) => w.check (F310*r) S310) = true := by decide +kernel
private theorem sBound310 : T310 < (S310+1)^2 := by decide +kernel
private theorem matches310 : (certs310.map Prod.fst) = cores (exps310.map Prod.fst) := by decide +kernel
private theorem T_eq_310 : divProd 310 = T310 := by decide +kernel
private theorem fact_310_checked : F310*T310 = factorial 310 := by
  change F310*T310 = factFrom 1 0 (300+10)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_310 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 310) : factorial 310/Q+1 ≠ y^2 := by
  rw [T_eq_310] at hd
  exact exclude exps310 certs310 fact_310_checked (by decide +kernel) (by decide +kernel)
    sBound310 matches310 check310 hQ hd
private noncomputable def F311 : Nat := 0xe31e5238a719ba52a8b37162a0a09984685777218a52dd31a18eb10b9475dbdb4f01ba7cd04e6079b1ebd881b33bcd33b449fcd8826ab769696395c7d0162c6577c2d819da3d0aad844dbc3d1ae4e7cee438f8f6bfb58c1edc6533feae1d2a47792727fa15f94ac0c0f3e6bef6a1aa348f8b35a9faa7177fa88d3a1c33b115e3d8c0b63788b06f60025418a96eeaa5d50b1cda9b3c961de55502272ecdd83c4d23d52ee5604561838732c69474009926dbbc62ff2794b80d53ffea1e72bc16f59f1092996caf05376b819c38d344141fffa19895db218389936ce9418478e2aa3f9287a0000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T311 : Nat := 311
private noncomputable def S311 : Nat := 17
private noncomputable def exps311 : List (Nat × Nat) := [(311, 1)]
private noncomputable def certs311 : List (Nat × Gap) := [(1,⟨rootShift (F311*1) 0x87e5245717f3212347 1062 4, 11, 13, 6, 7⟩), (311,⟨rootShift (F311*311) 0xf696c29e3815e07201 1067 4, 9, 17, 8, 15⟩)]
private theorem check311 : (certs311.all fun (r,w) => w.check (F311*r) S311) = true := by decide +kernel
private theorem sBound311 : T311 < (S311+1)^2 := by decide +kernel
private theorem matches311 : (certs311.map Prod.fst) = cores (exps311.map Prod.fst) := by decide +kernel
private theorem T_eq_311 : divProd 311 = T311 := by decide +kernel
private theorem fact_311_checked : F311*T311 = factorial 311 := by
  change F311*T311 = factFrom 1 0 (300+11)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_311 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 311) : factorial 311/Q+1 ≠ y^2 := by
  rw [T_eq_311] at hd
  exact exclude exps311 certs311 fact_311_checked (by decide +kernel) (by decide +kernel)
    sBound311 matches311 check311 hQ hd
private noncomputable def F312 : Nat := 0x4515378177a7b02ec69f7dfb1a7f5ad10594e86012fcdb2b8ed7802f2c9088833e7eb2762fc3613f7e27928e5eb94f9b7216426756e77c4cc5265c3c1a7f0cf1fe8f15133bcd2112286204c708a0a3dfa60ac3a395a4103e9669eba444aec059f3bae571dab1f7a7d5a6e68b79f8384ff99fa16e6a956c761b4ce922fa3ef4ec995813bf13393121902472405b6a26a0dcc35b0913a84a81988c954344612838e5ad37834e5dc46955dd068556747414488b6792e2a191db3965aaebc97c02e0e02057d942b552175ce5c4aac2acddb49666e8057f3f590b50c4a000d75f0f5d00000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T312 : Nat := 89791815397090000896
private noncomputable def S312 : Nat := 9475854336
private noncomputable def exps312 : List (Nat × Nat) := [(2, 24), (3, 8), (13, 8)]
private noncomputable def certs312 : List (Nat × Gap) := [(1,⟨rootShift (F312*1) 0x3d99bf20c3adab1d92 1038 4, 2596004261, 3977269232, 4331899605, 6636788419⟩), (13,⟨rootShift (F312*13) 0x222b7b458be3cb1821 1039 4, 478940488, 5677795841, 656780185, 7786069243⟩), (3,⟨rootShift (F312*3) 0x2390aadd6882f45efc 1038 4, 1545596469, 2885876635, 5029610839, 9391090556⟩), (39,⟨rootShift (F312*39) 0x2774b8bce1702bab93 1040 4, 1528712149, 6921233498, 1736989386, 7864207223⟩), (2,⟨rootShift (F312*2) 0x2b8ee50e990a1461ee 1038 4, 5675947460, 9009987827, 350754323, 556786722⟩), (26,⟨rootShift (F312*26) 0x3052ce989e0995a30c 1040 4, 1072095268, 9472263083, 162724567, 1437717295⟩), (6,⟨rootShift (F312*6) 0x324bf1b58226117f0c 1039 4, 106970748, 7404941681, 100049765, 6925843643⟩), (78,⟨rootShift (F312*78) 0x37cc93d878ed754a94 1041 4, 1333414832, 4446968599, 2539527431, 8469381374⟩)]
private theorem check312 : (certs312.all fun (r,w) => w.check (F312*r) S312) = true := by decide +kernel
private theorem sBound312 : T312 < (S312+1)^2 := by decide +kernel
private theorem matches312 : (certs312.map Prod.fst) = cores (exps312.map Prod.fst) := by decide +kernel
private theorem T_eq_312 : divProd 312 = T312 := by decide +kernel
private theorem fact_312_checked : F312*T312 = factorial 312 := by
  change F312*T312 = factFrom 1 0 (300+12)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_312 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 312) : factorial 312/Q+1 ≠ y^2 := by
  rw [T_eq_312] at hd
  exact exclude exps312 certs312 fact_312_checked (by decide +kernel) (by decide +kernel)
    sBound312 matches312 check312 hQ hd
private noncomputable def F313 : Nat := 0x15044fcac71284fa63256ee788ee2c84bd29cc01a60d5000f63bb4c91ad27202c8cd207249c4a8b472e35b8e6c86722a9f5872ba46fd810deca51b9db7f4f546b9b79340506e730b7384b381c58b9ba568a577a5d1587c41e1140b723abba9e812298c1687e58c175b3af1e3bed190c09222794cc53653502ba8659719168c8f1010413c9e9197a669e7293239c80dad7961c108aa78c22f37404d813843590081675bb170cb1b988c5446593fc6082c15086c472d79269217bc67f9a64d00bde5a2a818db8b2823135e43e55028c63ec007439f2a01976c8c98ed8bb492b1b59216feb5e1d00000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T313 : Nat := 313
private noncomputable def S313 : Nat := 17
private noncomputable def exps313 : List (Nat × Nat) := [(313, 1)]
private noncomputable def certs313 : List (Nat × Gap) := [(1,⟨rootShift (F313*1) 0xdf5d95ad4f41b26e40 1071 4, 16, 17, 1, 1⟩), (313,⟨rootShift (F313*313) 0x19403042effa89e425e 1075 4, 7, 9, 11, 14⟩)]
private theorem check313 : (certs313.all fun (r,w) => w.check (F313*r) S313) = true := by decide +kernel
private theorem sBound313 : T313 < (S313+1)^2 := by decide +kernel
private theorem matches313 : (certs313.map Prod.fst) = cores (exps313.map Prod.fst) := by decide +kernel
private theorem T_eq_313 : divProd 313 = T313 := by decide +kernel
private theorem fact_313_checked : F313*T313 = factorial 313 := by
  change F313*T313 = factFrom 1 0 (300+13)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_313 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 313) : factorial 313/Q+1 ≠ y^2 := by
  rw [T_eq_313] at hd
  exact exclude exps313 certs313 fact_313_checked (by decide +kernel) (by decide +kernel)
    sBound313 matches313 check313 hQ hd
private noncomputable def F314 : Nat := 0x14f32d4bc32d5d6bbae1a52ce9836d99837da3685e97de6c939d59b6872b74e8afb403ceddea59e66bfffbe05075b64977b44b3a7fd59022432081706022a63a455adcf92deee9b5cf4721d070f112ff60f9baef7b12e77abd4dddc0f2cd0099e12fefec106e998144ed4e0fdc6063735213b05a62bfef9536eeca5cbb400e8e9b6d254f2d8dde18d6d06978fee594f8be4b6e133cae2ed07e0152264fba2a3f47ebebb4f3b2009a82194e470750d0b4e8f0c0b91750d0d7bdfa954cd43e151f206b83b06bf72590365d265446ef9310e4eb8571d101962061c13488d088718d0b1a2ed105c80000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T314 : Nat := 98596
private noncomputable def S314 : Nat := 314
private noncomputable def exps314 : List (Nat × Nat) := [(2, 2), (157, 2)]
private noncomputable def certs314 : List (Nat × Gap) := [(1,⟨rootShift (F314*1) 0xdfb8db31162cfb75aa 1071 4, 222, 311, 5, 7⟩), (157,⟨rootShift (F314*157) 0x8ed6f8e917b3487163 1074 4, 37, 89, 116, 279⟩), (2,⟨rootShift (F314*2) 0x9e32066705b290aaef 1071 4, 57, 203, 41, 146⟩), (314,⟨rootShift (F314*314) 0x19403042effa89e425e 1075 4, 193, 246, 244, 311⟩)]
private theorem check314 : (certs314.all fun (r,w) => w.check (F314*r) S314) = true := by decide +kernel
private theorem sBound314 : T314 < (S314+1)^2 := by decide +kernel
private theorem matches314 : (certs314.map Prod.fst) = cores (exps314.map Prod.fst) := by decide +kernel
private theorem T_eq_314 : divProd 314 = T314 := by decide +kernel
private theorem fact_314_checked : F314*T314 = factorial 314 := by
  change F314*T314 = factFrom 1 0 (300+14)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_314 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 314) : factorial 314/Q+1 ≠ y^2 := by
  rw [T_eq_314] at hd
  exact exclude exps314 certs314 fact_314_checked (by decide +kernel) (by decide +kernel)
    sBound314 matches314 check314 hQ hd
private noncomputable def F315 : Nat := 0xb2c8b1f442232f39cccc3c6160c6ea7bef72113067a5f73cf2484c497b4d3c2c517264baddce049537106df316554632959c353753abbc8de02738959c29e10f5b9333df1b183d1d6e65b5de10fdb7f111c4a875762f1159015cc87dd1c890b5ea2197a2fcdc432f5bb0f684c201fbac0fcc946ac97453e36bba7a5f6739d043878b825e9230cba748e2fc492435f256f02ac90426b16121fb6c596541e770d7f48746f42d396a4278777a44790657419c8b41ea14e29f8a99029dfbe906459651c4a04184205824b6abb3ff29d8c4c309c60aa0f87f610191da62ff7c33a82037c600000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T315 : Nat := 976929722015625
private noncomputable def S315 : Nat := 31255875
private noncomputable def exps315 : List (Nat × Nat) := [(3, 12), (5, 6), (7, 6)]
private noncomputable def certs315 : List (Nat × Gap) := [(1,⟨rootShift (F315*1) 0x4c95659c74ad190101 1058 4, 14900964, 28033753, 3092689, 5818394⟩), (7,⟨rootShift (F315*7) 0xe79125eae9943b1b4f 1060 4, 1544613, 4753871, 9498935, 29234968⟩), (5,⟨rootShift (F315*5) 0x88ff333f900d29adae 1059 4, 17067990, 30807089, 12849059, 23192075⟩), (35,⟨rootShift (F315*35) 0xcf1eabb8c9e6e1a495 1061 4, 2397107, 2947431, 24873546, 30583975⟩), (3,⟨rootShift (F315*3) 0xb0dcb9897b0307bd6f 1059 4, 6245662, 25192547, 3015101, 12161733⟩), (21,⟨rootShift (F315*21) 0x85b1fca066015606ca 1060 4, 20693573, 22766153, 13659158, 15027201⟩), (15,⟨rootShift (F315*15) 0x9e30bbd658e31117a1 1060 4, 1257300, 10423961, 2765141, 22925095⟩), (105,⟨rootShift (F315*105) 0xef294e7727e191c2b4 1062 4, 10570979, 25832889, 5950440, 14541421⟩)]
private theorem check315 : (certs315.all fun (r,w) => w.check (F315*r) S315) = true := by decide +kernel
private theorem sBound315 : T315 < (S315+1)^2 := by decide +kernel
private theorem matches315 : (certs315.map Prod.fst) = cores (exps315.map Prod.fst) := by decide +kernel
private theorem T_eq_315 : divProd 315 = T315 := by decide +kernel
private theorem fact_315_checked : F315*T315 = factorial 315 := by
  change F315*T315 = factFrom 1 0 (300+15)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_315 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 315) : factorial 315/Q+1 ≠ y^2 := by
  rw [T_eq_315] at hd
  exact exclude exps315 certs315 fact_315_checked (by decide +kernel) (by decide +kernel)
    sBound315 matches315 check315 hQ hd
private noncomputable def F316 : Nat := 0x1973f396dbe6314bf7c98b9b1a779cd873d809bb1042e7a6057e917f39d9d1e09faf6cbf366541b8aa69ccade85ab1632ce335d6bb01b85c0e6d8e28d34cbfc395900721080abb50c1e203fc651ad846ec3136c6cf2388942bf7b6f1bea638f7922257786672c6f9eee677162791d7fb5b95a13a5b0f04c00b54e9ec718666fb8a2529832125319b1f375b67a416399021a74495a548d6bb92756bae539b9b8f7bc62305d377a7c7cc76f7e503a1fd1ac0ef5f8581f2565cfca33bd78427e42496f4a6822bbd8260de4ed2c377a58c38a259a9a41e58e3f9c6c1e3519e5b3bd14879eb85943eb60000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T316 : Nat := 31554496
private noncomputable def S316 : Nat := 5617
private noncomputable def exps316 : List (Nat × Nat) := [(2, 6), (79, 3)]
private noncomputable def certs316 : List (Nat × Gap) := [(1,⟨rootShift (F316*1) 0x195f070b62c1d7bbc9a 1075 4, 689, 4997, 99, 718⟩), (79,⟨rootShift (F316*79) 0x16d5fb43a44abd6878e 1078 4, 3059, 5074, 419, 695⟩), (2,⟨rootShift (F316*2) 0x11f0ad91836246ca3c7 1075 4, 162, 1105, 715, 4877⟩), (158,⟨rootShift (F316*158) 0x1025bbb080a3a46e93b 1078 4, 548, 2509, 873, 3997⟩)]
private theorem check316 : (certs316.all fun (r,w) => w.check (F316*r) S316) = true := by decide +kernel
private theorem sBound316 : T316 < (S316+1)^2 := by decide +kernel
private theorem matches316 : (certs316.map Prod.fst) = cores (exps316.map Prod.fst) := by decide +kernel
private theorem T_eq_316 : divProd 316 = T316 := by decide +kernel
private theorem fact_316_checked : F316*T316 = factorial 316 := by
  change F316*T316 = factFrom 1 0 (300+16)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_316 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 316) : factorial 316/Q+1 ≠ y^2 := by
  rw [T_eq_316] at hd
  exact exclude exps316 certs316 fact_316_checked (by decide +kernel) (by decide +kernel)
    sBound316 matches316 check316 hQ hd
private noncomputable def F317 : Nat := 0x2fdf2a7b73584f26110ab6fba8f4c904c34ae9f72dbad1966ad3f74ee0f27a62405dcc6016a2cbee7d352a3772a379229707dafdbbeb2179d59bd1902d3f58a82ecf29c48253cd22c893627ea73950174e1124b5c5cc650bac3cafbae69239e3333f6a7300f12dd7493041a8b14ea78f6ed5a983550cbc6f612005d155596836e6a7da76326a27ef306359c02aa753e622a78c7892e4816c3b5aab95589c49c10a2b5cd56064cb55c2009e47a0c7de1d5e30863045f1e529f621d3581cbd15f14851a59e119bb6d3c805909ba5cb22bcf16af2951e1aafd082702055fd3db7fe6397dc75955c3d467a800000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T317 : Nat := 317
private noncomputable def S317 : Nat := 17
private noncomputable def exps317 : List (Nat × Nat) := [(317, 1)]
private noncomputable def certs317 : List (Nat × Gap) := [(1,⟨rootShift (F317*1) 0x127ffc29d61c24c94b4 1087 4, 0, 1, 1, 17⟩), (317,⟨rootShift (F317*317) 0x213ffb3dea246e7dbab 1091 4, 9, 13, 7, 10⟩)]
private theorem check317 : (certs317.all fun (r,w) => w.check (F317*r) S317) = true := by decide +kernel
private theorem sBound317 : T317 < (S317+1)^2 := by decide +kernel
private theorem matches317 : (certs317.map Prod.fst) = cores (exps317.map Prod.fst) := by decide +kernel
private theorem T_eq_317 : divProd 317 = T317 := by decide +kernel
private theorem fact_317_checked : F317*T317 = factorial 317 := by
  change F317*T317 = factFrom 1 0 (300+17)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_317 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 317) : factorial 317/Q+1 ≠ y^2 := by
  rw [T_eq_317] at hd
  exact exclude exps317 certs317 fact_317_checked (by decide +kernel) (by decide +kernel)
    sBound317 matches317 check317 hQ hd
private noncomputable def F318 : Nat := 0x1eed4c769a327e981fe78e42265e89a924500da644a568cdbb848dd6213aa2be4ca4f02df3868eb545ca999460d27b5f1fca2bddcaf214899bbb730e7dc35afe84160a55a8d4221ad8dc00b45ce3d7f109bdb3c3fc1ec256801d6624d915d99d64a88f88a64388408cef818f0cf71ecdfd124adf181c592ffae8d1f79e4a508ec08c5fe8962ae00b29f242448f2985bc8661f5a4cdcc7f6cd42890e915e65146e20d42d94e51039485209a0dcb7b34dbfe6136281ec2bf87e5cee8b8adc61263fe502216f413b05b963fc2f6d4fb1ed3fa40c67de7238379f41eb51f26a279b7d67179cb2cdc6bf00000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T318 : Nat := 10226063376
private noncomputable def S318 : Nat := 101124
private noncomputable def exps318 : List (Nat × Nat) := [(2, 4), (3, 4), (53, 4)]
private noncomputable def certs318 : List (Nat × Gap) := [(1,⟨rootShift (F318*1) 0x170440d389e5c74bfc8 1079 4, 49591, 99412, 42907, 86013⟩), (53,⟨rootShift (F318*53) 0x194ae7e3310d9c86b8b 1082 4, 241, 40482, 522, 87683⟩), (3,⟨rootShift (F318*3) 0x1a93c9b8b14ca72e8b6 1080 4, 8504, 55013, 12853, 83147⟩), (159,⟨rootShift (F318*159) 0x1d3493c508a08d45c81 1083 4, 3239, 75362, 1876, 43649⟩), (2,⟨rootShift (F318*2) 0x104673c449a67550f3d 1079 4, 39396, 98801, 4877, 12231⟩), (106,⟨rootShift (F318*106) 0x11e273267df41223cbc 1082 4, 6400, 50637, 7173, 56753⟩), (6,⟨rootShift (F318*6) 0x12cb012e6a1a4d4aa52 1080 4, 67258, 71487, 34623, 36800⟩), (318,⟨rootShift (F318*318) 0x14a6bd0b746ca0a016f 1083 4, 62225, 79246, 25181, 32069⟩)]
private theorem check318 : (certs318.all fun (r,w) => w.check (F318*r) S318) = true := by decide +kernel
private theorem sBound318 : T318 < (S318+1)^2 := by decide +kernel
private theorem matches318 : (certs318.map Prod.fst) = cores (exps318.map Prod.fst) := by decide +kernel
private theorem T_eq_318 : divProd 318 = T318 := by decide +kernel
private theorem fact_318_checked : F318*T318 = factorial 318 := by
  change F318*T318 = factFrom 1 0 (300+18)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_318 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 318) : factorial 318/Q+1 ≠ y^2 := by
  rw [T_eq_318] at hd
  exact exclude exps318 certs318 fact_318_checked (by decide +kernel) (by decide +kernel)
    sBound318 matches318 check318 hQ hd
theorem band_309_319 {n Q y : Nat} (lo : 309 ≤ n) (hi : n < 319) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn309 : n=309
  · subst n; exact exclude_309 hQ hd
  by_cases hn310 : n=310
  · subst n; exact exclude_310 hQ hd
  by_cases hn311 : n=311
  · subst n; exact exclude_311 hQ hd
  by_cases hn312 : n=312
  · subst n; exact exclude_312 hQ hd
  by_cases hn313 : n=313
  · subst n; exact exclude_313 hQ hd
  by_cases hn314 : n=314
  · subst n; exact exclude_314 hQ hd
  by_cases hn315 : n=315
  · subst n; exact exclude_315 hQ hd
  by_cases hn316 : n=316
  · subst n; exact exclude_316 hQ hd
  by_cases hn317 : n=317
  · subst n; exact exclude_317 hQ hd
  by_cases hn318 : n=318
  · subst n; exact exclude_318 hQ hd
  omega

private noncomputable def F319 : Nat := 0x3b17c5461e23225a68021c3e7c67173598de55f5e69fd4dbe696e4649bf4f1e44daf924b19bc20e2fc8662a6bd4a5495195dca71123e09d49b01f0ef7b90a564ebe34bb6f402c465f706bbf20bc67a34be1707b753a78897bb562be7cb73691953c7d10652f98f939f976c6f599d329c51ec859aa9716ba37e312d8049c66edafe09b18324c3c759f1c7c7858e2198a6445eb58dd6e106c19b8c84d7db84c8b5ae139bba79fdd325a70b3bc1b58bc84752e832fbe6e444ee12b3ffaf87d6ac7be39f1e030370e263ee3c62f2fd83ac17365e9e3095b4c43f7593acd4ad8f56d3bab31662b9915a357001000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T319 : Nat := 101761
private noncomputable def S319 : Nat := 319
private noncomputable def exps319 : List (Nat × Nat) := [(11, 2), (29, 2)]
private noncomputable def certs319 : List (Nat × Gap) := [(1,⟨rootShift (F319*1) 0x214d5ac245cb8a8a046 1091 4, 135, 283, 52, 109⟩), (29,⟨rootShift (F319*29) 0x3178f2e0557ba215219 1094 4, 5, 31, 51, 316⟩), (11,⟨rootShift (F319*11) 0x2829f6e4986c2126bce 1093 4, 44, 183, 63, 262⟩), (319,⟨rootShift (F319*319) 0x3baa80bd569b63a6d06 1096 4, 6, 307, 1, 51⟩)]
private theorem check319 : (certs319.all fun (r,w) => w.check (F319*r) S319) = true := by decide +kernel
private theorem sBound319 : T319 < (S319+1)^2 := by decide +kernel
private theorem matches319 : (certs319.map Prod.fst) = cores (exps319.map Prod.fst) := by decide +kernel
private theorem T_eq_319 : divProd 319 = T319 := by decide +kernel
private theorem fact_319_checked : F319*T319 = factorial 319 := by
  change F319*T319 = factFrom 1 0 (300+19)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_319 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 319) : factorial 319/Q+1 ≠ y^2 := by
  rw [T_eq_319] at hd
  exact exclude exps319 certs319 fact_319_checked (by decide +kernel) (by decide +kernel)
    sBound319 matches319 check319 hQ hd
private noncomputable def F320 : Nat := 0x180dab12dcf9042c1bd045b1d169a49830e8bcf6ea248e7223765c3c2031231fc915d9fae73e98060cbe8d8353dae1b4b0be1d724eae338bb71009dc648b8c08f06dee31ce9435aa34630117b9acaa55eac386f93ff9b2d499ce8fd2475a0fdd326e17525d844150edbbad5964ab1909a98af09534668128b093494f616ac816cc74780a4f0785ebb3542358989fb426687282d966edbb0e03a54f6e6da9243412279589d8d0d2dacd5cdf7faf09639ae2b987cb00ffae30c62c5a098c85545ed75cef548122239c121a5d209a8eb083c8a0129c7b7122d4620efa3b94abd5910a657f2d9925b603652b9000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T320 : Nat := 343597383680000000
private noncomputable def S320 : Nat := 586171803
private noncomputable def exps320 : List (Nat × Nat) := [(2, 42), (5, 7)]
private noncomputable def certs320 : List (Nat × Gap) := [(1,⟨rootShift (F320*1) 0x1a194ff48a28be6dc4d 1075 4, 380133704, 439458601, 155988753, 180332863⟩), (5,⟨rootShift (F320*5) 0x1757f289ccc22c1edb1 1076 4, 67948033, 122480670, 322404720, 581155103⟩), (2,⟨rootShift (F320*2) 0x127466b878ea4f1a5aa 1075 4, 161014776, 162838919, 574117703, 580621906⟩), (10,⟨rootShift (F320*10) 0x1081a20870736d6163d 1076 4, 50735809, 226678082, 90622171, 404882869⟩)]
private theorem check320 : (certs320.all fun (r,w) => w.check (F320*r) S320) = true := by decide +kernel
private theorem sBound320 : T320 < (S320+1)^2 := by decide +kernel
private theorem matches320 : (certs320.map Prod.fst) = cores (exps320.map Prod.fst) := by decide +kernel
private theorem T_eq_320 : divProd 320 = T320 := by decide +kernel
private theorem fact_320_checked : F320*T320 = factorial 320 := by
  change F320*T320 = factFrom 1 0 (300+20)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_320 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 320) : factorial 320/Q+1 ≠ y^2 := by
  rw [T_eq_320] at hd
  exact exclude exps320 certs320 fact_320_checked (by decide +kernel) (by decide +kernel)
    sBound320 matches320 check320 hQ hd
private noncomputable def F321 : Nat := 0x5b7876bc5b2f1fe1020b3f77297a9347c9d7c05761a75a8e08f99dbaed691d755f6b48b69ca9c892852cb622944e35db2824ea78c870d9073c53db87c5155020bf7793e3f607a043ae1ed3321c574186273e1baf3d84592aff93f8888f7653ae17d03d0cb24e2e774ed5608f78e769c4b4d9fe9481b2ea2543de8eb28470bfe78bdf257343afc96009d7602f1ba09e8f512800133027529c8eef8c2e57ec329bff4e7b324cb5881f178c5b3eb7605a57dad3ce3a27795d3af302f4407325a4f1e2830be27d10577ddb526fed8b279e54a67def72b2e275a8c64b39752435c70ea7198656b5c1507c89975140000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T321 : Nat := 103041
private noncomputable def S321 : Nat := 321
private noncomputable def exps321 : List (Nat × Nat) := [(3, 2), (107, 2)]
private noncomputable def certs321 : List (Nat × Gap) := [(1,⟨rootShift (F321*1) 0x3588b0f020f09d23a9c 1100 4, 5, 8, 197, 315⟩), (107,⟨rootShift (F321*107) 0x29670f5d2d7ccfcf8ff 1103 4, 28, 299, 3, 32⟩), (3,⟨rootShift (F321*3) 0x3dd0d073b3c66aa0602 1101 4, 65, 303, 62, 289⟩), (321,⟨rootShift (F321*321) 0x2fcebd84b5c7024b7b0 1104 4, 9, 16, 175, 311⟩)]
private theorem check321 : (certs321.all fun (r,w) => w.check (F321*r) S321) = true := by decide +kernel
private theorem sBound321 : T321 < (S321+1)^2 := by decide +kernel
private theorem matches321 : (certs321.map Prod.fst) = cores (exps321.map Prod.fst) := by decide +kernel
private theorem T_eq_321 : divProd 321 = T321 := by decide +kernel
private theorem fact_321_checked : F321*T321 = factorial 321 := by
  change F321*T321 = factFrom 1 0 (300+21)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_321 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 321) : factorial 321/Q+1 ≠ y^2 := by
  rw [T_eq_321] at hd
  exact exclude exps321 certs321 fact_321_checked (by decide +kernel) (by decide +kernel)
    sBound321 matches321 check321 hQ hd
private noncomputable def F322 : Nat := 0x48455cf48057d81ea6c057dfce680e52395a100cc1ceffdbeb898e10a827dda45df1c1e0b4d44eddf611724ff3f714bbe3027682f1fc93a8e49b4023ca5f84300826d67454077c0b93ae659129903757198387c43a2170dc0693932f67131361d8d0b04d5229078bece430b063a8c8e0b948f90db06cd44ffe01889ce5287ff8bb557258543e4b8594271b2672f981d5ae7f6e6e4c73e34893c08eb34f9268e0863b2ed93969a2c4ec790013f0de1ffa4e244ba39ce9877dfd34fe90f9b3b8b5b00c0708289e55da8e054fbf758b01d58988793549d64ac3bfbb7f2ab3c0d6fc036a96a10cdc0f951e0328000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T322 : Nat := 10750371856
private noncomputable def S322 : Nat := 103684
private noncomputable def exps322 : List (Nat × Nat) := [(2, 4), (7, 4), (23, 4)]
private noncomputable def certs322 : List (Nat × Gap) := [(1,⟨rootShift (F322*1) 0x3c3a0009f82b1fa7dbf 1096 4, 48163, 62388, 33428, 43301⟩), (23,⟨rootShift (F322*23) 0x323b804629c85f941b3 1098 4, 21085, 83106, 24041, 94757⟩), (7,⟨rootShift (F322*7) 0x2d86e9a076434e5edb6 1097 4, 8573, 84683, 2350, 23213⟩), (161,⟨rootShift (F322*161) 0x25f8de7cb928847521e 1099 4, 47795, 86384, 20824, 37637⟩), (2,⟨rootShift (F322*2) 0x2a962c2654fe929712c 1096 4, 379, 102721, 158, 42823⟩), (46,⟨rootShift (F322*46) 0x23850a584a47fd6f6d0 1098 4, 82103, 87195, 76508, 81253⟩), (14,⟨rootShift (F322*14) 0x2031448a683310cba65 1097 4, 71653, 101118, 3120, 4403⟩), (322,⟨rootShift (F322*322) 0x35b3628933629c08a8b 1100 4, 745, 10124, 7394, 100479⟩)]
private theorem check322 : (certs322.all fun (r,w) => w.check (F322*r) S322) = true := by decide +kernel
private theorem sBound322 : T322 < (S322+1)^2 := by decide +kernel
private theorem matches322 : (certs322.map Prod.fst) = cores (exps322.map Prod.fst) := by decide +kernel
private theorem T_eq_322 : divProd 322 = T322 := by decide +kernel
private theorem fact_322_checked : F322*T322 = factorial 322 := by
  change F322*T322 = factFrom 1 0 (300+22)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_322 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 322) : factorial 322/Q+1 ≠ y^2 := by
  rw [T_eq_322] at hd
  exact exclude exps322 certs322 fact_322_checked (by decide +kernel) (by decide +kernel)
    sBound322 matches322 check322 hQ hd
private noncomputable def F323 : Nat := 0x8f5f45e9aaad493cb7b48c5241ba86328a58e20bd598fa6460a20b5be77533a824b04579a5e96a68cbb130caa47edace1f091224bf88520882e91a78797a123ded067598d82d452e6a312119288dfa32632ed2ae54866a7024636c4298f2c6baa50cac94964e1d79cd9c30c3c30d09e9520bec8637f46b2057bd799533066a6e550196aae043e7dd4b001f57224e9a1c90a042953574610d9ca26b5624ee71904def79e2f1d761db209b3f3f7bbe067e2c41e36e1efbc6a5e243c0c8789eea9a7a5b660550336de2988c9215b3020f94dd2a37fd58820ebe55eee5424ad4b90e782926828995ea7221e41dad5b80000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T323 : Nat := 104329
private noncomputable def S323 : Nat := 323
private noncomputable def exps323 : List (Nat × Nat) := [(17, 2), (19, 2)]
private noncomputable def certs323 : List (Nat × Gap) := [(1,⟨rootShift (F323*1) 0x55851cc72749a64b038 1108 4, 181, 308, 124, 211⟩), (19,⟨rootShift (F323*19) 0x4e7a7f701e174126e49 1110 4, 18, 31, 187, 322⟩), (17,⟨rootShift (F323*17) 0x52f770560e9a62436bf 1110 4, 146, 229, 95, 149⟩), (323,⟨rootShift (F323*323) 0x4c22a551222d54734b4 1112 4, 25, 159, 39, 248⟩)]
private theorem check323 : (certs323.all fun (r,w) => w.check (F323*r) S323) = true := by decide +kernel
private theorem sBound323 : T323 < (S323+1)^2 := by decide +kernel
private theorem matches323 : (certs323.map Prod.fst) = cores (exps323.map Prod.fst) := by decide +kernel
private theorem T_eq_323 : divProd 323 = T323 := by decide +kernel
private theorem fact_323_checked : F323*T323 = factorial 323 := by
  change F323*T323 = factFrom 1 0 (300+23)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_323 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 323) : factorial 323/Q+1 ≠ y^2 := by
  rw [T_eq_323] at hd
  exact exclude exps323 certs323 fact_323_checked (by decide +kernel) (by decide +kernel)
    sBound323 matches323 check323 hQ hd
private noncomputable def F324 : Nat := 0x315d17546513c5e9509f4903f7c7373db5de06ffffe23e375c042a14b98c7de04262d41391a1656ce198d7c5c6e158d5df886addb91fe3edca660826fc00eb49104a80fcf672c1b683bf6b1f71a346f57e7c01b45dca4e6ec37ca38cb5aa73d029e9e5b425973622225417829cdcef0ab08ecb7c761e1d9cf58a906b24be1a880cfef01d3a5c0cd44bcaacc00c4f6ba1e0b34e66eb369a011cf6b4d84b24306960ceaf3932621256d2aa37b5c27558f827a397792cbf4538856b05736e60dc8515f2e0cc60987efe26b5026abcadcdfebfb953aec5865f04aff2f691eab664848c3c5edfd022baa0a9c5c0000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T324 : Nat := 6746640616477458432
private noncomputable def S324 : Nat := 2597429617
private noncomputable def exps324 : List (Nat × Nat) := [(2, 15), (3, 30)]
private noncomputable def certs324 : List (Nat × Gap) := [(1,⟨rootShift (F324*1) 0x1237de81bfb4b1ce44e 1089 4, 690817481, 2169891623, 687122732, 2158286235⟩), (3,⟨rootShift (F324*3) 0x15095f4b046fe3e003e 1090 4, 109921113, 550156927, 482934832, 2417096551⟩), (2,⟨rootShift (F324*2) 0x19c3b4ffe360d0c3739 1090 4, 533424543, 1313322353, 646147727, 1590853410⟩), (6,⟨rootShift (F324*6) 0x3b802206c8a70c60b69 1091 4, 1041943067, 1743256635, 1142076748, 1910788537⟩)]
private theorem check324 : (certs324.all fun (r,w) => w.check (F324*r) S324) = true := by decide +kernel
private theorem sBound324 : T324 < (S324+1)^2 := by decide +kernel
private theorem matches324 : (certs324.map Prod.fst) = cores (exps324.map Prod.fst) := by decide +kernel
private theorem T_eq_324 : divProd 324 = T324 := by decide +kernel
private theorem fact_324_checked : F324*T324 = factorial 324 := by
  change F324*T324 = factFrom 1 0 (300+24)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_324 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 324) : factorial 324/Q+1 ≠ y^2 := by
  rw [T_eq_324] at hd
  exact exclude exps324 certs324 fact_324_checked (by decide +kernel) (by decide +kernel)
    sBound324 matches324 check324 hQ hd
private noncomputable def F325 : Nat := 0xb33a9d77581c1a42e2b71877a55acf6c132798cb9cf45d574cf39f3567f4fcda64f5494213d6ad427b942c4ba03d5a52a7faddb5913bc2960cada6e9e815efc5c4959ef32952861d5756756aa281f747c1345e78833970aece831593363c53525bf398ddd46ce394ec98be9c15a853bd05107aa554368389580644475764ac0fa7ad400180cb7903fea4479de9d060b01555f87980abca74d8270e7a03b08aedb78877fd90a2693d726b92ff7a482bc8b0465ba5f15ecfff3480da58007a0cfd114b26734543cbf5a21fcd91072b6cb2ab8fa7f721a40845cd456ca52097ade81e3ad9d09cfae55e8b1a12ede1ee00000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T325 : Nat := 34328125
private noncomputable def S325 : Nat := 5859
private noncomputable def exps325 : List (Nat × Nat) := [(5, 6), (13, 3)]
private noncomputable def certs325 : List (Nat × Gap) := [(1,⟨rootShift (F325*1) 0x4c7d0b083f51a28ea66 1112 4, 3013, 4691, 896, 1395⟩), (13,⟨rootShift (F325*13) 0x54db378658ff437f442 1114 4, 1685, 3578, 2487, 5281⟩), (5,⟨rootShift (F325*5) 0x4469d13f49b25efb3ba 1113 4, 3397, 5727, 156, 263⟩), (65,⟨rootShift (F325*65) 0x4be5d5fb4c1de45b0b9 1115 4, 2417, 5204, 503, 1083⟩)]
private theorem check325 : (certs325.all fun (r,w) => w.check (F325*r) S325) = true := by decide +kernel
private theorem sBound325 : T325 < (S325+1)^2 := by decide +kernel
private theorem matches325 : (certs325.map Prod.fst) = cores (exps325.map Prod.fst) := by decide +kernel
private theorem T_eq_325 : divProd 325 = T325 := by decide +kernel
private theorem fact_325_checked : F325*T325 = factorial 325 := by
  change F325*T325 = factFrom 1 0 (300+25)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_325 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 325) : factorial 325/Q+1 ≠ y^2 := by
  rw [T_eq_325] at hd
  exact exclude exps325 certs325 fact_325_checked (by decide +kernel) (by decide +kernel)
    sBound325 matches325 check325 hQ hd
private noncomputable def F326 : Nat := 0x11ffa9cb824904b97251b09b1469d2060db80d5449aa03b77e76becdda91065ad8f1c93b5b4bcb10829d0e182b601cf5feee406f12c7aacf09535f72ba04dfbeaf4eb9209ae4d9309d6608358afbb70adf939c2e37ee11b3f3426f988e8c1ef441142f78b2fd438ae9652651037f63070ced7c77b963a86cc81544eed4c57f223ac18d0fbf640256b9a215b3bfbecbf8bed67780f6f641663620c39b980eb5bb1df49eb55ac10f77c02933a386cb39b381798a981336bf33b29c3c5503ead4f34413ab25f495d385675608f117f79c02bd8154a4ebdbbbc659274b9e71ee67060d1a7287ae2885327a8c41b5394060e6900000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T326 : Nat := 106276
private noncomputable def S326 : Nat := 326
private noncomputable def exps326 : List (Nat × Nat) := [(2, 2), (163, 2)]
private noncomputable def certs326 : List (Nat × Gap) := [(1,⟨rootShift (F326*1) 0x78af187640f0d3c4193 1121 4, 3, 19, 49, 310⟩), (163,⟨rootShift (F326*163) 0x973e4014972c0196cf2 1124 4, 85, 93, 287, 314⟩), (2,⟨rootShift (F326*2) 0x555621aeb2a88eb583a 1121 4, 11, 223, 15, 304⟩), (326,⟨rootShift (F326*326) 0xd5e3dfecb61b72354a0 1125 4, 71, 266, 67, 251⟩)]
private theorem check326 : (certs326.all fun (r,w) => w.check (F326*r) S326) = true := by decide +kernel
private theorem sBound326 : T326 < (S326+1)^2 := by decide +kernel
private theorem matches326 : (certs326.map Prod.fst) = cores (exps326.map Prod.fst) := by decide +kernel
private theorem T_eq_326 : divProd 326 = T326 := by decide +kernel
private theorem fact_326_checked : F326*T326 = factorial 326 := by
  change F326*T326 = factFrom 1 0 (300+26)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_326 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 326) : factorial 326/Q+1 ≠ y^2 := by
  rw [T_eq_326] at hd
  exact exclude exps326 certs326 fact_326_checked (by decide +kernel) (by decide +kernel)
    sBound326 matches326 check326 hQ hd
private noncomputable def F327 : Nat := 0x16d9a0a69563f754c729e2dcf42dbb615951a65a6e98a2c92f9c0323a6f5b17979b53567bf4aed16f44d7adc1d86951c11e5717bca081455d6b0831896114534201a0be22a06dcfacb8afd61d276aeae15e52bcb758fe3f46afb3ae94c5bbfb6a76a5f5983a0481bf04199b5682bd6db7ba761fe1c790d587cfc9168cbf1f8d9ed4290bf4ea9218cda84fa7ff458abd4e1bd11eac2882ac854a4f8b95669de1444cb5ce98a463f968c68c28c694dd1e708b760e49cfe014bb321f7feabb054bc208aed60c2ce1cf058ae9536174bc1f0a415609bfe13155f781b966627e81e2b4a7213df29cf99ee6efafdd74e84a16161c00000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T327 : Nat := 106929
private noncomputable def S327 : Nat := 327
private noncomputable def exps327 : List (Nat × Nat) := [(3, 2), (109, 2)]
private noncomputable def certs327 : List (Nat × Gap) := [(1,⟨rootShift (F327*1) 0xd637cab3af541693062 1125 4, 10, 11, 291, 320⟩), (109,⟨rootShift (F327*109) 0xa42598627f556b38082 1128 4, 36, 149, 65, 269⟩), (3,⟨rootShift (F327*3) 0xf75b8980c30c8f437c4 1126 4, 5, 88, 17, 299⟩), (327,⟨rootShift (F327*327) 0xbd8a5bd14826fe0fdc3 1129 4, 133, 258, 83, 161⟩)]
private theorem check327 : (certs327.all fun (r,w) => w.check (F327*r) S327) = true := by decide +kernel
private theorem sBound327 : T327 < (S327+1)^2 := by decide +kernel
private theorem matches327 : (certs327.map Prod.fst) = cores (exps327.map Prod.fst) := by decide +kernel
private theorem T_eq_327 : divProd 327 = T327 := by decide +kernel
private theorem fact_327_checked : F327*T327 = factorial 327 := by
  change F327*T327 = factFrom 1 0 (300+27)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_327 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 327) : factorial 327/Q+1 ≠ y^2 := by
  rw [T_eq_327] at hd
  exact exclude exps327 certs327 fact_327_checked (by decide +kernel) (by decide +kernel)
    sBound327 matches327 check327 hQ hd
private noncomputable def F328 : Nat := 0x11b9c43fc6f4d4af4b2b84d0b6844d86f3031c91e4434e61b7bd03b77a3ee9229f520597fee0faad87defbe85bbf2e898fd88898dfedfaa3d0f1af16b4f9f4c0203fe2ef22e5af4ea0cdcf8d5fe216ccb3547f99a29e92a5cccf7623c18d5959985008abb79779bb14287197e14c2f4855a1ca5fe861baf68908f2706e33e7fd7e3939ba8659025b29bfcfbc02bdef2adb45310eb966a880e2f8782dd8bcc123003b58c1408c087729461c9a67a99768b389e38d58e88b0746d8cef0d7ca2774cc2ac4d797e4c6ca396030062213ab13eec404b0eb0821f7fcc62581c11ec84a516a9b036fc2c2e09c5d3cab6609772161e000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T328 : Nat := 11574317056
private noncomputable def S328 : Nat := 107584
private noncomputable def exps328 : List (Nat × Nat) := [(2, 12), (41, 4)]
private noncomputable def certs328 : List (Nat × Gap) := [(1,⟨rootShift (F328*1) 0x799c2137f29125703cd 1121 4, 43081, 90133, 33675, 70454⟩), (41,⟨rootShift (F328*41) 0x97f02cb013963f57951 1123 4, 8909, 72391, 8702, 70709⟩), (2,⟨rootShift (F328*2) 0x55fdbd74f7b5a4961fa 1121 4, 73840, 100357, 6413, 8716⟩), (82,⟨rootShift (F328*82) 0xd6df7f6208545867a1f 1124 4, 34343, 88246, 30468, 78289⟩)]
private theorem check328 : (certs328.all fun (r,w) => w.check (F328*r) S328) = true := by decide +kernel
private theorem sBound328 : T328 < (S328+1)^2 := by decide +kernel
private theorem matches328 : (certs328.map Prod.fst) = cores (exps328.map Prod.fst) := by decide +kernel
private theorem T_eq_328 : divProd 328 = T328 := by decide +kernel
private theorem fact_328_checked : F328*T328 = factorial 328 := by
  change F328*T328 = factFrom 1 0 (300+28)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_328 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 328) : factorial 328/Q+1 ≠ y^2 := by
  rw [T_eq_328] at hd
  exact exclude exps328 certs328 fact_328_checked (by decide +kernel) (by decide +kernel)
    sBound328 matches328 check328 hQ hd
theorem band_319_329 {n Q y : Nat} (lo : 319 ≤ n) (hi : n < 329) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn319 : n=319
  · subst n; exact exclude_319 hQ hd
  by_cases hn320 : n=320
  · subst n; exact exclude_320 hQ hd
  by_cases hn321 : n=321
  · subst n; exact exclude_321 hQ hd
  by_cases hn322 : n=322
  · subst n; exact exclude_322 hQ hd
  by_cases hn323 : n=323
  · subst n; exact exclude_323 hQ hd
  by_cases hn324 : n=324
  · subst n; exact exclude_324 hQ hd
  by_cases hn325 : n=325
  · subst n; exact exclude_325 hQ hd
  by_cases hn326 : n=326
  · subst n; exact exclude_326 hQ hd
  by_cases hn327 : n=327
  · subst n; exact exclude_327 hQ hd
  by_cases hn328 : n=328
  · subst n; exact exclude_328 hQ hd
  omega

private noncomputable def F329 : Nat := 0x252b48975a4b23ca314c99bcd9b3f11bf2036121837236308e255f340fbc132c4c33cc31e9d5ff64b10ebbc8841ff424c795aee919d1e3b938852ff99c74a7d696b9853417837234b56cc6b11738024ba0205052cf32899a8a521e4731b428bdbe56bbec67b03c8ebc5130007396832f9bd7f9a98ca518e54d25b60d5eefac08cb17921d38b1457f9c64ff40e379aad4b3b0397107d2c88a8cfb74b55063c4db0a93ef19d1fe670df4f58f878c22b5112a19ccf1efe35bd76cc60b824af4d233fdb8eb395844b4e65e70f5b1580750df3ef403937e16e753fb9de9f4e2f19030d62d78ec5c38123897f9029f45d18556d7ccee000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T329 : Nat := 108241
private noncomputable def S329 : Nat := 329
private noncomputable def exps329 : List (Nat × Nat) := [(7, 2), (47, 2)]
private noncomputable def certs329 : List (Nat × Gap) := [(1,⟨rootShift (F329*1) 0xa7f613d068e4356412e 1133 4, 129, 281, 101, 220⟩), (47,⟨rootShift (F329*47) 0xc3ff50450d4d91463e4 1136 4, 103, 111, 219, 236⟩), (7,⟨rootShift (F329*7) 0xfdeefb8f76c150db1aa 1135 4, 190, 293, 107, 165⟩), (329,⟨rootShift (F329*329) 0x9428f8cdd522bf81957 1137 4, 25, 314, 9, 113⟩)]
private theorem check329 : (certs329.all fun (r,w) => w.check (F329*r) S329) = true := by decide +kernel
private theorem sBound329 : T329 < (S329+1)^2 := by decide +kernel
private theorem matches329 : (certs329.map Prod.fst) = cores (exps329.map Prod.fst) := by decide +kernel
private theorem T_eq_329 : divProd 329 = T329 := by decide +kernel
private theorem fact_329_checked : F329*T329 = factorial 329 := by
  change F329*T329 = factFrom 1 0 (300+29)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_329 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 329) : factorial 329/Q+1 ≠ y^2 := by
  rw [T_eq_329] at hd
  exact exclude exps329 certs329 fact_329_checked (by decide +kernel) (by decide +kernel)
    sBound329 matches329 check329 hQ hd
private noncomputable def F330 : Nat := 0xa6125f0c44898a036f65c279882578dab8fd80ea5a01594001b0fc11a59200fec31d2060ebe0f29223d2b5b024db5e3985acadbeccac762dfe1f8afb516ae36604d7fd68c43c000b635a9e1ce484771702674e8f4d098590e46880140341a69dd684fee5e43c4ac6be17477316c1144e7697d1f43f52ebe9a223fc4c2a2cc3b8c1b59bb8b9d065556753299ba536d869f6efba1e896886461098af176eb7344da4d9cec9141c7345796c513f556752422611d2d4d3a1892563cebadbcf764e5731f96fe1a2df4034ba43ba9b2cb65afe2803dcaa5372c0dfd9f216922f1a077352415f85dd9cd979dab14cf4ca60c0000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T330 : Nat := 140640861824100000000
private noncomputable def S330 : Nat := 11859210000
private noncomputable def exps330 : List (Nat × Nat) := [(2, 8), (3, 8), (5, 8), (11, 8)]
private noncomputable def certs330 : List (Nat × Gap) := [(1,⟨rootShift (F330*1) 0x4f75ec813e0810d9372 1112 4, 3032727327, 3790153279, 9205253083, 11504272028⟩), (11,⟨rootShift (F330*11) 0x5fd5488287a52156ba6 1114 4, 1588308617, 2418389299, 7304455076, 11121904019⟩), (5,⟨rootShift (F330*5) 0x47125eab9c772a90467 1113 4, 1865787310, 9476210957, 537856623, 2731738391⟩), (55,⟨rootShift (F330*55) 0x55b73c5152e920fde57 1115 4, 2266274347, 5212486915, 3118914125, 7173579442⟩), (3,⟨rootShift (F330*3) 0x5bc0d496446239bdf1b 1113 4, 4607598793, 11332341660, 995558415, 2448565643⟩), (33,⟨rootShift (F330*33) 0x6ea8986a00085ef354e 1115 4, 2361495547, 10158358529, 1516192051, 6522147574⟩), (15,⟨rootShift (F330*15) 0x52110c71bdb5268fc6d 1114 4, 10593352930, 10887275619, 8214530069, 8442450047⟩), (165,⟨rootShift (F330*165) 0x62f9ddb0d49126c8048 1116 4, 6876121697, 8279676146, 5832813026, 7023407235⟩), (2,⟨rootShift (F330*2) 0x705fd31848d864559ac 1113 4, 3108625851, 10222933016, 2219558315, 7299172389⟩), (22,⟨rootShift (F330*22) 0x43c3a6a454ccec064ea 1114 4, 3075748824, 4112809325, 6747107789, 9022052651⟩), (10,⟨rootShift (F330*10) 0x6482b97b5c662129c90 1114 4, 1735133164, 1950084969, 10529331405, 11833726271⟩), (110,⟨rootShift (F330*110) 0x79386be18ca00c30444 1116 4, 1126689287, 9849679699, 287454551, 2512969004⟩), (6,⟨rootShift (F330*6) 0x40e11c7c3b75c53a549 1113 4, 3717040223, 7078654922, 2602263860, 4955697753⟩), (66,⟨rootShift (F330*66) 0x4e3f5785d3f3044fd1b 1115 4, 2363760337, 4462823870, 6029303243, 11383437657⟩), (30,⟨rootShift (F330*30) 0x740f480eea6eb9e1061 1115 4, 761754076, 9861764229, 590181137, 7640559347⟩), (330,⟨rootShift (F330*330) 0x45fc93acc2defadc2b3 1116 4, 544736899, 2393251368, 2374344198, 10431462437⟩)]
private theorem check330 : (certs330.all fun (r,w) => w.check (F330*r) S330) = true := by decide +kernel
private theorem sBound330 : T330 < (S330+1)^2 := by decide +kernel
private theorem matches330 : (certs330.map Prod.fst) = cores (exps330.map Prod.fst) := by decide +kernel
private theorem T_eq_330 : divProd 330 = T330 := by decide +kernel
private theorem fact_330_checked : F330*T330 = factorial 330 := by
  change F330*T330 = factFrom 1 0 (300+30)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_330 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 330) : factorial 330/Q+1 ≠ y^2 := by
  rw [T_eq_330] at hd
  exact exclude exps330 certs330 fact_330_checked (by decide +kernel) (by decide +kernel)
    sBound330 matches330 check330 hQ hd
private noncomputable def F331 : Nat := 0x4f228373b09acf38d1e187662ac3edc47a0a461c293ba4ce90c2a9d9a7bf80f1dab94b15e31e780df33a489a9515b2971d47e845609642df3b2139383bb834320aeb1b82660b3b7da760c6f108ed61784580bc707f462983c3e1ac9ea1dac4a5f9c0e7eecdddb90cf900900543f7ad6f49c4fba128c1a00a659bf0d77af61cfb01e7f5fc1b387ca9843659b7ef3ee22634c08de29e69d0954a0ba6ad38d74ce18cbb019aa0f7ac49aca82a9f4a87f0b8473483a5f310a2d7fd2ba480c9ebc92572041f53eb541e153e0f3021f55f19e0245b22422919437d6867cdcef39fa46e0f628eb744b47af25711e5434652742452aed23d388c000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T331 : Nat := 331
private noncomputable def S331 : Nat := 18
private noncomputable def exps331 : List (Nat × Nat) := [(331, 1)]
private noncomputable def certs331 : List (Nat × Gap) := [(1,⟨rootShift (F331*1) 0x1cc717b1791efb34402f 1146 4, 8, 15, 7, 13⟩), (331,⟨rootShift (F331*331) 0x194ee9969f646e7770e0 1150 4, 4, 7, 7, 12⟩)]
private theorem check331 : (certs331.all fun (r,w) => w.check (F331*r) S331) = true := by decide +kernel
private theorem sBound331 : T331 < (S331+1)^2 := by decide +kernel
private theorem matches331 : (certs331.map Prod.fst) = cores (exps331.map Prod.fst) := by decide +kernel
private theorem T_eq_331 : divProd 331 = T331 := by decide +kernel
private theorem fact_331_checked : F331*T331 = factorial 331 := by
  change F331*T331 = factFrom 1 0 (300+31)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_331 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 331) : factorial 331/Q+1 ≠ y^2 := by
  rw [T_eq_331] at hd
  exact exclude exps331 certs331 fact_331_checked (by decide +kernel) (by decide +kernel)
    sBound331 matches331 check331 hQ hd
private noncomputable def F332 : Nat := 0x3cd5f89ecccfc05715a953d64a45fbde47e51da1c838d9f6c24da1e69c15ea34f7ab9e1809032bb96aae0d148c0750d8a749bf9abf02e18b2b8fbfc6bf5b67a22dc6fcced2843b42c20098f04bd54ba31a4445ccea261b87ab6ef2c5fb2ec6d0d43765a37ac60679877f1d004b706799f78802e215be9544c01f4a4cb0ba3ac55992c5f2ad0fe391f6617303a5ad505249c6879bd2430098d2068119cf2ac5dc7a0312a956402127a7d9504b7c5f2427404a42f1a8afffbbc87646f21397b866375248c39de8be7f96e771bd4750e06cb155c777de7d546634b09123175f69ee9115ebe004a8538461b47f58524d9526bccb83c8a6400000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T332 : Nat := 36594368
private noncomputable def S332 : Nat := 6049
private noncomputable def exps332 : List (Nat × Nat) := [(2, 6), (83, 3)]
private noncomputable def certs332 : List (Nat × Gap) := [(1,⟨rootShift (F332*1) 0x10692b77ab5b1fa17331 1141 4, 2767, 4626, 1094, 1829⟩), (83,⟨rootShift (F332*83) 0x1cd236735d04b3681597 1145 4, 2205, 5114, 2039, 4729⟩), (2,⟨rootShift (F332*2) 0x173559eee681d069df12 1142 4, 899, 4522, 333, 1675⟩), (166,⟨rootShift (F332*166) 0x14612f29ce43a1c4d460 1145 4, 2927, 3856, 2697, 3553⟩)]
private theorem check332 : (certs332.all fun (r,w) => w.check (F332*r) S332) = true := by decide +kernel
private theorem sBound332 : T332 < (S332+1)^2 := by decide +kernel
private theorem matches332 : (certs332.map Prod.fst) = cores (exps332.map Prod.fst) := by decide +kernel
private theorem T_eq_332 : divProd 332 = T332 := by decide +kernel
private theorem fact_332_checked : F332*T332 = factorial 332 := by
  change F332*T332 = factFrom 1 0 (300+32)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_332 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 332) : factorial 332/Q+1 ≠ y^2 := by
  rw [T_eq_332] at hd
  exact exclude exps332 certs332 fact_332_checked (by decide +kernel) (by decide +kernel)
    sBound332 matches332 check332 hQ hd
private noncomputable def F333 : Nat := 0x4e6c5ea718c8a4816d6c4a2d1b89ec22a3dc2a8af03ac8c8e29b1f0964c187f4a1c1bef984b3cfcdbccef3965c1eddc460d128b2cf4ff7d291d4db1ef1d847654564600f0ac75cac5bcb57cf57f5ff67c7b6cfef04122b55aa96b2992cd6455ec0691d9aee07c1c728b08528a60214bfb2d576b9949fec7f25a51e7e0ab48c223993ce6e69c4d934dad3282f143e7bf6af06e4b1438f6b697627c57de3175e2bef4606970df80ea610254c56edd7820fea8d8299ce33af056ca4f1210c969c6e0adf28b52b88de340746cfba7c5c02e3a296f6358750c0131be9a91d332c5dea2adf1deb722b66e29c1394e08aca917e2d85fdcecdb0000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T333 : Nat := 36926037
private noncomputable def S333 : Nat := 6076
private noncomputable def exps333 : List (Nat × Nat) := [(3, 6), (37, 3)]
private noncomputable def certs333 : List (Nat × Gap) := [(1,⟨rootShift (F333*1) 0x1ce86facc56519bae764 1146 4, 2248, 3279, 2671, 3896⟩), (37,⟨rootShift (F333*37) 0x13027f34023061711e81 1148 4, 2053, 2704, 3100, 4083⟩), (3,⟨rootShift (F333*3) 0x10b0a4d35295da003020 1146 4, 3523, 6052, 1081, 1857⟩), (111,⟨rootShift (F333*111) 0x15f358b9318d950c1f72 1149 4, 1605, 3827, 2003, 4776⟩)]
private theorem check333 : (certs333.all fun (r,w) => w.check (F333*r) S333) = true := by decide +kernel
private theorem sBound333 : T333 < (S333+1)^2 := by decide +kernel
private theorem matches333 : (certs333.map Prod.fst) = cores (exps333.map Prod.fst) := by decide +kernel
private theorem T_eq_333 : divProd 333 = T333 := by decide +kernel
private theorem fact_333_checked : F333*T333 = factorial 333 := by
  change F333*T333 = factFrom 1 0 (300+33)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_333 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 333) : factorial 333/Q+1 ≠ y^2 := by
  rw [T_eq_333] at hd
  exact exclude exps333 certs333 fact_333_checked (by decide +kernel) (by decide +kernel)
    sBound333 matches333 check333 hQ hd
private noncomputable def F334 : Nat := 0x844c26aced19e326b7e0768f7950e8e91af99c5df89375a92cd2976f203f50326eff7ffc42321dffc5a15ba19e3896435bfade1dbfaa950c4345ba548bcea6cda8f01d1eccdffd0fb9ca9409aadf0e22fd1cb1d4448b991915ff19b2272e078fa5d926f0865d1febf7322ae4a390dc7edd29f4ea72246a499c4f087fb0e5b1ed5003e148ae3b88c91004e2ebb89646a524bd52e08d601453d6f9f1a4cb281939ba49b061a36456164ce4ade100185139d9c1dfe57a209e311383c6607106bfd34bc4557812588f637ff63952e27fbb7e0cf3b93cec3497fdfbea446605e5fb9f1232fd3bf09138564c200b76820915a909aacd625a39bb88000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T334 : Nat := 111556
private noncomputable def S334 : Nat := 334
private noncomputable def exps334 : List (Nat × Nat) := [(2, 2), (167, 2)]
private noncomputable def certs334 : List (Nat × Gap) := [(1,⟨rootShift (F334*1) 0x1641c29e0b88d1149aa2 1154 4, 47, 330, 1, 7⟩), (167,⟨rootShift (F334*167) 0x371cfd533cdbf064b2a4 1158 4, 260, 317, 73, 89⟩), (2,⟨rootShift (F334*2) 0x3ef3b316e4bc01d6c16e 1155 4, 182, 295, 29, 47⟩), (334,⟨rootShift (F334*334) 0x26f88feb845c01ee4e6d 1158 4, 107, 220, 125, 257⟩)]
private theorem check334 : (certs334.all fun (r,w) => w.check (F334*r) S334) = true := by decide +kernel
private theorem sBound334 : T334 < (S334+1)^2 := by decide +kernel
private theorem matches334 : (certs334.map Prod.fst) = cores (exps334.map Prod.fst) := by decide +kernel
private theorem T_eq_334 : divProd 334 = T334 := by decide +kernel
private theorem fact_334_checked : F334*T334 = factorial 334 := by
  change F334*T334 = factFrom 1 0 (300+34)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_334 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 334) : factorial 334/Q+1 ≠ y^2 := by
  rw [T_eq_334] at hd
  exact exclude exps334 certs334 fact_334_checked (by decide +kernel) (by decide +kernel)
    sBound334 matches334 check334 hQ hd
private noncomputable def F335 : Nat := 0xac17736845c1bbd5be598e60b828c7fecabe1ff34fba5ea0e5c79261a3708ae3095737db09a42d59da4835ad4cde9955f9051ef1f1d4e6ae3234b82b0a28a4cc2a6d8b5303993086177daf7de9a5b4f4bfb7d24198d433fc0ef7118e70506677e209e8a266c16c2991bad87cd3aab40668a4c624986a6ce28bd098cc676e9b476dc756f23b617a46976db6204eced8561ffe57b5e3137ca38dbdbf055f0bfb14f148799a539885cef146a579d95a793a73a098bf50671c1a5e8e06dbe5eff4a12b309e9ab83f112863d0219038cd2680f1dff2853ad9308d54741cb8b908a406121f01c98a10017645dd68b3b1d161a1dd7e928a994e1549e0000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T335 : Nat := 112225
private noncomputable def S335 : Nat := 335
private noncomputable def exps335 : List (Nat × Nat) := [(5, 2), (67, 2)]
private noncomputable def certs335 : List (Nat × Gap) := [(1,⟨rootShift (F335*1) 0x27077c6a67d4fe77ffa7 1158 4, 80, 319, 79, 315⟩), (67,⟨rootShift (F335*67) 0x26253bfdd5b799458a28 1161 4, 25, 334, 14, 187⟩), (5,⟨rootShift (F335*5) 0x22e8a8212396070f54b3 1159 4, 89, 165, 130, 241⟩), (335,⟨rootShift (F335*335) 0x221e4a86f79f24e9ee94 1162 4, 146, 253, 131, 227⟩)]
private theorem check335 : (certs335.all fun (r,w) => w.check (F335*r) S335) = true := by decide +kernel
private theorem sBound335 : T335 < (S335+1)^2 := by decide +kernel
private theorem matches335 : (certs335.map Prod.fst) = cores (exps335.map Prod.fst) := by decide +kernel
private theorem T_eq_335 : divProd 335 = T335 := by decide +kernel
private theorem fact_335_checked : F335*T335 = factorial 335 := by
  change F335*T335 = factFrom 1 0 (300+35)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_335 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 335) : factorial 335/Q+1 ≠ y^2 := by
  rw [T_eq_335] at hd
  exact exclude exps335 certs335 fact_335_checked (by decide +kernel) (by decide +kernel)
    sBound335 matches335 check335 hQ hd
private noncomputable def F336 : Nat := 0x197f075ae7dbb89713652a7b32e541c7054ef276ce6dfeede890a7925b239f0e72c0857b869c14af522c888ece9e6bc5507cb6b9b8d6e42345d42d54603fde8aa36e451fa0555b4b113c8d760cc462f61fc507bf60800b88999db32eaccc3ad272fdd3999699c4b106eab9c969855489a9c1bd38c1c89f2059a9292e8737473946dd89dd3a9566bb9acfca2855de999eadcf433325b06d3a0d0421fd972670ce393cc13786a637b429b59e868bba8d76b000bda330f0ede769383122d87a5fd784adc442dc8755ce5c9f5db755ce7cc03820c59d6e673fb260ebf8f97af1f8fc0aa1c8ef1b6d8b78909eed4cab46fab3f6b678263fa60000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T336 : Nat := 18339723085451720682110976
private noncomputable def S336 : Nat := 4282490290176
private noncomputable def exps336 : List (Nat × Nat) := [(2, 40), (3, 10), (7, 10)]
private noncomputable def certs336 : List (Nat × Gap) := [(1,⟨rootShift (F336*1) 0xcacc1c1cf2953dae7a3 1129 4, 1464245655463, 1850326966783, 2494374729244, 3152072747877⟩), (7,⟨rootShift (F336*7) 0x994ce3e284454890384 1130 4, 2177942651687, 2472096341126, 2950501587911, 3348997355055⟩), (3,⟨rootShift (F336*3) 0xea2b8f59452e9d278cc 1130 4, 239739561925, 676979896389, 1394648161084, 3938226799151⟩), (21,⟨rootShift (F336*21) 0xb10418874196fa3b2cf 1131 4, 4062494313235, 4112405781053, 171757847492, 173868050145⟩), (2,⟨rootShift (F336*2) 0x8f663bb9d34116f26c9 1129 4, 1369966105536, 2323267415197, 1343322349237, 2278083398908⟩), (14,⟨rootShift (F336*14) 0xd8cca7eba6a2db2ee62 1131 4, 2771921476195, 3868872273333, 1227340156217, 1713043584068⟩), (6,⟨rootShift (F336*6) 0xa595537f3f9e2171aa9 1130 4, 1894855493588, 3820449362705, 458657607945, 924755566798⟩), (42,⟨rootShift (F336*42) 0xfa56a325aeb99ccc23f 1132 4, 137669653121, 1484717213712, 373213779375, 4024975076719⟩)]
private theorem check336 : (certs336.all fun (r,w) => w.check (F336*r) S336) = true := by decide +kernel
private theorem sBound336 : T336 < (S336+1)^2 := by decide +kernel
private theorem matches336 : (certs336.map Prod.fst) = cores (exps336.map Prod.fst) := by decide +kernel
private theorem T_eq_336 : divProd 336 = T336 := by decide +kernel
private theorem fact_336_checked : F336*T336 = factorial 336 := by
  change F336*T336 = factFrom 1 0 (300+36)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_336 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 336) : factorial 336/Q+1 ≠ y^2 := by
  rw [T_eq_336] at hd
  exact exclude exps336 certs336 fact_336_checked (by decide +kernel) (by decide +kernel)
    sBound336 matches336 check336 hQ hd
private noncomputable def F337 : Nat := 0x182c8beb25c709d96558f9583100629e43f6de5acc55a399ebf62cea6fe13f1caa7a250bdf664c8ccf3cc4592bbbda9089124c73983a18bb5657f7ae97d5782686e8f97d8646d5af60fafec27365c3ef3a9fd8261ce50d744c06542cba79cc7166b3699d531c353d4f38cbe211965f8d88baceee537d709b08222354cffebb1239f9acb91a26fad5f6487ad1b6fe9ef4c5d6d106390f0e024b301e5c23f2bdc19f52dde6d6808d4452189e24a2b1ff2c98c48e3d094523782e0f255a8d735025cc44398c790d06084cb8a24d06e96ef5d05280f6a3a684d0a544f4dfdd920cc713436442f07732a5e3245312aa7cc6e8f3a1312553d9095b33b313600000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T337 : Nat := 337
private noncomputable def S337 : Nat := 18
private noncomputable def exps337 : List (Nat × Nat) := [(337, 1)]
private noncomputable def certs337 : List (Nat × Gap) := [(1,⟨rootShift (F337*1) 0x68227deee044822551fb 1171 4, 17, 18, 1, 1⟩), (337,⟨rootShift (F337*337) 0x5ac2e3b0ff56a5c767d6 1175 4, 3, 17, 2, 11⟩)]
private theorem check337 : (certs337.all fun (r,w) => w.check (F337*r) S337) = true := by decide +kernel
private theorem sBound337 : T337 < (S337+1)^2 := by decide +kernel
private theorem matches337 : (certs337.map Prod.fst) = cores (exps337.map Prod.fst) := by decide +kernel
private theorem T_eq_337 : divProd 337 = T337 := by decide +kernel
private theorem fact_337_checked : F337*T337 = factorial 337 := by
  change F337*T337 = factFrom 1 0 (300+37)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_337 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 337) : factorial 337/Q+1 ≠ y^2 := by
  rw [T_eq_337] at hd
  exact exclude exps337 certs337 fact_337_checked (by decide +kernel) (by decide +kernel)
    sBound337 matches337 check337 hQ hd
private noncomputable def F338 : Nat := 0x124150d74a5b6a9496eda7188403b26b4e9de72f22b51a8d877a4e6e14afa7463386f2c0f220eb5a0766c2af73ed583549a2be3a572fd32509a8508e06f9343796dcc42f244cb02c3d5e32b5abff95d5985bcf4c672bb16c76f8620e414202a358db9882a2d853033f621ce3d4bdabdb12d3c0f3a5fdb9e169848a81a3cccfb4218feedc8a3e54bf39a3129397ee1b8db821cb4c7342b2ed57357bd80c9713531631791883f008277972e1f5c967c9ab2116ef70ee530fdbd5a96ee049d50edfbed50544079fa352648312d93198bfff310c630037e414cf49c21d27942f027cc997a11fc0ed70d932b190c1812a71fa7af03cc6990a5d4f5e1ed80000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T338 : Nat := 38614472
private noncomputable def S338 : Nat := 6214
private noncomputable def exps338 : List (Nat × Nat) := [(2, 3), (13, 6)]
private noncomputable def certs338 : List (Nat × Gap) := [(1,⟨rootShift (F338*1) 0x3beaa84fd8903370a38c 1167 4, 228, 5435, 191, 4553⟩), (13,⟨rootShift (F338*13) 0x213c5b36f8568fbe6ccd 1168 4, 560, 5919, 79, 835⟩), (2,⟨rootShift (F338*2) 0x2a5e1196fd5bf3d2b984 1167 4, 2950, 3641, 3061, 3778⟩), (26,⟨rootShift (F338*26) 0x2f00a204a8fa058bb25b 1169 4, 390, 4189, 529, 5682⟩)]
private theorem check338 : (certs338.all fun (r,w) => w.check (F338*r) S338) = true := by decide +kernel
private theorem sBound338 : T338 < (S338+1)^2 := by decide +kernel
private theorem matches338 : (certs338.map Prod.fst) = cores (exps338.map Prod.fst) := by decide +kernel
private theorem T_eq_338 : divProd 338 = T338 := by decide +kernel
private theorem fact_338_checked : F338*T338 = factorial 338 := by
  change F338*T338 = factFrom 1 0 (300+38)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_338 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 338) : factorial 338/Q+1 ≠ y^2 := by
  rw [T_eq_338] at hd
  exact exclude exps338 certs338 fact_338_checked (by decide +kernel) (by decide +kernel)
    sBound338 matches338 check338 hQ hd
theorem band_329_339 {n Q y : Nat} (lo : 329 ≤ n) (hi : n < 339) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn329 : n=329
  · subst n; exact exclude_329 hQ hd
  by_cases hn330 : n=330
  · subst n; exact exclude_330 hQ hd
  by_cases hn331 : n=331
  · subst n; exact exclude_331 hQ hd
  by_cases hn332 : n=332
  · subst n; exact exclude_332 hQ hd
  by_cases hn333 : n=333
  · subst n; exact exclude_333 hQ hd
  by_cases hn334 : n=334
  · subst n; exact exclude_334 hQ hd
  by_cases hn335 : n=335
  · subst n; exact exclude_335 hQ hd
  by_cases hn336 : n=336
  · subst n; exact exclude_336 hQ hd
  by_cases hn337 : n=337
  · subst n; exact exclude_337 hQ hd
  by_cases hn338 : n=338
  · subst n; exact exclude_338 hQ hd
  omega

private noncomputable def F339 : Nat := 0x1fba9c2758358e2607025b0bd478102a133efcfd7cc59e5bd646ffb548fe0de2d589704e3e7038fe2c3454913131f4692fd9b8ef33923f4afb5a020fd177e4f376ddb6b4e6bca147dec3959c60a14ac7766d3ba5b49777f7418ad4ef7f65961091fd2ba1608f182ac9e5de3e8b1b828c4f3e1c4f43481b186a388f23ddf43bd912b69fc85adfc6869390a1400ed2627667171a200225cb899b3d91da9fadad5dc9254117815098f1adaa23e89daed4128d4d439684bd4cee9b2debb03a17f26ab84387677ba62657ac1bc0964a9c9dea453bacad7142d64991a6c2bf9f454aee23f1b8b5e6940c7a069e5f773e2cfceeacbfb7368571caae75b71814400000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T339 : Nat := 114921
private noncomputable def S339 : Nat := 339
private noncomputable def exps339 : List (Nat × Nat) := [(3, 2), (113, 2)]
private noncomputable def certs339 : List (Nat × Gap) := [(1,⟨rootShift (F339*1) 0x5ae53c344903cbbbf43b 1175 4, 253, 328, 27, 35⟩), (113,⟨rootShift (F339*113) 0x4467e25407e891edd6b3 1178 4, 91, 251, 62, 171⟩), (3,⟨rootShift (F339*3) 0x68f4ff95f1b346c87e01 1176 4, 266, 337, 15, 19⟩), (339,⟨rootShift (F339*339) 0x4efcfb63d73008fdf8cf 1179 4, 23, 246, 13, 139⟩)]
private theorem check339 : (certs339.all fun (r,w) => w.check (F339*r) S339) = true := by decide +kernel
private theorem sBound339 : T339 < (S339+1)^2 := by decide +kernel
private theorem matches339 : (certs339.map Prod.fst) = cores (exps339.map Prod.fst) := by decide +kernel
private theorem T_eq_339 : divProd 339 = T339 := by decide +kernel
private theorem fact_339_checked : F339*T339 = factorial 339 := by
  change F339*T339 = factFrom 1 0 (300+39)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_339 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 339) : factorial 339/Q+1 ≠ y^2 := by
  rw [T_eq_339] at hd
  exact exclude exps339 certs339 fact_339_checked (by decide +kernel) (by decide +kernel)
    sBound339 matches339 check339 hQ hd
private noncomputable def F340 : Nat := 0xd76d561523d432bbdf64d33eddcf816f308184309017e8405085ec60d109a2961a182ae5e0386c831b1ee47da1be51765ba4fcdac7455cd026399bf8c82256f19555f0422b1dca2394b251ac7774e8587c20ed78af0bfa52464b038d6c1be456dabfb0ed507b7b5d1501349655813374cf0cd375177bb04cad4088e21b450be010eeb56da36bb013045946603b72c7d10ff0d4b17c847ee586f31a581ee3649f4fcc2572cc6e96f4c9206320ffd720be032606005d7a166037e8716593eb9b8aa1875132032c1ff1e89368e4d26da75d80278f05bf547fd98a17d49578b7cc9b12afba6fe34e3576a3be5f5e30f4287012f14205c28e966e9e65000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T340 : Nat := 1544804416000000
private noncomputable def S340 : Nat := 39304000
private noncomputable def exps340 : List (Nat × Nat) := [(2, 12), (5, 6), (17, 6)]
private noncomputable def certs340 : List (Nat × Gap) := [(1,⟨rootShift (F340*1) 0x22e22bb7af3f2e6b2dfd 1162 4, 19221811, 37484879, 8805408, 17171621⟩), (17,⟨rootShift (F340*17) 0x21d789c7698bebfe50b9 1164 4, 25387191, 36822589, 21840574, 31678435⟩), (5,⟨rootShift (F340*5) 0x3e66c66e0c519990d658 1164 4, 23217300, 35700859, 22733839, 34957449⟩), (85,⟨rootShift (F340*85) 0x3c89ceead8bf579edb5e 1166 4, 16393911, 21685031, 20309798, 26864767⟩), (2,⟨rootShift (F340*2) 0x31552b2aa4c18832b0f3 1163 4, 14001686, 23104615, 18568217, 30639989⟩), (34,⟨rootShift (F340*34) 0x2fdc17dd36fcb654f09d 1165 4, 10440781, 17049430, 20145624, 32897099⟩), (10,⟨rootShift (F340*10) 0x2c1fdf2f222a0d193c91 1164 4, 8447534, 9311569, 30795059, 33944855⟩), (170,⟨rootShift (F340*170) 0x2ace9af660de72007b65 1166 4, 11304768, 11788481, 31923905, 33289878⟩)]
private theorem check340 : (certs340.all fun (r,w) => w.check (F340*r) S340) = true := by decide +kernel
private theorem sBound340 : T340 < (S340+1)^2 := by decide +kernel
private theorem matches340 : (certs340.map Prod.fst) = cores (exps340.map Prod.fst) := by decide +kernel
private theorem T_eq_340 : divProd 340 = T340 := by decide +kernel
private theorem fact_340_checked : F340*T340 = factorial 340 := by
  change F340*T340 = factFrom 1 0 (300+40)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_340 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 340) : factorial 340/Q+1 ≠ y^2 := by
  rw [T_eq_340] at hd
  exact exclude exps340 certs340 fact_340_checked (by decide +kernel) (by decide +kernel)
    sBound340 matches340 check340 hQ hd
private noncomputable def F341 : Nat := 0x3779ad1622bb83604404a121605cfe525c38d385ae9efc57f0b5e14e334d1ec7c37c98e7be464e3c5b1be4c8a1574ad00bf514804019ef7bd33dfbbdf6e638e0e061acc3877388b2d063dec6b14618fab357fddaef50697773b7cc560380ad83e2f418e190207959aecf76fb5477819f44d5a5aad21d10e3909cb37df280fbd9494aa0de6df16b20e3bf9f51ded8222991be851e53ae20067a78be6daa7e78d0a79ccec03f60e47d410d312f5cbdfd478e914c1b593419dc1f2ea950fd651282fff2471ab0e8f542513d89755f687b078f91f48b5335c93b40e1c4a229145d1003b501c5a309a30b1483a8f2976bd637dd9e98080f0030b7b1ef400a94b9000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T341 : Nat := 116281
private noncomputable def S341 : Nat := 341
private noncomputable def exps341 : List (Nat × Nat) := [(11, 2), (31, 2)]
private noncomputable def certs341 : List (Nat × Gap) := [(1,⟨rootShift (F341*1) 0x44bddebd28ff71a822c0 1183 4, 277, 336, 108, 131⟩), (31,⟨rootShift (F341*31) 0x62c55dbc797217d39aa7 1186 4, 9, 146, 14, 227⟩), (11,⟨rootShift (F341*11) 0x52e7d47267d5b521b5d4 1185 4, 15, 149, 29, 288⟩), (341,⟨rootShift (F341*341) 0xee3e991592fbc94f0358 1188 4, 10, 71, 41, 291⟩)]
private theorem check341 : (certs341.all fun (r,w) => w.check (F341*r) S341) = true := by decide +kernel
private theorem sBound341 : T341 < (S341+1)^2 := by decide +kernel
private theorem matches341 : (certs341.map Prod.fst) = cores (exps341.map Prod.fst) := by decide +kernel
private theorem T_eq_341 : divProd 341 = T341 := by decide +kernel
private theorem fact_341_checked : F341*T341 = factorial 341 := by
  change F341*T341 = factFrom 1 0 (300+41)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_341 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 341) : factorial 341/Q+1 ≠ y^2 := by
  rw [T_eq_341] at hd
  exact exclude exps341 certs341 fact_341_checked (by decide +kernel) (by decide +kernel)
    sBound341 matches341 check341 hQ hd
private noncomputable def F342 : Nat := 0x172194ec15929a280d360dcfb4206409faec22c9137f7647e8f8c7133f030376deff2f68901bfaba408aff254b317b0628e897d28ca21a828a47dd10225cf3e8630e3177690dccd22ac4ed85cc9a2274a16f1c08371fcf80e2304e8da2685aa574a022eddd1c75b7d60a1fe92319650243edc86b78796100512cecfa0c5ffa48c66cc4a4801b0365af1353c7bd58a20a20fe425d74e8ff36dfb94c69b93901250c757f39e1f15f8da3ee496f3cfca4f37e08019118f558a5f4e0519b642d647eb9a15a739b91af89e8cbbf7f345e8ba09d17c1ef246a2b42565fb456bab19d05b7b88a3eb83617ac30919c84980fa4a7546f436d8dfc94feb4d3cc180000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T342 : Nat := 1600135042849344
private noncomputable def S342 : Nat := 40001688
private noncomputable def exps342 : List (Nat × Nat) := [(2, 6), (3, 12), (19, 6)]
private noncomputable def certs342 : List (Nat × Gap) := [(1,⟨rootShift (F342*1) 0x6a74cb7397d00955630f 1171 4, 11548329, 26057108, 15375788, 34693207⟩), (19,⟨rootShift (F342*19) 0x61b0e12e686085e788f1 1173 4, 22069156, 29701291, 20486951, 27571915⟩), (3,⟨rootShift (F342*3) 0x7aecd11687993a7723ef 1172 4, 2557203, 11257885, 6933994, 30526363⟩), (57,⟨rootShift (F342*57) 0x70cdc44a0df16566a074 1174 4, 13632364, 30353703, 12567963, 27983717⟩), (2,⟨rootShift (F342*2) 0x4b46a2ce626fcbf3c17d 1171 4, 32881305, 35134556, 9304256, 9941847⟩), (38,⟨rootShift (F342*38) 0x4513f2c80fdbb24638db 1173 4, 2933990, 24933049, 2041939, 17352399⟩), (6,⟨rootShift (F342*6) 0x56ebd04ff1da9feee679 1172 4, 25490933, 25972387, 26757236, 27262607⟩), (114,⟨rootShift (F342*114) 0x4fc3aa29a56e6d1b0161 1174 4, 33273766, 34490793, 7381937, 7651940⟩)]
private theorem check342 : (certs342.all fun (r,w) => w.check (F342*r) S342) = true := by decide +kernel
private theorem sBound342 : T342 < (S342+1)^2 := by decide +kernel
private theorem matches342 : (certs342.map Prod.fst) = cores (exps342.map Prod.fst) := by decide +kernel
private theorem T_eq_342 : divProd 342 = T342 := by decide +kernel
private theorem fact_342_checked : F342*T342 = factorial 342 := by
  change F342*T342 = factFrom 1 0 (300+42)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_342 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 342) : factorial 342/Q+1 ≠ y^2 := by
  rw [T_eq_342] at hd
  exact exclude exps342 certs342 fact_342_checked (by decide +kernel) (by decide +kernel)
    sBound342 matches342 check342 hQ hd
private noncomputable def F343 : Nat := 0x6224ac46f934883613f2f2c6fd1fa1e034f90a2165c8d2cd1929ed3a586267d8b15b606f70413fdcd435009181c9e51bc91aae39313fd2d69ce371ec29ec6eb8228ff9c1197d10d81290fed417fe1b2aa8a2201f0842a495908579d0eabc3e8e04981b8d5be7b6239c80b63c0457325c9aefd0363f4314bc9f84446c6645746896556df44b46c6945367653c39faa8584013184ace5b8fd41dcd7776daa752e388c25062c7378659f54edf03c24aba5c15cf0abab223ba6e527941efbd671e44c5d3e77d539b5be2c57c48bb155c0036c23fa58736d6a8fa967760ae01a1b3148f00a58d2c9eb020f026caf8973b31667a4183d64f9466c6de2e6a481800407a000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T343 : Nat := 117649
private noncomputable def S343 : Nat := 343
private noncomputable def exps343 : List (Nat × Nat) := [(7, 6)]
private noncomputable def certs343 : List (Nat × Gap) := [(1,⟨rootShift (F343*1) 0xceba6b6936277e4a97f8 1192 4, 15, 52, 88, 305⟩), (7,⟨rootShift (F343*7) 0x9c4596bed625fc5650cb 1193 4, 321, 328, 46, 47⟩)]
private theorem check343 : (certs343.all fun (r,w) => w.check (F343*r) S343) = true := by decide +kernel
private theorem sBound343 : T343 < (S343+1)^2 := by decide +kernel
private theorem matches343 : (certs343.map Prod.fst) = cores (exps343.map Prod.fst) := by decide +kernel
private theorem T_eq_343 : divProd 343 = T343 := by decide +kernel
private theorem fact_343_checked : F343*T343 = factorial 343 := by
  change F343*T343 = factFrom 1 0 (300+43)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_343 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 343) : factorial 343/Q+1 ≠ y^2 := by
  rw [T_eq_343] at hd
  exact exclude exps343 certs343 fact_343_checked (by decide +kernel) (by decide +kernel)
    sBound343 matches343 check343 hQ hd
private noncomputable def F344 : Nat := 0x489ce20f5de1a9373cae54ee24c5b89a4b0e2c91eefedd5226c9dc2ff0e9a1b376c3430fdc264b590370d6125160a392e21dc15e9e27ed23ded3b88abf015d42ca2428cdf723096a2c7c72d48985e30b9cfa2fefce71fe517917949e19dccef220754906af8dfea7750abcd365298bf66e57f4156bfecb612f9496473cadbcea5272a30bfdc1b2a826feb232a72ec42be34a1dd550acc234561467b23dcb839426601e793eb7e4659c86da493c70fa83b33457b2d4233be2f10653ab65cc7e473253e5dfb8f6b49c94863e9b8d77fbbf404580d527afa235f9483ffe74220ddbd1fffe6e87db2875690b1fd794ccc2749a903044554db410827ed8058595bb5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T344 : Nat := 14003408896
private noncomputable def S344 : Nat := 118336
private noncomputable def exps344 : List (Nat × Nat) := [(2, 12), (43, 4)]
private noncomputable def certs344 : List (Nat × Gap) := [(1,⟨rootShift (F344*1) 0xf056a5cce2787fe8c208 1188 4, 69377, 72888, 84849, 89143⟩), (43,⟨rootShift (F344*43) 0x929ae73975f61ad7c53d 1190 4, 15911, 81572, 13931, 71421⟩), (2,⟨rootShift (F344*2) 0xa9f1e8e77e8c4fe139a7 1188 4, 24475, 88799, 23999, 87072⟩), (86,⟨rootShift (F344*86) 0xcf54b65c1578f61394af 1191 4, 9885, 109784, 7859, 87283⟩)]
private theorem check344 : (certs344.all fun (r,w) => w.check (F344*r) S344) = true := by decide +kernel
private theorem sBound344 : T344 < (S344+1)^2 := by decide +kernel
private theorem matches344 : (certs344.map Prod.fst) = cores (exps344.map Prod.fst) := by decide +kernel
private theorem T_eq_344 : divProd 344 = T344 := by decide +kernel
private theorem fact_344_checked : F344*T344 = factorial 344 := by
  change F344*T344 = factFrom 1 0 (300+44)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_344 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 344) : factorial 344/Q+1 ≠ y^2 := by
  rw [T_eq_344] at hd
  exact exclude exps344 certs344 fact_344_checked (by decide +kernel) (by decide +kernel)
    sBound344 matches344 check344 hQ hd
private noncomputable def F345 : Nat := 0x60ba3bc799ba2b29b25e15dfaad0a6dc6f81656b7dfe4af1daf3cf391bc5fdce8d937c4792d34f7bd94d1fcfa723089b898793780da22442db6f6d8876d497e93107973e34f9b69e8fb262fc27f1613e359602937a760c568909413e7f18ee0bb6b0b3ce30e64858b1e36f066eb1edb5136e1a8c1373dcefec8f0b317785bf07c26f1a95e4bf87568b8b5231ea6b56f7fa0744dcd2c9ef2eb3027d7b62f723f03a858dca3bb1ff9cda41cc4e211442f065615e751d8320ae155d8cae9264afed5100e97c4b5449f7ea0e7752dd480537457268e3846e56e4b8c852c801ea0781671c20a1921d911f8895af02b1651e315d6051784a0ab0e24151cc7fe700fb70000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T345 : Nat := 14166950625
private noncomputable def S345 : Nat := 119025
private noncomputable def exps345 : List (Nat × Nat) := [(3, 4), (5, 4), (23, 4)]
private noncomputable def certs345 : List (Nat × Gap) := [(1,⟨rootShift (F345*1) 0xd03c51d20521c5f936d9 1192 4, 71819, 101043, 61431, 86428⟩), (23,⟨rootShift (F345*23) 0xadae364cfb264b7d6fde 1194 4, 9013, 26599, 39268, 115887⟩), (5,⟨rootShift (F345*5) 0xba40691ae2ed64786e3c 1193 4, 24299, 68461, 18531, 52210⟩), (115,⟨rootShift (F345*115) 0x9b583623e33b75e81733 1195 4, 7982, 102291, 1315, 16852⟩), (3,⟨rootShift (F345*3) 0xf0732535f8e5ce649044 1193 4, 106441, 113074, 40808, 43351⟩), (69,⟨rootShift (F345*69) 0xc88c8a4eb40ec71ad6fd 1195 4, 43003, 83412, 23524, 45629⟩), (15,⟨rootShift (F345*15) 0xd71098832803c18347d0 1194 4, 6162, 70999, 4327, 49856⟩), (345,⟨rootShift (F345*345) 0xb360600de893880820f1 1196 4, 71300, 85477, 38313, 45931⟩)]
private theorem check345 : (certs345.all fun (r,w) => w.check (F345*r) S345) = true := by decide +kernel
private theorem sBound345 : T345 < (S345+1)^2 := by decide +kernel
private theorem matches345 : (certs345.map Prod.fst) = cores (exps345.map Prod.fst) := by decide +kernel
private theorem T_eq_345 : divProd 345 = T345 := by decide +kernel
private theorem fact_345_checked : F345*T345 = factorial 345 := by
  change F345*T345 = factFrom 1 0 (300+45)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_345 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 345) : factorial 345/Q+1 ≠ y^2 := by
  rw [T_eq_345] at hd
  exact exclude exps345 certs345 fact_345_checked (by decide +kernel) (by decide +kernel)
    sBound345 matches345 check345 hQ hd
private noncomputable def F346 : Nat := 0xec107329ba15b2f71d7ea2411d469bff348aa186ba8a8def2e495d25fa9e9e5eb91bfc79e66d876802cc348a4e63f80ed398068f3af8708de039be7b57ebc664b331c3ca79ff0ed4e51473d1883f2cb9be1e31f022be305c7913447f68729b14625e3ee975cae020c50edfcfebefefe4aa44bfb98f151735942e4ad311b64d35c037f746a83a3063a4f6621c1ca3e9dd4c932143513158432faf8c56d254dfd3e0d46f70fb82202c42698412ce6b1699a03e139b35853247c2dc092c731d7edebcc903993e498d82f1e7f67b4f4886144d8895791767d4a0e7980674c2c25a913549caf73182be13992fccfa607a16d5777ce7caf1e5cd9f942a3cbfda7b3ef414a898000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T346 : Nat := 119716
private noncomputable def S346 : Nat := 346
private noncomputable def exps346 : List (Nat × Nat) := [(2, 2), (173, 2)]
private noncomputable def certs346 : List (Nat × Gap) := [(1,⟨rootShift (F346*1) 0x10a97317ebc4d44f0fccd 1204 4, 97, 99, 243, 248⟩), (173,⟨rootShift (F346*173) 0x1444bcef4a096ece6c696 1208 4, 68, 305, 33, 148⟩), (2,⟨rootShift (F346*2) 0x179041b3e0ad8c5bccbc3 1205 4, 1, 232, 1, 231⟩), (346,⟨rootShift (F346*346) 0x1ca9fbd2ffce238c9992b 1209 4, 56, 303, 39, 211⟩)]
private theorem check346 : (certs346.all fun (r,w) => w.check (F346*r) S346) = true := by decide +kernel
private theorem sBound346 : T346 < (S346+1)^2 := by decide +kernel
private theorem matches346 : (certs346.map Prod.fst) = cores (exps346.map Prod.fst) := by decide +kernel
private theorem T_eq_346 : divProd 346 = T346 := by decide +kernel
private theorem fact_346_checked : F346*T346 = factorial 346 := by
  change F346*T346 = factFrom 1 0 (300+46)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_346 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 346) : factorial 346/Q+1 ≠ y^2 := by
  rw [T_eq_346] at hd
  exact exclude exps346 certs346 fact_346_checked (by decide +kernel) (by decide +kernel)
    sBound346 matches346 check346 hQ hd
private noncomputable def F347 : Nat := 0x1af393c9ee530cb5f711ce71cba1e8fce7c568d78409a41ae3ea97bebf483e884405ca3801d716c2d7bbc4ea9f59a958df57de15b7c54fc7aeaecfb7908676df4cb66940bca426f73de4710616dc6870f7ccee0710d37340fac1bb64c4d27fa518880f1242f708cd35c785fcfac99d853d1187dca52e322d99ba36026f886e7a284153bf04e25eb8cc5c322d022415ca0847573ef1c3d079f1b07c978494f92aee6df8f627f2f800d59810786ea9996d4b9bbe588b210440d1e7039b1f6788d559913a256dacc1444872d1f3cd8a0170cee71d42ba7456765bd8eb12b22154fb8e93bc086f5ad387f8500558c0e6485de09b966dbb5492d51d583f7e0e676cacb960cc94960000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T347 : Nat := 347
private noncomputable def S347 : Nat := 18
private noncomputable def exps347 : List (Nat × Nat) := [(347, 1)]
private noncomputable def certs347 : List (Nat × Gap) := [(1,⟨rootShift (F347*1) 0x18a7e11029176c7ae981f 1213 4, 0, 1, 1, 18⟩), (347,⟨rootShift (F347*347) 0x152d6e4a625162d2a78bc 1217 4, 9, 13, 7, 10⟩)]
private theorem check347 : (certs347.all fun (r,w) => w.check (F347*r) S347) = true := by decide +kernel
private theorem sBound347 : T347 < (S347+1)^2 := by decide +kernel
private theorem matches347 : (certs347.map Prod.fst) = cores (exps347.map Prod.fst) := by decide +kernel
private theorem T_eq_347 : divProd 347 = T347 := by decide +kernel
private theorem fact_347_checked : F347*T347 = factorial 347 := by
  change F347*T347 = factFrom 1 0 (300+47)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_347 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 347) : factorial 347/Q+1 ≠ y^2 := by
  rw [T_eq_347] at hd
  exact exclude exps347 certs347 fact_347_checked (by decide +kernel) (by decide +kernel)
    sBound347 matches347 check347 hQ hd
private noncomputable def F348 : Nat := 0x7deb9648bc0daa955562abef8e20ebd8c0d20c68307f998265e7176b2322a77e6a94646863ec060aa9e89cd4962193af8212b2c14369b13e18ff1147f30a116412a306c808f2ba8a1e03f3008f167b23fb09a65e9ce9c563668abd5c844cd1cf8d9d932dcb749613dfabc482424cb351ab35446bd9b2b5f0b19da564ee15966231436e0203abe4762b57a8a16191b5c80cd396a050d97b92f856a9a368b62556207b2dfdb8e3ce26993c2232678059906149ec754756098df07659e3f8ab1fc3242e0177ffee99dedad1cd3b566cdd10aee588fab8f6a4fce97f2157e30b71a1ebf2f3ab87b3d59c37c564605628c6d0e0b0e9abb3b7d4c3c77031c9ab38b784a0f80000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T348 : Nat := 1776132919332864
private noncomputable def S348 : Nat := 42144192
private noncomputable def exps348 : List (Nat × Nat) := [(2, 12), (3, 6), (29, 6)]
private noncomputable def certs348 : List (Nat × Gap) := [(1,⟨rootShift (F348*1) 0xb68212d223ebd29986d8 1196 4, 4983961, 9845783, 20317336, 40136767⟩), (29,⟨rootShift (F348*29) 0x879048f3c74e5e6bfa5f 1198 4, 848957, 8009659, 4093747, 38623296⟩), (3,⟨rootShift (F348*3) 0xd2be00e1dfd5205062b6 1197 4, 9444021, 24005669, 12811691, 32565918⟩), (87,⟨rootShift (F348*87) 0x9c890e79513a12b592ef 1199 4, 28505183, 31086805, 34853064, 38009593⟩), (2,⟨rootShift (F348*2) 0x810d7eb96498944fb903 1196 4, 7973783, 42051402, 4426614, 23344669⟩), (58,⟨rootShift (F348*58) 0xbfb7453df611201578fa 1199 4, 16535543, 20877189, 24293832, 30672529⟩), (6,⟨rootShift (F348*6) 0x950469ccdb2ba603dec0 1197 4, 5886101, 8253992, 25794676, 36171491⟩), (174,⟨rootShift (F348*174) 0xdd5fdc2bc24f5399fc9d 1200 4, 22660998, 40064971, 1351321, 2389155⟩)]
private theorem check348 : (certs348.all fun (r,w) => w.check (F348*r) S348) = true := by decide +kernel
private theorem sBound348 : T348 < (S348+1)^2 := by decide +kernel
private theorem matches348 : (certs348.map Prod.fst) = cores (exps348.map Prod.fst) := by decide +kernel
private theorem T_eq_348 : divProd 348 = T348 := by decide +kernel
private theorem fact_348_checked : F348*T348 = factorial 348 := by
  change F348*T348 = factFrom 1 0 (300+48)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_348 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 348) : factorial 348/Q+1 ≠ y^2 := by
  rw [T_eq_348] at hd
  exact exclude exps348 certs348 fact_348_checked (by decide +kernel) (by decide +kernel)
    sBound348 matches348 check348 hQ hd
theorem band_339_349 {n Q y : Nat} (lo : 339 ≤ n) (hi : n < 349) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn339 : n=339
  · subst n; exact exclude_339 hQ hd
  by_cases hn340 : n=340
  · subst n; exact exclude_340 hQ hd
  by_cases hn341 : n=341
  · subst n; exact exclude_341 hQ hd
  by_cases hn342 : n=342
  · subst n; exact exclude_342 hQ hd
  by_cases hn343 : n=343
  · subst n; exact exclude_343 hQ hd
  by_cases hn344 : n=344
  · subst n; exact exclude_344 hQ hd
  by_cases hn345 : n=345
  · subst n; exact exclude_345 hQ hd
  by_cases hn346 : n=346
  · subst n; exact exclude_346 hQ hd
  by_cases hn347 : n=347
  · subst n; exact exclude_347 hQ hd
  by_cases hn348 : n=348
  · subst n; exact exclude_348 hQ hd
  omega

private noncomputable def F349 : Nat := 0x31a9182c6f765ec7b9837b5885aa1181203f2ab23b7693b4dc3cde22a40c69d8acf67b1f3ac4061c7bea27522026019d9567b3621c613c847aca7314c7f903406b258be81c96a71c48b6d091ac579721475846065cecddb9970abffe28f9acda80379365320b96e3be3be7cea7494692e50a314a7b0c22cd2de5b04c74ea6f306df47f03544beb7099ed51241695e576074913ae2711423ef169a5525f774f2d2edbfa5ff0941d1fe990f5392847d887f6f4b4b6be3b920a3fc39e10efd9918cbdcd2c17bf19f50c854e31032e956daf8ffcb15657f724e08e34ad04aee092ca94320ed3bace670be575d21a0d4f510f9a402f29a8d0519d56d5fedd912269aa328370753873780000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T349 : Nat := 349
private noncomputable def S349 : Nat := 18
private noncomputable def exps349 : List (Nat × Nat) := [(349, 1)]
private noncomputable def certs349 : List (Nat × Gap) := [(1,⟨rootShift (F349*1) 0x2453d076643b1b8d2df03 1221 4, 3, 4, 13, 17⟩), (349,⟨rootShift (F349*349) 0x3e39d83de31a58b16ad1e 1226 4, 3, 4, 13, 17⟩)]
private theorem check349 : (certs349.all fun (r,w) => w.check (F349*r) S349) = true := by decide +kernel
private theorem sBound349 : T349 < (S349+1)^2 := by decide +kernel
private theorem matches349 : (certs349.map Prod.fst) = cores (exps349.map Prod.fst) := by decide +kernel
private theorem T_eq_349 : divProd 349 = T349 := by decide +kernel
private theorem fact_349_checked : F349*T349 = factorial 349 := by
  change F349*T349 = factFrom 1 0 (300+49)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_349 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 349) : factorial 349/Q+1 ≠ y^2 := by
  rw [T_eq_349] at hd
  exact exclude exps349 certs349 fact_349_checked (by decide +kernel) (by decide +kernel)
    sBound349 matches349 check349 hQ hd
private noncomputable def F350 : Nat := 0xe2c3e2691131db695a9b0c1ba53b8ce5e11ce03ab8e178266db8ada39cfae44934d207cae33f5b56e9a316ae50584d95df9cdf69d29001794c5bfd4a38b28c8646b763a7e6e62af7a2197781e78c77a56e45e2b5b03678b73a75b7158f27d45b980382bfc3ae65e2dbdb1e63d32fd3a4857d0c5628025520fb4eee10dcba82d10a95c0c933cea059d9c82b130a1b55994e3c2af4bdc3f384eac5658f8c10bec558210eb4dc4a29a510b17a7edd20aa57261818c55d5d3eba17b2cf2c0828d3667ce4d22bfe1dead76a561fe35ca445bddeff07c0bec7f88fd0d1d23c16a11ea27de2bca8a2353ed82f8cb907bfde4a41dba0bfa38665dc64b66612664858f516e18174000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T350 : Nat := 1838265625000000
private noncomputable def S350 : Nat := 42875000
private noncomputable def exps350 : List (Nat × Nat) := [(2, 6), (5, 12), (7, 6)]
private noncomputable def certs350 : List (Nat × Gap) := [(1,⟨rootShift (F350*1) 0x11000759f39338ec7a79d 1204 4, 203930, 23925807, 351993, 41297095⟩), (7,⟨rootShift (F350*7) 0x19b3a62250b81d9f07305 1206 4, 15747643, 23654319, 19560591, 29381696⟩), (5,⟨rootShift (F350*5) 0x1e692548a56dc066cc03e 1206 4, 6974742, 39725407, 6251881, 35608273⟩), (35,⟨rootShift (F350*35) 0x16fd04560d57edec85810 1207 4, 17783907, 40531661, 18693938, 42605731⟩), (2,⟨rootShift (F350*2) 0x180ab2b26265150c0ccd2 1205 4, 1335587, 7236003, 6632734, 35935123⟩), (14,⟨rootShift (F350*14) 0x122c83af9a2e2bbfa8255 1206 4, 684605, 25480139, 1055699, 39291792⟩), (10,⟨rootShift (F350*10) 0x1580ede4ed1e41a29ba92 1206 4, 14790603, 21613936, 19556827, 28578957⟩), (70,⟨rootShift (F350*70) 0x104155dbbebcfe0f3f3d6 1207 4, 323755, 452292, 30575288, 42714269⟩)]
private theorem check350 : (certs350.all fun (r,w) => w.check (F350*r) S350) = true := by decide +kernel
private theorem sBound350 : T350 < (S350+1)^2 := by decide +kernel
private theorem matches350 : (certs350.map Prod.fst) = cores (exps350.map Prod.fst) := by decide +kernel
private theorem T_eq_350 : divProd 350 = T350 := by decide +kernel
private theorem fact_350_checked : F350*T350 = factorial 350 := by
  change F350*T350 = factFrom 1 0 (300+50)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_350 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 350) : factorial 350/Q+1 ≠ y^2 := by
  rw [T_eq_350] at hd
  exact exclude exps350 certs350 fact_350_checked (by decide +kernel) (by decide +kernel)
    sBound350 matches350 check350 hQ hd
private noncomputable def F351 : Nat := 0x23e9210e164b96feb384f03e541ba9e3d6379bcd97dbc5baa5caa18f36eed349e754ff53cedbfba898d18333956f96e1b760dc8898db0c60aca1a2749a1468f10aec5dd0cadae7b59b270d375c3c503bfea7cb3b9c9f92550bd999f2b98b989f503194873abae3ab52691c6a58a68803984e19a519382cbfde766caa6200549e9cefc9786fb3ea1a334dead01ce7f04e85ebb2dca24fbf8911fe052228a89bcb95b4f987c2225bf8a0d5407f48c5be242b09ae4a9f78acccdcdd58974bc413c3f3e2d96a646ba6d47474bb5f2a10d497e30a32d3bf7a1dfadf5e2b63fd3ff27dd39625322b60fa0114403e46784ba5a6553374cd0ca7b43bc92e799ea9431047d91278e20a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T351 : Nat := 15178486401
private noncomputable def S351 : Nat := 123201
private noncomputable def exps351 : List (Nat × Nat) := [(3, 12), (13, 4)]
private noncomputable def certs351 : List (Nat × Gap) := [(1,⟨rootShift (F351*1) 0x155c1f5e0e5b9c79671de 1217 4, 56471, 62594, 80939, 89715⟩), (13,⟨rootShift (F351*13) 0x2f64acafe834b1bcc5ff6 1219 4, 42963, 59476, 57382, 79437⟩), (3,⟨rootShift (F351*3) 0x18aa0b456ca1f60cb272d 1218 4, 13898, 60831, 19827, 86782⟩), (39,⟨rootShift (F351*39) 0x36b99b18af3d8b9e25638 1220 4, 36780, 101077, 17173, 47194⟩)]
private theorem check351 : (certs351.all fun (r,w) => w.check (F351*r) S351) = true := by decide +kernel
private theorem sBound351 : T351 < (S351+1)^2 := by decide +kernel
private theorem matches351 : (certs351.map Prod.fst) = cores (exps351.map Prod.fst) := by decide +kernel
private theorem T_eq_351 : divProd 351 = T351 := by decide +kernel
private theorem fact_351_checked : F351*T351 = factorial 351 := by
  change F351*T351 = factFrom 1 0 (300+51)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_351 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 351) : factorial 351/Q+1 ≠ y^2 := by
  rw [T_eq_351] at hd
  exact exclude exps351 certs351 fact_351_checked (by decide +kernel) (by decide +kernel)
    sBound351 matches351 check351 hQ hd
private noncomputable def F352 : Nat := 0x19d2424b7a4497b0c330cfc0576411a5e37dd9355623558d2e56fa039848ec8915d347bb3ed966879a64c25bc8ef4df4ac619c502021b7cfe1f95bd9f22bfbe5a1aba02fa12eec85d04c06669941fc6ff369cb0c1848296baaa460f540b8f09c7a4fc10e447cc863bde793a52ca90be0bc879c3d3dbfb0c0d54e09f54d2e4c3737bf92445428388b66c0bbad3488d39abdfdff9f0f9a05fcd9abccc8bf7f3e38a9019fcedbfb9b63511ac99a070a7bd33d5ccf1bd8df69d5bafbbc13370596be175cdad81393df331dc81dc77e15ab08fd1c797a3ec76323f96cef79476099f95d49cab53277eb18665fd4131d14c1bffdfecd9275d918f341db0d5e28c7d573fcec2c88de358cc80000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T352 : Nat := 1902199139467264
private noncomputable def S352 : Nat := 43614208
private noncomputable def exps352 : List (Nat × Nat) := [(2, 30), (11, 6)]
private noncomputable def certs352 : List (Nat × Gap) := [(1,⟨rootShift (F352*1) 0x193087835f269bf5f4912 1213 4, 3564442, 32832297, 1582505, 14576552⟩), (11,⟨rootShift (F352*11) 0x1e613811870802ec95ebb 1215 4, 15316735, 30511591, 7540676, 15021349⟩), (2,⟨rootShift (F352*2) 0x11cfcc802e36912536ba7 1213 4, 18215547, 31267652, 16299995, 27979537⟩), (22,⟨rootShift (F352*22) 0x157b5305b7fc88a12d417 1215 4, 25129468, 26028767, 21778971, 22558367⟩)]
private theorem check352 : (certs352.all fun (r,w) => w.check (F352*r) S352) = true := by decide +kernel
private theorem sBound352 : T352 < (S352+1)^2 := by decide +kernel
private theorem matches352 : (certs352.map Prod.fst) = cores (exps352.map Prod.fst) := by decide +kernel
private theorem T_eq_352 : divProd 352 = T352 := by decide +kernel
private theorem fact_352_checked : F352*T352 = factorial 352 := by
  change F352*T352 = factFrom 1 0 (300+52)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_352 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 352) : factorial 352/Q+1 ≠ y^2 := by
  rw [T_eq_352] at hd
  exact exclude exps352 certs352 fact_352_checked (by decide +kernel) (by decide +kernel)
    sBound352 matches352 check352 hQ hd
private noncomputable def F353 : Nat := 0xae7fecad37c92e5799e3aca62005bf04c03cd1a4627d7b0e400ee087cdc1a761ddfaea74fdf86b14bc4ad7f90c0df86453f7893dfb5925847129eaf2c4072e88a47b89a109274e8141fd5a4c994b8ed0e66c6d241d53a0cd3fba6c4e4133a16914d2dc53e5a580310f554e47e12b6c0973cbfa43dcbd2163f531e9ab99a53627b3f295dd5bf42cba4ff7518000b4007630e094dc638d3c61745ab50591238d5323e1be4490a29ee822d105b575ffa0f4f9e264917a7338285667e98e2198b8a9e2fdee5ff77413031f0e4a81534b3a30d7968f4ff9646f74d3c2e6ee2af5ec2552a8a810dccfa8080d8db07f684a2f683463d4ab7b82528d22c7b35b989b927a1f18e569b620c7047302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T353 : Nat := 353
private noncomputable def S353 : Nat := 18
private noncomputable def exps353 : List (Nat × Nat) := [(353, 1)]
private noncomputable def certs353 : List (Nat × Gap) := [(1,⟨rootShift (F353*1) 0x4d849c37c47481e616e6e 1238 4, 4, 11, 3, 8⟩), (353,⟨rootShift (F353*353) 0x42038d6ce1c5dcf831697 1242 4, 1, 2, 9, 17⟩)]
private theorem check353 : (certs353.all fun (r,w) => w.check (F353*r) S353) = true := by decide +kernel
private theorem sBound353 : T353 < (S353+1)^2 := by decide +kernel
private theorem matches353 : (certs353.map Prod.fst) = cores (exps353.map Prod.fst) := by decide +kernel
private theorem T_eq_353 : divProd 353 = T353 := by decide +kernel
private theorem fact_353_checked : F353*T353 = factorial 353 := by
  change F353*T353 = factFrom 1 0 (300+53)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_353 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 353) : factorial 353/Q+1 ≠ y^2 := by
  rw [T_eq_353] at hd
  exact exclude exps353 certs353 fact_353_checked (by decide +kernel) (by decide +kernel)
    sBound353 matches353 check353 hQ hd
private noncomputable def F354 : Nat := 0x5affe6aa5cc721012c28419001d3399059407d6e7b1887f954e1604a536458127d8e280d71e3ab7bec6529dcadf89098b5fdd4a63686e54ed39c75af54689ede3e7c14e1070b15c2e3263be8264ff50fb644ea7e5ce9a67c37fe3ac647922d180000c2517d30a64fefd8eb2629a631b2a23a737aa633e31d540556fffa314373ac1b4bebe6e2221d7bfe7bca45a43799810a4b8183b4dc8c47a13046ed85b6b9f1f2744ca0a5d92c5f977c8481510112db3b4215ac584d93d89868782d6980571040d1eb6b4d8972327c52459359761c52203da3b4ef8b8abee9aae2fec406ad2b5c2046152394281e2748febc4752d336d884e215e5c66c94e1fde2e6995f3c109b6805473b0434400000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T354 : Nat := 15704099856
private noncomputable def S354 : Nat := 125316
private noncomputable def exps354 : List (Nat × Nat) := [(2, 4), (3, 4), (59, 4)]
private noncomputable def certs354 : List (Nat × Gap) := [(1,⟨rootShift (F354*1) 0x35ac1bb2c1c7ee829e504 1230 4, 72921, 85286, 77633, 90797⟩), (59,⟨rootShift (F354*59) 0x37e67a4ff85a3d3e04f90 1233 4, 43295, 113719, 16634, 43691⟩), (3,⟨rootShift (F354*3) 0x3df9b5d84ce40a9a2cb30 1231 4, 28126, 62585, 56101, 124834⟩), (177,⟨rootShift (F354*177) 0x2046287fcd455b5c1cc52 1233 4, 9259, 33641, 27747, 100814⟩), (2,⟨rootShift (F354*2) 0x25f3b94315c49c9354067 1230 4, 103478, 117333, 40129, 45502⟩), (118,⟨rootShift (F354*118) 0x2787092f936bb22ab8aa3 1233 4, 95293, 100632, 47941, 50627⟩), (6,⟨rootShift (F354*6) 0x2bd2c0596297b2e39d52a 1231 4, 14429, 125270, 22, 191⟩), (354,⟨rootShift (F354*354) 0x2da474c84819cdc79a29f 1234 4, 11775, 24592, 55903, 116753⟩)]
private theorem check354 : (certs354.all fun (r,w) => w.check (F354*r) S354) = true := by decide +kernel
private theorem sBound354 : T354 < (S354+1)^2 := by decide +kernel
private theorem matches354 : (certs354.map Prod.fst) = cores (exps354.map Prod.fst) := by decide +kernel
private theorem T_eq_354 : divProd 354 = T354 := by decide +kernel
private theorem fact_354_checked : F354*T354 = factorial 354 := by
  change F354*T354 = factFrom 1 0 (300+54)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_354 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 354) : factorial 354/Q+1 ≠ y^2 := by
  rw [T_eq_354] at hd
  exact exclude exps354 certs354 fact_354_checked (by decide +kernel) (by decide +kernel)
    sBound354 matches354 check354 hQ hd
private noncomputable def F355 : Nat := 0xeff0e11a6a418ed364f29e2dde2f05b0fbbbd4858dc22f0be77bf0203b51d54dbae0d7150640616f97ee760107f8f4b756d06b152fdb73a34ca96b0accbe2de7f43d8a490435779d14299f36175bdd9620716d370cc3a651352d4f7afe546e0142d033ecaad6e2aee804cbc190105aa790f102471a88e750c04f1d9c97342aac428f04f96a801f81dfadd7c40603c3fe192535ca8e176704e5dac382feda891a2518950acbf2724f0bae90b06fccc625c29dbeefe69309a110a2a8089f4fbf50503cb8b344d58c5f8803dec5e4908f71d173d7078f85d325dccc8d690d5bf0b8f9e38032d085883690e0ea8f01f6d14982503b9bdc191e0cfbb47f3946b9348ef6437d34a0f88d256fa5ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T355 : Nat := 126025
private noncomputable def S355 : Nat := 355
private noncomputable def exps355 : List (Nat × Nat) := [(5, 2), (71, 2)]
private noncomputable def certs355 : List (Nat × Gap) := [(1,⟨rootShift (F355*1) 0x421b67b04c369ea5649f4 1242 4, 164, 305, 57, 106⟩), (71,⟨rootShift (F355*71) 0x7d8704c99ca829e9eadc7 1246 4, 37, 68, 191, 351⟩), (5,⟨rootShift (F355*5) 0x764181db57872c7b67497 1244 4, 5, 29, 59, 342⟩), (355,⟨rootShift (F355*355) 0x70466f3c08770727aca78 1247 4, 120, 353, 17, 50⟩)]
private theorem check355 : (certs355.all fun (r,w) => w.check (F355*r) S355) = true := by decide +kernel
private theorem sBound355 : T355 < (S355+1)^2 := by decide +kernel
private theorem matches355 : (certs355.map Prod.fst) = cores (exps355.map Prod.fst) := by decide +kernel
private theorem T_eq_355 : divProd 355 = T355 := by decide +kernel
private theorem fact_355_checked : F355*T355 = factorial 355 := by
  change F355*T355 = factFrom 1 0 (300+55)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_355 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 355) : factorial 355/Q+1 ≠ y^2 := by
  rw [T_eq_355] at hd
  exact exclude exps355 certs355 fact_355_checked (by decide +kernel) (by decide +kernel)
    sBound355 matches355 check355 hQ hd
private noncomputable def F356 : Nat := 0xee9847c75aa6daa399a21d8181ceab67fa31332969fce51954242c41804fbb5e627b37388528f4a706eae420c65ed1222aeba32b78a802c0342d18ef4e68fa41cd8a1f6228bd7f5f2d4d031fa18898514b8c6c5463460cf4fa55a4a0321693f3dea7b4d85bb15f98fc7f042630f770f69a99025908a403ccc1d918419dd02adc99bad250ffddaac9a6b11d920e222b3dd169cf94c3c5b18c8308af1bb3acf6b0d56f70fe8bb42bbb9e644ac66d01def2a021f48718e057194365f4144a2544507db66afeb6d0bd17b0f5395d3a6060a653937678baed9bb9ca7d60d94c912e6eccd6fabc03dfdbbb346373b2ae7ca45d718dd6ec67438860315b52e321211e62b2e1dfcf50607c2dbc73d0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T356 : Nat := 45118016
private noncomputable def S356 : Nat := 6716
private noncomputable def exps356 : List (Nat × Nat) := [(2, 6), (89, 3)]
private noncomputable def certs356 : List (Nat × Gap) := [(1,⟨rootShift (F356*1) 0x424b139be1b3874bb7d5d 1242 4, 311, 1981, 1052, 6701⟩), (89,⟨rootShift (F356*89) 0x706ee36a77e2af58add61 1246 4, 2616, 3917, 2429, 3637⟩), (2,⟨rootShift (F356*2) 0x5dc0ba087c93e3ee7f35a 1243 4, 362, 3697, 315, 3217⟩), (178,⟨rootShift (F356*178) 0x4f809355ea200b07b5252 1246 4, 768, 3899, 755, 3833⟩)]
private theorem check356 : (certs356.all fun (r,w) => w.check (F356*r) S356) = true := by decide +kernel
private theorem sBound356 : T356 < (S356+1)^2 := by decide +kernel
private theorem matches356 : (certs356.map Prod.fst) = cores (exps356.map Prod.fst) := by decide +kernel
private theorem T_eq_356 : divProd 356 = T356 := by decide +kernel
private theorem fact_356_checked : F356*T356 = factorial 356 := by
  change F356*T356 = factFrom 1 0 (300+56)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_356 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 356) : factorial 356/Q+1 ≠ y^2 := by
  rw [T_eq_356] at hd
  exact exclude exps356 certs356 fact_356_checked (by decide +kernel) (by decide +kernel)
    sBound356 matches356 check356 hQ hd
private noncomputable def F357 : Nat := 0xec986fe8081c7a83c54472b8b3b82da2df83694f0633515e43ea06b4ef9f659ca78d86ad18535b38d5b1eae6d7e46fa61ef2b3e4e0b6f17f082bb0941b1a2bb113f62c793f76093f793ecfc1f07088b9c9b78f6bb8ebc01552e51d4560468fbf172aa1efea3120f50c452e8de15e31dac773f33f5fcb3c4ceea7f432b8f17942170829e69345b4c9e6d440e2ca9c989c6315d995e48f18e7f674f45ec5191c35b0f0b2973519fa96376476c2bf27bb9ebd6da9d92cafe909eb94816d77a004f93840d810c6ac8e53bab9607d37fe79d898df4427f51da2aa2aff3f492bd19d7430dea9e25e9376fea6e77d30455af63b1d49d996995481911d30fee8891d86f6461cc45726c16a040c1970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T357 : Nat := 16243247601
private noncomputable def S357 : Nat := 127449
private noncomputable def exps357 : List (Nat × Nat) := [(3, 4), (7, 4), (17, 4)]
private noncomputable def certs357 : List (Nat × Gap) := [(1,⟨rootShift (F357*1) 0x4292a256a9cb04c26c66f 1242 4, 109099, 113847, 75850, 79151⟩), (17,⟨rootShift (F357*17) 0x4095c89fd21c8b0d86c65 1244 4, 41357, 107854, 21529, 56145⟩), (7,⟨rootShift (F357*7) 0x64a60a79989ede0192e66 1244 4, 60027, 87236, 33101, 48105⟩), (119,⟨rootShift (F357*119) 0x61a4bb3a13f188a26bd03 1246 4, 4335, 4768, 114442, 125873⟩), (3,⟨rootShift (F357*3) 0x4cdf23891d2974d4eb424 1243 4, 93783, 116395, 61669, 76538⟩), (51,⟨rootShift (F357*51) 0x4a9391a52f0cc3da2c333 1245 4, 16398, 78707, 25079, 120374⟩), (21,⟨rootShift (F357*21) 0x74380fb2a7bf221c9128a 1245 4, 77382, 99431, 99071, 127300⟩), (357,⟨rootShift (F357*357) 0x70bfbd39263ea5c5832da 1247 4, 101523, 117860, 33812, 39253⟩)]
private theorem check357 : (certs357.all fun (r,w) => w.check (F357*r) S357) = true := by decide +kernel
private theorem sBound357 : T357 < (S357+1)^2 := by decide +kernel
private theorem matches357 : (certs357.map Prod.fst) = cores (exps357.map Prod.fst) := by decide +kernel
private theorem T_eq_357 : divProd 357 = T357 := by decide +kernel
private theorem fact_357_checked : F357*T357 = factorial 357 := by
  change F357*T357 = factFrom 1 0 (300+57)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_357 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 357) : factorial 357/Q+1 ≠ y^2 := by
  rw [T_eq_357] at hd
  exact exclude exps357 certs357 fact_357_checked (by decide +kernel) (by decide +kernel)
    sBound357 matches357 check357 hQ hd
private noncomputable def F358 : Nat := 0x27fd8e8e3f8d35fc0689feb2902798d1e54c69834c5e9ad84ee7de6c058f46ce4b825612000faa6019ccf0fe7ccde47bbdd4abce3e6d7f3f2d0ac761240a81a5c4a607753bcf2e52e7b158f85c98f8a59b558fe0e74e1370b68fd7e6835a21b7bb9d23c2d08a46277f1197611b59a98b1f2e5918d10e644972b0593d278b17e36234a3ea8d02ff8990d5f1ffb60d7080c213d6f89ca1846d55a8748c74e31fbffb2bf39aef357abf7c1eb5ca208618f18dc941ad8a8bd42385858d78dcbb28d35f66bb2a0e83e1438b54102b3fec4efc7ac09fd8f4a9afda09d6666b4c95ece804f5e2e745081abe247f5bbb22e9a178959eca638d5fa0c1e5665ff72ccb0fb4998d474b268d3729090463ce075e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T358 : Nat := 128164
private noncomputable def S358 : Nat := 358
private noncomputable def exps358 : List (Nat × Nat) := [(2, 2), (179, 2)]
private noncomputable def certs358 : List (Nat × Gap) := [(1,⟨rootShift (F358*1) 0xa1ed8d1bb4a27696a7f60 1255 4, 263, 349, 52, 69⟩), (179,⟨rootShift (F358*179) 0xc1a62468b195a30a92459 1259 4, 101, 147, 213, 310⟩), (2,⟨rootShift (F358*2) 0xe5002ca050eda664c9f2d 1256 4, 41, 240, 34, 199⟩), (358,⟨rootShift (F358*358) 0x88ee364e9cdd078fdb41f 1259 4, 8, 11, 259, 356⟩)]
private theorem check358 : (certs358.all fun (r,w) => w.check (F358*r) S358) = true := by decide +kernel
private theorem sBound358 : T358 < (S358+1)^2 := by decide +kernel
private theorem matches358 : (certs358.map Prod.fst) = cores (exps358.map Prod.fst) := by decide +kernel
private theorem T_eq_358 : divProd 358 = T358 := by decide +kernel
private theorem fact_358_checked : F358*T358 = factorial 358 := by
  change F358*T358 = factFrom 1 0 (300+58)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_358 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 358) : factorial 358/Q+1 ≠ y^2 := by
  rw [T_eq_358] at hd
  exact exclude exps358 certs358 fact_358_checked (by decide +kernel) (by decide +kernel)
    sBound358 matches358 check358 hQ hd
theorem band_349_359 {n Q y : Nat} (lo : 349 ≤ n) (hi : n < 359) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn349 : n=349
  · subst n; exact exclude_349 hQ hd
  by_cases hn350 : n=350
  · subst n; exact exclude_350 hQ hd
  by_cases hn351 : n=351
  · subst n; exact exclude_351 hQ hd
  by_cases hn352 : n=352
  · subst n; exact exclude_352 hQ hd
  by_cases hn353 : n=353
  · subst n; exact exclude_353 hQ hd
  by_cases hn354 : n=354
  · subst n; exact exclude_354 hQ hd
  by_cases hn355 : n=355
  · subst n; exact exclude_355 hQ hd
  by_cases hn356 : n=356
  · subst n; exact exclude_356 hQ hd
  by_cases hn357 : n=357
  · subst n; exact exclude_357 hQ hd
  by_cases hn358 : n=358
  · subst n; exact exclude_358 hQ hd
  omega

private noncomputable def F359 : Nat := 0x4e34d8dd274083e6d239b5dbebf1afd7da5023080945b309acaf6af5780f661447a2ef9a4ba6a2ccd7f4cdfb6eca16280e08fbcce20ddaace871e851749f9bf2d24640edbfeaf73399a2cf6213f617a2bd7a9fd36fd8abfc98c5e5d488382f9874231a83681ba99a157bc2eea3a0a49456067fb58c360917b30de7449c68ffc36979b9df1dac31046302a5b67762e0578d8b1493492fce1e6157e38cfe467b834d8ebff2aa75b200a1177ebb3d02be9fc3abe93505c5dbe9478a61deb08af3a2fdbdc35e0b4ae0743b65716ed48e7da7b97edb9a24d8282a82e50d632e51e2c0ee536cb10efc0d6c811820c04412ad0af579fd0417e5573db042e9043dd54cc2cb9a4dc0737082337be659be56614a8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T359 : Nat := 359
private noncomputable def S359 : Nat := 18
private noncomputable def exps359 : List (Nat × Nat) := [(359, 1)]
private noncomputable def certs359 : List (Nat × Gap) := [(1,⟨rootShift (F359*1) 0xe79586972d3e28e2e7a19 1264 4, 11, 14, 4, 5⟩), (359,⟨rootShift (F359*359) 0x1871f0d4f8865d9b3b6e66 1268 4, 3, 13, 4, 17⟩)]
private theorem check359 : (certs359.all fun (r,w) => w.check (F359*r) S359) = true := by decide +kernel
private theorem sBound359 : T359 < (S359+1)^2 := by decide +kernel
private theorem matches359 : (certs359.map Prod.fst) = cores (exps359.map Prod.fst) := by decide +kernel
private theorem T_eq_359 : divProd 359 = T359 := by decide +kernel
private theorem fact_359_checked : F359*T359 = factorial 359 := by
  change F359*T359 = factFrom 1 0 (300+59)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_359 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 359) : factorial 359/Q+1 ≠ y^2 := by
  rw [T_eq_359] at hd
  exact exclude exps359 certs359 fact_359_checked (by decide +kernel) (by decide +kernel)
    sBound359 matches359 check359 hQ hd
private noncomputable def F360 : Nat := 0x29428e576c364402c731dea5018e8a0ad2084bac96a45d39019f27d95ac2746b3b29a81d4bcc3cbf4f3c3816a2dcbccbccf0e9785feeeb0b9572570bf1a2d7dc13e280f6bc7917607d28e68add84133194b0f206898fd1e1221909cceee88f92c54e9f311360aef0e9ae1a1028a67caea513964758e974dc34c8236870c7a08bbc538fd2c0e45532b82755ce580a36762c2489f9317a9137186e32793259a5fe6122b7177341458f36d4022be710f1353e8805675c9ed4a0722be09dd3551a8ab92098657917c65722895874d53444a56445826c57a5c91685064a3063c4f4f54a2e3178cf4b5166520de1a3c121c208c1f97e5085c3b01772378e8b6ae7212aec3ff5f3f68c4fafbf700000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T360 : Nat := 4738381338321616896000000000000
private noncomputable def S360 : Nat := 2176782336000000
private noncomputable def exps360 : List (Nat × Nat) := [(2, 36), (3, 24), (5, 12)]
private noncomputable def certs360 : List (Nat × Gap) := [(1,⟨rootShift (F360*1) 0x27dab4e80de6d241239f9 1221 4, 489789762262877, 1318662728127987, 705614995104613, 1899729774166390⟩), (5,⟨rootShift (F360*5) 0x23a5940917ceb1a0af8de 1222 4, 206183612428373, 1001808333592635, 440819247395717, 2141859823134478⟩), (3,⟨rootShift (F360*3) 0x2e051225311eb3bc78227 1222 4, 878419539418317, 1039392225429500, 1005113422615148, 1189303095230347⟩), (15,⟨rootShift (F360*15) 0x29294f64f3fdf5cf6bf82 1223 4, 213379632948257, 213570342799086, 2145383122377538, 2147300576679931⟩), (2,⟨rootShift (F360*2) 0x385cce5f2d4a25e9abc85 1222 4, 761642729222744, 1868308225441367, 229038285433583, 561830496370965⟩), (10,⟨rootShift (F360*10) 0x3269843c4c8b4d994e3f3 1223 4, 7356389076983, 328316109780184, 41972770412277, 1873247398179649⟩), (6,⟨rootShift (F360*6) 0x208a79a0bc764db5ac6da 1222 4, 169343175063037, 261003482592952, 1268927069202315, 1955758678169267⟩), (30,⟨rootShift (F360*30) 0x3a3601c45fb5e75f40231 1224 4, 35980134426423, 1411334313315856, 26113630304137, 1024316976047977⟩)]
private theorem check360 : (certs360.all fun (r,w) => w.check (F360*r) S360) = true := by decide +kernel
private theorem sBound360 : T360 < (S360+1)^2 := by decide +kernel
private theorem matches360 : (certs360.map Prod.fst) = cores (exps360.map Prod.fst) := by decide +kernel
private theorem T_eq_360 : divProd 360 = T360 := by decide +kernel
private theorem fact_360_checked : F360*T360 = factorial 360 := by
  change F360*T360 = factFrom 1 0 (300+60)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_360 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 360) : factorial 360/Q+1 ≠ y^2 := by
  rw [T_eq_360] at hd
  exact exclude exps360 certs360 fact_360_checked (by decide +kernel) (by decide +kernel)
    sBound360 matches360 check360 hQ hd
private noncomputable def F361 : Nat := 0x81e00659941b0f41730ffeedd296a6d55426b662d87367d29e6e5d1f9724baea26dbfa44ff4347ac55e5329841e7dcbdf05c3c0d527437c0c65487fcf47d29d8f4eeee677494a5d6086d9c57a3698bef7122c527adfa0eaa74206eb2d06d18839f644ba2977118a061f0a89624a0465d63cea2738465a141f652e79ccf024379b2f9ce03716874086aa2513f335dce6672fa4f098a684f44d1eb1604b22985967f8f8f724706590cfe0bf0465cb6a309943c402606d2de39f3efd56ca13b62713a2b875c9fa5d87b20d91f15d0d41a9e8248a48760808b558b6cf592ff0db8da3c9f6f79826fe44ae67cfd5606f103bc472e8e5c3ebc5c02936c2b1f1f6be0ec04615397fe05d0389a6a243eb16569207d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T361 : Nat := 6859
private noncomputable def S361 : Nat := 82
private noncomputable def exps361 : List (Nat × Nat) := [(19, 3)]
private noncomputable def certs361 : List (Nat × Gap) := [(1,⟨rootShift (F361*1) 0x1676a693c19cdb9db59672 1270 4, 4, 43, 7, 75⟩), (19,⟨rootShift (F361*19) 0x149d28b3e5f28a1850524b 1272 4, 37, 69, 22, 41⟩)]
private theorem check361 : (certs361.all fun (r,w) => w.check (F361*r) S361) = true := by decide +kernel
private theorem sBound361 : T361 < (S361+1)^2 := by decide +kernel
private theorem matches361 : (certs361.map Prod.fst) = cores (exps361.map Prod.fst) := by decide +kernel
private theorem T_eq_361 : divProd 361 = T361 := by decide +kernel
private theorem fact_361_checked : F361*T361 = factorial 361 := by
  change F361*T361 = factFrom 1 0 (300+61)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_361 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 361) : factorial 361/Q+1 ≠ y^2 := by
  rw [T_eq_361] at hd
  exact exclude exps361 certs361 fact_361_checked (by decide +kernel) (by decide +kernel)
    sBound361 matches361 check361 hQ hd
private noncomputable def F362 : Nat := 0x99ccf68c1d22b2497c0422cc49401b3988bc84a04804119f7968439519bfdf4af1d1ac4eca65d1629491d9ed25624436acdc40ed4d17543bd87ad25da1b4931a83ffe5b9e526a9562b4e884dcb48b3fd8a71164ae0fcf0bfb0537d6f11f5e0e01cf9d251ea0efdd37f4c271cf0c3fd0d176310bb45d90f2f7be0d9f880a2b98a8156c34d5be9cb87ab2f289ca7d5ac3f1170d17cab1bf7af1129f93c1a3b5632884c2c36ee8a36a07da480a610888c1f30620bca06c13a58df3d4c2aacb95fc2762af917fc2c930ea0eebb92fbd9f0ac101e6c355acf6286f0619b362a0fc386546e7c73d3e16916c0f2ddaf60b4d6f164bca85219ac9572413b8aeecd08758a0f43b2af160e65eaa1ffba643b2e531438180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T362 : Nat := 131044
private noncomputable def S362 : Nat := 362
private noncomputable def exps362 : List (Nat × Nat) := [(2, 2), (181, 2)]
private noncomputable def certs362 : List (Nat × Gap) := [(1,⟨rootShift (F362*1) 0x14a47688cb57ddecc1ec5a 1272 4, 22, 167, 39, 296⟩), (181,⟨rootShift (F362*181) 0x188ca81cf4fa786ea90e10 1276 4, 217, 342, 125, 197⟩), (2,⟨rootShift (F362*2) 0x1d315bf9beab532313657b 1273 4, 180, 361, 1, 2⟩), (362,⟨rootShift (F362*362) 0x115bec619938088043a39d 1276 4, 43, 221, 36, 185⟩)]
private theorem check362 : (certs362.all fun (r,w) => w.check (F362*r) S362) = true := by decide +kernel
private theorem sBound362 : T362 < (S362+1)^2 := by decide +kernel
private theorem matches362 : (certs362.map Prod.fst) = cores (exps362.map Prod.fst) := by decide +kernel
private theorem T_eq_362 : divProd 362 = T362 := by decide +kernel
private theorem fact_362_checked : F362*T362 = factorial 362 := by
  change F362*T362 = factFrom 1 0 (300+62)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_362 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 362) : factorial 362/Q+1 ≠ y^2 := by
  rw [T_eq_362] at hd
  exact exclude exps362 certs362 fact_362_checked (by decide +kernel) (by decide +kernel)
    sBound362 matches362 check362 hQ hd
private noncomputable def F363 : Nat := 0x98f454b94b3a31ab1e8c449ef7abf0279da8e9dea7a4e966c646b4a083160355323d8e0b7f6fc42a95359a7a6ebe768e8cd01b9434db289c7438c45ecd86f1075a0a9a4c4823ec51b35f7a8808d78c94d1fba90412d8fa8975b7191c868db97ecb9c0eb6624b616389ba32f86a0281eb63ba85e5153fcff2123e3df1421d2fe8a39105a281f4daea85810dd9153f12335f0ef57411c866d785323615d83512b3dbb026bfc37b8d5f8c4b255aad827095437b096f0a0baee01e47ddfad2707389f040f25478de3e131527a2109a363bec537de1adb6e8eb1b7e13548f1057b740ab8c55de20a85d8fa3aa03758b990340b5f176caae44f127ca510e5531000a854f3c7f2041129b4ca553cdd258d922f398600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T363 : Nat := 47832147
private noncomputable def S363 : Nat := 6916
private noncomputable def exps363 : List (Nat × Nat) := [(3, 3), (11, 6)]
private noncomputable def certs363 : List (Nat × Gap) := [(1,⟨rootShift (F363*1) 0x14b30f9cf92a248c870e3e 1272 4, 3718, 5427, 1103, 1610⟩), (11,⟨rootShift (F363*11) 0x18f6e873ae1cbfb5e04106 1274 4, 736, 3665, 785, 3909⟩), (3,⟨rootShift (F363*3) 0x17e6d41d9d2321508d3411 1273 4, 173, 2671, 280, 4323⟩), (33,⟨rootShift (F363*33) 0x1cd395bdb2b4d87fd7d227 1275 4, 2252, 6873, 77, 235⟩)]
private theorem check363 : (certs363.all fun (r,w) => w.check (F363*r) S363) = true := by decide +kernel
private theorem sBound363 : T363 < (S363+1)^2 := by decide +kernel
private theorem matches363 : (certs363.map Prod.fst) = cores (exps363.map Prod.fst) := by decide +kernel
private theorem T_eq_363 : divProd 363 = T363 := by decide +kernel
private theorem fact_363_checked : F363*T363 = factorial 363 := by
  change F363*T363 = factFrom 1 0 (300+63)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_363 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 363) : factorial 363/Q+1 ≠ y^2 := by
  rw [T_eq_363] at hd
  exact exclude exps363 certs363 fact_363_checked (by decide +kernel) (by decide +kernel)
    sBound363 matches363 check363 hQ hd
private noncomputable def F364 : Nat := 0x4b089025aa10ef807062063a6c4dc3af2e3979f6f8f9b8dd8d317b348802c29dad749a90fc1ea2223ab929551b550d559400d7334391f216ce69db382020ad08e106daa1b73ccfc3dfcead0c3729f623c2ecffea604650fdab9d83484c30960403a64428dc399fb41116100850a674326e2121c2afd67e5e0350aa82d57b43aa409bbba2a40bbd488243b708c48029d2a4855475aca839b0ef5626da5e7cda4d8b81f470f4dbf5b8ecba872e7205bb7b1502066c4597871179239911fac0a22c527dfd34cc01a0ecd0bb82e57340e777d0ee528548d5bb827d8abb091869572f582a9cdd69694c33b7d7870c03d237f359369828a0ba9b3584eb360cea5dd91e318dd686fb9aea31ad1f18b72cb561055800000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T364 : Nat := 2325992456359936
private noncomputable def S364 : Nat := 48228544
private noncomputable def exps364 : List (Nat × Nat) := [(2, 12), (7, 6), (13, 6)]
private noncomputable def certs364 : List (Nat × Gap) := [(1,⟨rootShift (F364*1) 0xec6e1166d72255196e704 1264 4, 36773393, 43120421, 23144893, 27139664⟩), (13,⟨rootShift (F364*13) 0x8325d2605a70fcdb6e463 1265 4, 27268643, 41442734, 4752605, 7222983⟩), (7,⟨rootShift (F364*7) 0xb2b968222a99890039a54 1265 4, 7870643, 11952427, 24489502, 37189971⟩), (91,⟨rootShift (F364*91) 0x18c8db1e21779d08196024 1267 4, 132051, 15673231, 307939, 36549508⟩), (2,⟨rootShift (F364*2) 0xa72e64a276ed2b9c1abb8 1264 4, 16328509, 23022293, 33241436, 46868583⟩), (26,⟨rootShift (F364*26) 0xb9788dd9e15ec7022ff1d 1266 4, 28457119, 31545792, 17638602, 19553057⟩), (14,⟨rootShift (F364*14) 0xfcc116a01fc1fd7fc46b6 1266 4, 3973300, 5413453, 32675817, 44519417⟩), (182,⟨rootShift (F364*182) 0x11867d9b6a543db3fb7571 1267 4, 3022885, 30718854, 4009269, 40742585⟩)]
private theorem check364 : (certs364.all fun (r,w) => w.check (F364*r) S364) = true := by decide +kernel
private theorem sBound364 : T364 < (S364+1)^2 := by decide +kernel
private theorem matches364 : (certs364.map Prod.fst) = cores (exps364.map Prod.fst) := by decide +kernel
private theorem T_eq_364 : divProd 364 = T364 := by decide +kernel
private theorem fact_364_checked : F364*T364 = factorial 364 := by
  change F364*T364 = factFrom 1 0 (300+64)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_364 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 364) : factorial 364/Q+1 ≠ y^2 := by
  rw [T_eq_364] at hd
  exact exclude exps364 certs364 fact_364_checked (by decide +kernel) (by decide +kernel)
    sBound364 matches364 check364 hQ hd
private noncomputable def F365 : Nat := 0x1b2e18f1d71d5a521fff0c23c05ff073f3d5bfa6fe6c36090ee3a085aeaf81d4fc6b801fc2460e89dcf4d9e23a3581e2a6ba7c2b1ec53bd513198c2886674f77f34e3f4b9314b41d0d65ff7af8434a4bcbc9dbcb4033f41f87416499cf3e26c808140cfd8b43d1534cfd264fa14a470f8de1c8c2d4829c87a4de0dd572623cd104ea8cec0c1c775531233f045b4e5a30afefc8bfb888f1bb0ea031bb700227efdca2cf18d1f6711ac4ed7cee69c6ace678e67077d5f22c39488db21dc3580016a66e6649d3a232cc6ff2ce565caf7e32bf22ecc7eff7f25686371fb4e721fcbc3232c346bf4b468799d9bf6c4fc2b17cc8e70d50eeff9717073d9e65044e59f79f4613e9b2fc75dc5d90879144ecead6ae518bfb7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T365 : Nat := 133225
private noncomputable def S365 : Nat := 365
private noncomputable def exps365 : List (Nat × Nat) := [(5, 2), (73, 2)]
private noncomputable def certs365 : List (Nat × Gap) := [(1,⟨rootShift (F365*1) 0x311a8f9e472064afae5a3a 1285 4, 211, 360, 17, 29⟩), (73,⟨rootShift (F365*73) 0x2dfa2edc6e932c0a5a339d 1288 4, 49, 219, 81, 362⟩), (5,⟨rootShift (F365*5) 0x2beb739a40c46cefc73abb 1286 4, 4, 185, 5, 231⟩), (365,⟨rootShift (F365*365) 0x291f925f1e289362d15f2f 1289 4, 16, 27, 211, 356⟩)]
private theorem check365 : (certs365.all fun (r,w) => w.check (F365*r) S365) = true := by decide +kernel
private theorem sBound365 : T365 < (S365+1)^2 := by decide +kernel
private theorem matches365 : (certs365.map Prod.fst) = cores (exps365.map Prod.fst) := by decide +kernel
private theorem T_eq_365 : divProd 365 = T365 := by decide +kernel
private theorem fact_365_checked : F365*T365 = factorial 365 := by
  change F365*T365 = factFrom 1 0 (300+65)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_365 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 365) : factorial 365/Q+1 ≠ y^2 := by
  rw [T_eq_365] at hd
  exact exclude exps365 certs365 fact_365_checked (by decide +kernel) (by decide +kernel)
    sBound365 matches365 check365 hQ hd
private noncomputable def F366 : Nat := 0x12e84eb216a36cf1277fc00d7be3dae9d44b83f4d5c477ab73eb08fe4b97cd6704e3e19f49688589f125c640968916b8907e7bcf544629f53eae5d1db8836d5f215a7de2b420711ec1135df2749183fe2dfb4351177181bd7cae71cb79649904d14621b068b15de988af53f0582711ef555c38d067127be6e297055dfe388016778e5914c97e49211448af0282fa9b1fba8b808c37a304633ef982f44627ddee5d62a375eaf153d7a9094c0d819190c4c66533a49b677314c8ba79f4a838566db9cbf2f5f6c8b48e157b2134eaba3c01a224942dba407c5f76050712b15749b047ae66cfad3dd4c802384561296aa19064db8d35b61c7ce1ffffe550156a24f6addb2a742ccafb1f2b328202b6071724c1c769e100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T366 : Nat := 17944209936
private noncomputable def S366 : Nat := 133956
private noncomputable def exps366 : List (Nat × Nat) := [(2, 4), (3, 4), (61, 4)]
private noncomputable def certs366 : List (Nat × Gap) := [(1,⟨rootShift (F366*1) 0x1d6fdeee674de522d1f83a 1281 4, 84961, 98974, 64274, 74875⟩), (61,⟨rootShift (F366*61) 0x3c4de9036f8fbff281fcd1 1284 4, 46452, 107839, 53503, 124208⟩), (3,⟨rootShift (F366*3) 0x10fed648e0ddbc20397cf3 1281 4, 18174, 114809, 12881, 81372⟩), (183,⟨rootShift (F366*183) 0x22d114e4b385fb354fe45a 1284 4, 25584, 26519, 107015, 110926⟩), (2,⟨rootShift (F366*2) 0x14d0aa553564c82ed84b3d 1281 4, 86444, 124299, 16775, 24121⟩), (122,⟨rootShift (F366*122) 0x2aa44041447e3a6c274bec 1284 4, 11216, 62349, 17893, 99466⟩), (6,⟨rootShift (F366*6) 0x1809034471c5931013b7bd 1282 4, 62135, 133347, 1903, 4084⟩), (366,⟨rootShift (F366*366) 0x313d003b1df0c9f5991671 1285 4, 70199, 95893, 64661, 88328⟩)]
private theorem check366 : (certs366.all fun (r,w) => w.check (F366*r) S366) = true := by decide +kernel
private theorem sBound366 : T366 < (S366+1)^2 := by decide +kernel
private theorem matches366 : (certs366.map Prod.fst) = cores (exps366.map Prod.fst) := by decide +kernel
private theorem T_eq_366 : divProd 366 = T366 := by decide +kernel
private theorem fact_366_checked : F366*T366 = factorial 366 := by
  change F366*T366 = factFrom 1 0 (300+66)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_366 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 366) : factorial 366/Q+1 ≠ y^2 := by
  rw [T_eq_366] at hd
  exact exclude exps366 certs366 fact_366_checked (by decide +kernel) (by decide +kernel)
    sBound366 matches366 check366 hQ hd
private noncomputable def F367 : Nat := 0x4efe9ec2d5c4b0643b7f9b021359859bdd8a8292ddca056445d0f398f39fd3e899cd4c75e65de0a93716eedb4601618e051670c614fcfc1dc383aa2c0dfc2520933b2a4c4aa4792d14ba26735255ca97e8be4f63811c5039706ee9c107b1827388b5e72b84341242f23b484bfd1afb299309556163b366e130ab1abaad0d3274665045a0cd3eace5b8c991ba44d85ca6cb06b3a9fe52c95d5937d400adbedb3e4986718c110e0d175433f3b9a5a3d18b25078e6de9c4df45e56237794749d136243b675de4c7003c58183c7a479251bd0177ed5cb5d7a63a327d7d2af3af6464d9eac298227d8b2890925374c8c663bba198d3a89a0be51a6b49f2a08371a5cef13c6a2dddfd4b6cc8e60e584d9b2e212f2a3d29ab0c481000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T367 : Nat := 367
private noncomputable def S367 : Nat := 19
private noncomputable def exps367 : List (Nat × Nat) := [(367, 1)]
private noncomputable def certs367 : List (Nat × Gap) := [(1,⟨rootShift (F367*1) 0x399b4156c3e073f866bdbc 1298 4, 2, 13, 3, 19⟩), (367,⟨rootShift (F367*367) 0x60399d57b74133a4d96ec6 1302 4, 16, 19, 11, 13⟩)]
private theorem check367 : (certs367.all fun (r,w) => w.check (F367*r) S367) = true := by decide +kernel
private theorem sBound367 : T367 < (S367+1)^2 := by decide +kernel
private theorem matches367 : (certs367.map Prod.fst) = cores (exps367.map Prod.fst) := by decide +kernel
private theorem T_eq_367 : divProd 367 = T367 := by decide +kernel
private theorem fact_367_checked : F367*T367 = factorial 367 := by
  change F367*T367 = factFrom 1 0 (300+67)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_367 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 367) : factorial 367/Q+1 ≠ y^2 := by
  rw [T_eq_367] at hd
  exact exclude exps367 certs367 fact_367_checked (by decide +kernel) (by decide +kernel)
    sBound367 matches367 check367 hQ hd
private noncomputable def F368 : Nat := 0x1a856941fd697838061b701da24b4819ccc5405ab378f811835b417422076f36d5b486fd55a108f94ee4c316882fe13e331fc15d768610e61de456c87bb70c17b05ea4c1f6a1d7ea2b743bc213e99d3c501352fcf197a4c35cc011e1e277c06d929692da65bce799e8ad51d013ae4a9f0790238f1d63dee2830fc9427103d465c3efcbfb5e95d1c1102a99bef017b576eadb4e4c43665a0d66a0dcad71c3cb151b545e5e11e057cbcc935919371720e37b24874160e579354d84fdbf645e5ceda56e0b3e1ab1803960f1117a81b6772309f997905d78a58892198ba0cef567979781c2ed0598893672969a2b397198c9bad3802818481ef353403dba3d3b43b419acb05b1da0be83b909d3918616c2ea528a6704ca80f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private noncomputable def T368 : Nat := 6748994797568
private noncomputable def S368 : Nat := 2597882
private noncomputable def exps368 : List (Nat × Nat) := [(2, 20), (23, 5)]
private noncomputable def certs368 : List (Nat × Gap) := [(1,⟨rootShift (F368*1) 0x31b5c388906b6eede9537a 1285 4, 308257, 1912396, 210597, 1306523⟩), (23,⟨rootShift (F368*23) 0x2976054e9e53e21cd3f2d0 1287 4, 1586811, 1693211, 872582, 931091⟩), (2,⟨rootShift (F368*2) 0x232679503c93c6bac9c310 1285 4, 211010, 518659, 923139, 2269060⟩), (46,⟨rootShift (F368*46) 0x3aa27df83a608dd5607c31 1288 4, 424037, 856173, 1081742, 2184145⟩)]
private theorem check368 : (certs368.all fun (r,w) => w.check (F368*r) S368) = true := by decide +kernel
private theorem sBound368 : T368 < (S368+1)^2 := by decide +kernel
private theorem matches368 : (certs368.map Prod.fst) = cores (exps368.map Prod.fst) := by decide +kernel
private theorem T_eq_368 : divProd 368 = T368 := by decide +kernel
private theorem fact_368_checked : F368*T368 = factorial 368 := by
  change F368*T368 = factFrom 1 0 (300+68)
  rw [factFrom_add, anchor_300]
  decide +kernel
theorem exclude_368 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 368) : factorial 368/Q+1 ≠ y^2 := by
  rw [T_eq_368] at hd
  exact exclude exps368 certs368 fact_368_checked (by decide +kernel) (by decide +kernel)
    sBound368 matches368 check368 hQ hd
theorem band_359_369 {n Q y : Nat} (lo : 359 ≤ n) (hi : n < 369) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn359 : n=359
  · subst n; exact exclude_359 hQ hd
  by_cases hn360 : n=360
  · subst n; exact exclude_360 hQ hd
  by_cases hn361 : n=361
  · subst n; exact exclude_361 hQ hd
  by_cases hn362 : n=362
  · subst n; exact exclude_362 hQ hd
  by_cases hn363 : n=363
  · subst n; exact exclude_363 hQ hd
  by_cases hn364 : n=364
  · subst n; exact exclude_364 hQ hd
  by_cases hn365 : n=365
  · subst n; exact exclude_365 hQ hd
  by_cases hn366 : n=366
  · subst n; exact exclude_366 hQ hd
  by_cases hn367 : n=367
  · subst n; exact exclude_367 hQ hd
  by_cases hn368 : n=368
  · subst n; exact exclude_368 hQ hd
  omega

theorem band_249_369 {n Q y : Nat} (lo : 249 ≤ n) (hi : n < 369) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop259 : n<259
  · exact band_249_259 (by omega) stop259 hQ hd
  by_cases stop269 : n<269
  · exact band_259_269 (by omega) stop269 hQ hd
  by_cases stop279 : n<279
  · exact band_269_279 (by omega) stop279 hQ hd
  by_cases stop289 : n<289
  · exact band_279_289 (by omega) stop289 hQ hd
  by_cases stop299 : n<299
  · exact band_289_299 (by omega) stop299 hQ hd
  by_cases stop309 : n<309
  · exact band_299_309 (by omega) stop309 hQ hd
  by_cases stop319 : n<319
  · exact band_309_319 (by omega) stop319 hQ hd
  by_cases stop329 : n<329
  · exact band_319_329 (by omega) stop329 hQ hd
  by_cases stop339 : n<339
  · exact band_329_339 (by omega) stop339 hQ hd
  by_cases stop349 : n<349
  · exact band_339_349 (by omega) stop349 hQ hd
  by_cases stop359 : n<359
  · exact band_349_359 (by omega) stop359 hQ hd
  exact band_359_369 (by omega) hi hQ hd
end KihelFarey
