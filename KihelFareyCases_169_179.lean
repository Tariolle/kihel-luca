module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F169 : Nat := 0x1d03ebe1fc9679bc366bc1d38dcd1c21e8d84b5fd716db6983353bce76cb126f86cda6214c9bdce0e84ecd59e996cf5789b9a4d3a8d19685ac1534a75827f317309976db4f500c0607059e999237c8ccfbbc3a0bc7749006aef841c15c3dd1e5af086b70b5da19662e00000000000000000000000000000000000000000
private def T169 : Nat := 2197
private def S169 : Nat := 46
private def exps169 : List (Nat × Nat) := [(13, 3)]
private def certs169 : List (Nat × Gap) := [(1,⟨rootFrom (F169*1) (2891901802 <<< 469) 16, 17, 23, 20, 27⟩), (13,⟨rootFrom (F169*13) (2606725058 <<< 471) 16, 5, 38, 2, 15⟩)]
private theorem check169 : (certs169.all fun (r,w) => w.check (F169*r) S169) = true := by decide +kernel
private theorem sBound169 : T169 < (S169+1)^2 := by decide +kernel
private theorem matches169 : (certs169.map Prod.fst) = cores (exps169.map Prod.fst) := by decide +kernel
private theorem T_eq_169 : divProd 169 = T169 := by decide +kernel
private theorem fact_169_checked : F169*T169 = factorial 169 := by
  change F169*T169 = factFrom 1 0 (100+69)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_169 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 169) : factorial 169/Q+1 ≠ y^2 := by
  rw [T_eq_169] at hd
  exact exclude exps169 certs169 fact_169_checked (by decide +kernel) (by decide +kernel)
    sBound169 matches169 check169 hQ hd
#print axioms exclude_169
private def F170 : Nat := 0x35256032afc6249eea531f2958081d9bedc45cfa559f9aedb3902b8fd89619fde281b756fc84bf1f5221e5dfea1e9d324790fd6c7f7bfb47d141e512113ab04358cd10096ff167f7b1e0b268e9a45112ed3d9be455bb9a8472b780666057bdc0f9a93fabf1639a3c0000000000000000000000000000000000000000
private def T170 : Nat := 835210000
private def S170 : Nat := 28900
private def exps170 : List (Nat × Nat) := [(2, 4), (5, 4), (17, 4)]
private def certs170 : List (Nat × Gap) := [(1,⟨rootFrom (F170*1) (3913858878 <<< 463) 16, 386, 2163, 5129, 28741⟩), (17,⟨rootFrom (F170*17) (4034313390 <<< 465) 16, 10446, 17953, 6451, 11087⟩), (5,⟨rootFrom (F170*5) (2187913627 <<< 465) 16, 4591, 20475, 4056, 18089⟩), (85,⟨rootFrom (F170*85) (2255249746 <<< 467) 16, 162, 3515, 1253, 27187⟩), (2,⟨rootFrom (F170*2) (2767516154 <<< 464) 16, 5414, 7005, 17889, 23146⟩), (34,⟨rootFrom (F170*34) (2852690356 <<< 466) 16, 5754, 28529, 191, 947⟩), (10,⟨rootFrom (F170*10) (3094177124 <<< 465) 16, 5213, 13401, 8495, 21838⟩), (170,⟨rootFrom (F170*170) (3189404777 <<< 467) 16, 23703, 28840, 586, 713⟩)]
private theorem check170 : (certs170.all fun (r,w) => w.check (F170*r) S170) = true := by decide +kernel
private theorem sBound170 : T170 < (S170+1)^2 := by decide +kernel
private theorem matches170 : (certs170.map Prod.fst) = cores (exps170.map Prod.fst) := by decide +kernel
private theorem T_eq_170 : divProd 170 = T170 := by decide +kernel
private theorem fact_170_checked : F170*T170 = factorial 170 := by
  change F170*T170 = factFrom 1 0 (100+70)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_170 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 170) : factorial 170/Q+1 ≠ y^2 := by
  rw [T_eq_170] at hd
  exact exclude exps170 certs170 fact_170_checked (by decide +kernel) (by decide +kernel)
    sBound170 matches170 check170 hQ hd
#print axioms exclude_170
private def F171 : Nat := 0x1729b7ee6d4e16a638612a54f3c81a8f97aae64dd7e639f8ad11373e42cc31e5bb9d3bd930d9465a89b3e84be144a919904a4f5e63d4b78595f80680cc4536b0b4f0792aa14905e5265d305d82a3716a8e94375e6a359e84b36128d93f2f2f205f404ac84a7c72bbf5c00000000000000000000000000000000000000000
private def T171 : Nat := 5000211
private def S171 : Nat := 2236
private def exps171 : List (Nat × Nat) := [(3, 6), (19, 3)]
private def certs171 : List (Nat × Gap) := [(1,⟨rootFrom (F171*1) (2583847807 <<< 471) 16, 1, 457, 4, 1827⟩), (19,⟨rootFrom (F171*19) (2815682869 <<< 473) 16, 189, 590, 641, 2001⟩), (3,⟨rootFrom (F171*3) (2237677840 <<< 472) 16, 112, 169, 1401, 2114⟩), (57,⟨rootFrom (F171*57) (2438452893 <<< 474) 16, 888, 935, 1247, 1313⟩)]
private theorem check171 : (certs171.all fun (r,w) => w.check (F171*r) S171) = true := by decide +kernel
private theorem sBound171 : T171 < (S171+1)^2 := by decide +kernel
private theorem matches171 : (certs171.map Prod.fst) = cores (exps171.map Prod.fst) := by decide +kernel
private theorem T_eq_171 : divProd 171 = T171 := by decide +kernel
private theorem fact_171_checked : F171*T171 = factorial 171 := by
  change F171*T171 = factFrom 1 0 (100+71)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_171 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 171) : factorial 171/Q+1 ≠ y^2 := by
  rw [T_eq_171] at hd
  exact exclude exps171 certs171 fact_171_checked (by decide +kernel) (by decide +kernel)
    sBound171 matches171 check171 hQ hd
#print axioms exclude_171
private def F172 : Nat := 0xf4af1a5f8444ace8d887a0e1eb3e5b6e04c3f63154a021f025edc602b01f5837e15291c791cefd5aaf250c93d19a6adec49338c79654e0b32183e74bec2aa2cc4045e3d23ed1cfd88556cad6c26c1dd3e2d1c273fa62f98d8e7600646b024f7c85da1cff2fc17e4872e740000000000000000000000000000000000000000
private def T172 : Nat := 5088448
private def S172 : Nat := 2255
private def exps172 : List (Nat × Nat) := [(2, 6), (43, 3)]
private def certs172 : List (Nat × Gap) := [(1,⟨rootFrom (F172*1) (4198968929 <<< 474) 16, 405, 826, 886, 1807⟩), (43,⟨rootFrom (F172*43) (3441810077 <<< 477) 16, 1511, 1999, 1093, 1446⟩), (2,⟨rootFrom (F172*2) (2969119404 <<< 475) 16, 40, 41, 2161, 2215⟩), (86,⟨rootFrom (F172*86) (2433727245 <<< 478) 16, 7, 1214, 12, 2081⟩)]
private theorem check172 : (certs172.all fun (r,w) => w.check (F172*r) S172) = true := by decide +kernel
private theorem sBound172 : T172 < (S172+1)^2 := by decide +kernel
private theorem matches172 : (certs172.map Prod.fst) = cores (exps172.map Prod.fst) := by decide +kernel
private theorem T_eq_172 : divProd 172 = T172 := by decide +kernel
private theorem fact_172_checked : F172*T172 = factorial 172 := by
  change F172*T172 = factFrom 1 0 (100+72)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_172 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 172) : factorial 172/Q+1 ≠ y^2 := by
  rw [T_eq_172] at hd
  exact exclude exps172 certs172 fact_172_checked (by decide +kernel) (by decide +kernel)
    sBound172 matches172 check172 hQ hd
#print axioms exclude_172
private def F173 : Nat := 0x4a36229ef3c107344ffa24acbd25e5e16e7c822986b3604312b4ed53fd3445b4d4bc17bc580a5829d2ca5be04e2c964547fd49d2d2a986b57c5c7e34f0250f67b44762809a73090aa2b2ea9da230240ced554ffac6732841adb2ec8ef4cf8fa51ba5bed6ea972ec1cfaf80927000000000000000000000000000000000000000000
private def T173 : Nat := 173
private def S173 : Nat := 13
private def exps173 : List (Nat × Nat) := [(173, 1)]
private def certs173 : List (Nat × Gap) := [(1,⟨rootFrom (F173*1) (2312466146 <<< 486) 16, 0, 1, 1, 13⟩), (173,⟨rootFrom (F173*173) (3801967919 <<< 489) 16, 10, 13, 7, 9⟩)]
private theorem check173 : (certs173.all fun (r,w) => w.check (F173*r) S173) = true := by decide +kernel
private theorem sBound173 : T173 < (S173+1)^2 := by decide +kernel
private theorem matches173 : (certs173.map Prod.fst) = cores (exps173.map Prod.fst) := by decide +kernel
private theorem T_eq_173 : divProd 173 = T173 := by decide +kernel
private theorem fact_173_checked : F173*T173 = factorial 173 := by
  change F173*T173 = factFrom 1 0 (100+73)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_173 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 173) : factorial 173/Q+1 ≠ y^2 := by
  rw [T_eq_173] at hd
  exact exclude exps173 certs173 fact_173_checked (by decide +kernel) (by decide +kernel)
    sBound173 matches173 check173 hQ hd
#print axioms exclude_173
private def F174 : Nat := 0x9fb760d3f47e59a7a737896cba0b8a592415d8a781a30a7edc1a6d2d62bb85836d9483e42a8f514c21aa44efd302da8e7dbc5dae171ed093632dc0408b4527e8903a18e2278a0533370ecf7929142bb1e8b548c9703c22070d9091c3c85597f23255a09020c0529751249a00000000000000000000000000000000000000000
private def T174 : Nat := 916636176
private def S174 : Nat := 30276
private def exps174 : List (Nat × Nat) := [(2, 4), (3, 4), (29, 4)]
private def certs174 : List (Nat × Gap) := [(1,⟨rootFrom (F174*1) (3392458377 <<< 478) 16, 535, 1767, 8953, 29570⟩), (29,⟨rootFrom (F174*29) (2283618433 <<< 481) 16, 3217, 6310, 14243, 27937⟩), (3,⟨rootFrom (F174*3) (2937955136 <<< 479) 16, 9416, 12097, 17673, 22705⟩), (87,⟨rootFrom (F174*87) (3955343150 <<< 481) 16, 24171, 27752, 8066, 9261⟩), (2,⟨rootFrom (F174*2) (2398830323 <<< 479) 16, 509, 28118, 389, 21489⟩), (58,⟨rootFrom (F174*58) (3229524159 <<< 481) 16, 244, 23319, 79, 7550⟩), (6,⟨rootFrom (F174*6) (4154895999 <<< 479) 16, 6830, 8501, 20911, 26027⟩), (174,⟨rootFrom (F174*174) (2796849964 <<< 482) 16, 17276, 30129, 3613, 6301⟩)]
private theorem check174 : (certs174.all fun (r,w) => w.check (F174*r) S174) = true := by decide +kernel
private theorem sBound174 : T174 < (S174+1)^2 := by decide +kernel
private theorem matches174 : (certs174.map Prod.fst) = cores (exps174.map Prod.fst) := by decide +kernel
private theorem T_eq_174 : divProd 174 = T174 := by decide +kernel
private theorem fact_174_checked : F174*T174 = factorial 174 := by
  change F174*T174 = factFrom 1 0 (100+74)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_174 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 174) : factorial 174/Q+1 ≠ y^2 := by
  rw [T_eq_174] at hd
  exact exclude exps174 certs174 fact_174_checked (by decide +kernel) (by decide +kernel)
    sBound174 matches174 check174 hQ hd
#print axioms exclude_174
private def F175 : Nat := 0x48f1b190b190ef50ef712715345469ccc57db7ab8791869de536d93dffe07095e8219cde4ad9cb0aec94e1b9d7ba1b72fc1660f8bbf8e4d2c0d28cd1ec1a29860a737d3ba8b4a57cf31c69d2bd35dd2ae42e5b2f9a3e2ed32905eafc0b0dab64c1a3dc0a061b57ade449d999a000000000000000000000000000000000000000000
private def T175 : Nat := 5359375
private def S175 : Nat := 2315
private def exps175 : List (Nat × Nat) := [(5, 6), (7, 3)]
private def certs175 : List (Nat × Gap) := [(1,⟨rootFrom (F175*1) (2292635487 <<< 486) 16, 151, 1677, 85, 944⟩), (7,⟨rootFrom (F175*7) (3032871673 <<< 487) 16, 1374, 2185, 205, 326⟩), (5,⟨rootFrom (F175*5) (2563244399 <<< 487) 16, 1439, 2206, 409, 627⟩), (35,⟨rootFrom (F175*35) (3390853614 <<< 488) 16, 1814, 2239, 175, 216⟩)]
private theorem check175 : (certs175.all fun (r,w) => w.check (F175*r) S175) = true := by decide +kernel
private theorem sBound175 : T175 < (S175+1)^2 := by decide +kernel
private theorem matches175 : (certs175.map Prod.fst) = cores (exps175.map Prod.fst) := by decide +kernel
private theorem T_eq_175 : divProd 175 = T175 := by decide +kernel
private theorem fact_175_checked : F175*T175 = factorial 175 := by
  change F175*T175 = factFrom 1 0 (100+75)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_175 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 175) : factorial 175/Q+1 ≠ y^2 := by
  rw [T_eq_175] at hd
  exact exclude exps175 certs175 fact_175_checked (by decide +kernel) (by decide +kernel)
    sBound175 matches175 check175 hQ hd
#print axioms exclude_175
private def F176 : Nat := 0x684d60acc596aa728eb0c7f00f302829bc134b16a4a603f8ad26d04720a786cfed06b87d733f27b5acc839005dc37761ca43a5bb27046309d03ede466a425813998755d1243549f9b7e9f2afd898c43f451c6af7dac3547361d4ec3cd1107ad4e4891fdf4bcc400b5287b6994e600000000000000000000000000000000000000
private def T176 : Nat := 168874213376
private def S176 : Nat := 410943
private def exps176 : List (Nat × Nat) := [(2, 20), (11, 5)]
private def certs176 : List (Nat × Gap) := [(1,⟨rootFrom (F176*1) (2741490407 <<< 482) 16, 33941, 101637, 106020, 317479⟩), (11,⟨rootFrom (F176*11) (2273123762 <<< 484) 16, 271974, 288053, 141053, 149392⟩), (2,⟨rootFrom (F176*2) (3877052914 <<< 482) 16, 183023, 379767, 28772, 59701⟩), (22,⟨rootFrom (F176*22) (3214682452 <<< 484) 16, 63915, 390196, 3841, 23449⟩)]
private theorem check176 : (certs176.all fun (r,w) => w.check (F176*r) S176) = true := by decide +kernel
private theorem sBound176 : T176 < (S176+1)^2 := by decide +kernel
private theorem matches176 : (certs176.map Prod.fst) = cores (exps176.map Prod.fst) := by decide +kernel
private theorem T_eq_176 : divProd 176 = T176 := by decide +kernel
private theorem fact_176_checked : F176*T176 = factorial 176 := by
  change F176*T176 = factFrom 1 0 (100+76)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_176 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 176) : factorial 176/Q+1 ≠ y^2 := by
  rw [T_eq_176] at hd
  exact exclude exps176 certs176 fact_176_checked (by decide +kernel) (by decide +kernel)
    sBound176 matches176 check176 hQ hd
#print axioms exclude_176
private def F177 : Nat := 0x172b7db66421a13cb223ec772251423cff3b807ff5b062d39054d90664c45837b14b2a371d0d7fa8babaaebffdf57015c5e6bd0c3b71cc5dca5e52544a2b97165e37edd795f7d7898658f7f395abadc45a593b031901fd34eafcb2cb0f31db59222ac2546e15236d119fec78ac16e20000000000000000000000000000000000000000000
private def T177 : Nat := 31329
private def S177 : Nat := 177
private def exps177 : List (Nat × Nat) := [(3, 2), (59, 2)]
private def certs177 : List (Nat × Gap) := [(1,⟨rootFrom (F177*1) (2584233975 <<< 497) 16, 65, 146, 61, 137⟩), (59,⟨rootFrom (F177*59) (2481234726 <<< 500) 16, 55, 82, 108, 161⟩), (3,⟨rootFrom (F177*3) (2238012272 <<< 498) 16, 21, 122, 26, 151⟩), (177,⟨rootFrom (F177*177) (2148812306 <<< 501) 16, 116, 159, 27, 37⟩)]
private theorem check177 : (certs177.all fun (r,w) => w.check (F177*r) S177) = true := by decide +kernel
private theorem sBound177 : T177 < (S177+1)^2 := by decide +kernel
private theorem matches177 : (certs177.map Prod.fst) = cores (exps177.map Prod.fst) := by decide +kernel
private theorem T_eq_177 : divProd 177 = T177 := by decide +kernel
private theorem fact_177_checked : F177*T177 = factorial 177 := by
  change F177*T177 = factFrom 1 0 (100+77)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_177 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 177) : factorial 177/Q+1 ≠ y^2 := by
  rw [T_eq_177] at hd
  exact exclude exps177 certs177 fact_177_checked (by decide +kernel) (by decide +kernel)
    sBound177 matches177 check177 hQ hd
#print axioms exclude_177
private def F178 : Nat := 0xfee07c013e3304c4090b5a5ee03ec609985d8db92145a81d3567832bd0b2605b4a1138ec1c43ae5cc1c5c10d767d402a7a3e11bfd1258778fca40ae8bea40070eec5fb222bdc02e522b9564b8fc716b0668a3dbcf3b934de4ba3245c6bbb5d2d37f06ebad3c184b5d16db05e89b7c390000000000000000000000000000000000000000000
private def T178 : Nat := 31684
private def S178 : Nat := 178
private def exps178 : List (Nat × Nat) := [(2, 2), (89, 2)]
private def certs178 : List (Nat × Gap) := [(1,⟨rootFrom (F178*1) (4285535629 <<< 500) 16, 111, 137, 47, 58⟩), (89,⟨rootFrom (F178*89) (2526853892 <<< 504) 16, 59, 147, 57, 142⟩), (2,⟨rootFrom (F178*2) (3030331305 <<< 501) 16, 103, 115, 146, 163⟩), (178,⟨rootFrom (F178*178) (3573511044 <<< 504) 16, 78, 97, 115, 143⟩)]
private theorem check178 : (certs178.all fun (r,w) => w.check (F178*r) S178) = true := by decide +kernel
private theorem sBound178 : T178 < (S178+1)^2 := by decide +kernel
private theorem matches178 : (certs178.map Prod.fst) = cores (exps178.map Prod.fst) := by decide +kernel
private theorem T_eq_178 : divProd 178 = T178 := by decide +kernel
private theorem fact_178_checked : F178*T178 = factorial 178 := by
  change F178*T178 = factFrom 1 0 (100+78)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_178 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 178) : factorial 178/Q+1 ≠ y^2 := by
  rw [T_eq_178] at hd
  exact exclude exps178 certs178 fact_178_checked (by decide +kernel) (by decide +kernel)
    sBound178 matches178 check178 hQ hd
#print axioms exclude_178
theorem band_169_179 {n Q y : Nat} (lo : 169 ≤ n) (hi : n < 179) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn169 : n=169
  · subst n; exact exclude_169 hQ hd
  by_cases hn170 : n=170
  · subst n; exact exclude_170 hQ hd
  by_cases hn171 : n=171
  · subst n; exact exclude_171 hQ hd
  by_cases hn172 : n=172
  · subst n; exact exclude_172 hQ hd
  by_cases hn173 : n=173
  · subst n; exact exclude_173 hQ hd
  by_cases hn174 : n=174
  · subst n; exact exclude_174 hQ hd
  by_cases hn175 : n=175
  · subst n; exact exclude_175 hQ hd
  by_cases hn176 : n=176
  · subst n; exact exclude_176 hQ hd
  by_cases hn177 : n=177
  · subst n; exact exclude_177 hQ hd
  by_cases hn178 : n=178
  · subst n; exact exclude_178 hQ hd
  omega
end KihelFarey
