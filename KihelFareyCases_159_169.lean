module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F159 : Nat := 0xd268e9365d845a74136a2d92668dc1dd0c3a0634c230ed0de0db37fc8eccf988ecac337b45877bdd29d29352a03aac18eda96fb745b89908b4ca6a50a0e614d43acee4fb7fec9b9515ff1b33134617802be08b0e774d311978a868f5d8f67c70200000000000000000000000000000000000000
private def T159 : Nat := 25281
private def S159 : Nat := 159
private def exps159 : List (Nat × Nat) := [(3, 2), (53, 2)]
private def certs159 : List (Nat × Gap) := [(1,⟨rootFrom (F159*1) (3893793082 <<< 430) 16, 55, 116, 46, 97⟩), (53,⟨rootFrom (F159*53) (3543405191 <<< 433) 16, 15, 16, 136, 145⟩), (3,⟨rootFrom (F159*3) (3372123727 <<< 431) 16, 36, 121, 25, 84⟩), (159,⟨rootFrom (F159*159) (3068678911 <<< 434) 16, 91, 127, 43, 60⟩)]
private theorem check159 : (certs159.all fun (r,w) => w.check (F159*r) S159) = true := by decide +kernel
private theorem sBound159 : T159 < (S159+1)^2 := by decide +kernel
private theorem matches159 : (certs159.map Prod.fst) = cores (exps159.map Prod.fst) := by decide +kernel
private theorem T_eq_159 : divProd 159 = T159 := by decide +kernel
private theorem fact_159_checked : F159*T159 = factorial 159 := by
  change F159*T159 = factFrom 1 0 (100+59)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_159 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 159) : factorial 159/Q+1 ≠ y^2 := by
  rw [T_eq_159] at hd
  exact exclude exps159 certs159 fact_159_checked (by decide +kernel) (by decide +kernel)
    sBound159 matches159 check159 hQ hd
#print axioms exclude_159
private def F160 : Nat := 0x35319690c1d8a02cf9fb6f294dfdec8f0c6c16b05fc1d3afbcda321aa2696e622afa69b2814dc394e0f33b29d3af3b778bda57548bd3e9e227023c5391d235dc15a2ccb9bc0ec21c41be754d49e5dc0376536b3e95f6a7ee2716522ddf01047b5d00000000000000000000000000000000
private def T160 : Nat := 16777216000000
private def S160 : Nat := 4096000
private def exps160 : List (Nat × Nat) := [(2, 30), (5, 6)]
private def certs160 : List (Nat × Gap) := [(1,⟨rootFrom (F160*1) (3915615051 <<< 419) 16, 48371, 3428602, 12078, 856105⟩), (5,⟨rootFrom (F160*5) (2188895357 <<< 421) 16, 757980, 1668349, 1576369, 3469661⟩), (2,⟨rootFrom (F160*2) (2768757955 <<< 420) 16, 1306692, 4050401, 36065, 111792⟩), (10,⟨rootFrom (F160*10) (3095565501 <<< 421) 16, 2933453, 3827085, 238433, 311068⟩)]
private theorem check160 : (certs160.all fun (r,w) => w.check (F160*r) S160) = true := by decide +kernel
private theorem sBound160 : T160 < (S160+1)^2 := by decide +kernel
private theorem matches160 : (certs160.map Prod.fst) = cores (exps160.map Prod.fst) := by decide +kernel
private theorem T_eq_160 : divProd 160 = T160 := by decide +kernel
private theorem fact_160_checked : F160*T160 = factorial 160 := by
  change F160*T160 = factFrom 1 0 (100+60)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_160 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 160) : factorial 160/Q+1 ≠ y^2 := by
  rw [T_eq_160] at hd
  exact exclude exps160 certs160 fact_160_checked (by decide +kernel) (by decide +kernel)
    sBound160 matches160 check160 hQ hd
#print axioms exclude_160
private def F161 : Nat := 0x50a9bacd593a678fbaf9532c85cb82ab1af61792c219c5334f0bf728702b742188608bdb6e434356815699975a1126ac363c0fce7ddfa1bdeb4d4d9da1c4f31d2a3ff022b1124e0d15ae8cdbaf63577dfed54dd4a4f1fad2d96ef0d719716b31a094000000000000000000000000000000000000000
private def T161 : Nat := 25921
private def S161 : Nat := 161
private def exps161 : List (Nat × Nat) := [(7, 2), (23, 2)]
private def certs161 : List (Nat × Gap) := [(1,⟨rootFrom (F161*1) (2410888257 <<< 438) 16, 11, 49, 31, 138⟩), (23,⟨rootFrom (F161*23) (2890553475 <<< 440) 16, 45, 143, 17, 54⟩), (7,⟨rootFrom (F161*7) (3189305383 <<< 439) 16, 5, 94, 4, 75⟩), (161,⟨rootFrom (F161*161) (3823842823 <<< 441) 16, 12, 17, 113, 160⟩)]
private theorem check161 : (certs161.all fun (r,w) => w.check (F161*r) S161) = true := by decide +kernel
private theorem sBound161 : T161 < (S161+1)^2 := by decide +kernel
private theorem matches161 : (certs161.map Prod.fst) = cores (exps161.map Prod.fst) := by decide +kernel
private theorem T_eq_161 : divProd 161 = T161 := by decide +kernel
private theorem fact_161_checked : F161*T161 = factorial 161 := by
  change F161*T161 = factFrom 1 0 (100+61)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_161 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 161) : factorial 161/Q+1 ≠ y^2 := by
  rw [T_eq_161] at hd
  exact exclude exps161 certs161 fact_161_checked (by decide +kernel) (by decide +kernel)
    sBound161 matches161 check161 hQ hd
#print axioms exclude_161
private def F162 : Nat := 0xc6f371da0927760ff05164811ea1d4a6586f043d6f87647c316870fd3e0a600e1ba81121465004025186a6778fe5722bba3ecf1e5c3d36e5302eeb7491823286bc90a71e3a7d4f3534c580c8773d1979b4ff8b094ed0caed784215d710e41b89400000000000000000000000000000000000000
private def T162 : Nat := 111577100832
private def S162 : Nat := 334031
private def exps162 : List (Nat × Nat) := [(2, 5), (3, 20)]
private def certs162 : List (Nat × Gap) := [(1,⟨rootFrom (F162*1) (3786281451 <<< 430) 16, 51472, 295965, 12869, 73997⟩), (3,⟨rootFrom (F162*3) (3279015922 <<< 431) 16, 160231, 190401, 143868, 170957⟩), (2,⟨rootFrom (F162*2) (2677305289 <<< 431) 16, 74179, 146533, 113565, 224336⟩), (6,⟨rootFrom (F162*6) (2318614394 <<< 432) 16, 54313, 231180, 74462, 316943⟩)]
private theorem check162 : (certs162.all fun (r,w) => w.check (F162*r) S162) = true := by decide +kernel
private theorem sBound162 : T162 < (S162+1)^2 := by decide +kernel
private theorem matches162 : (certs162.map Prod.fst) = cores (exps162.map Prod.fst) := by decide +kernel
private theorem T_eq_162 : divProd 162 = T162 := by decide +kernel
private theorem fact_162_checked : F162*T162 = factorial 162 := by
  change F162*T162 = factFrom 1 0 (100+62)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_162 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 162) : factorial 162/Q+1 ≠ y^2 := by
  rw [T_eq_162] at hd
  exact exclude exps162 certs162 fact_162_checked (by decide +kernel) (by decide +kernel)
    sBound162 matches162 check162 hQ hd
#print axioms exclude_162
private def F163 : Nat := 0x14307602be5b7f13602a4c216accb88a80cb3fbd1f8c56fde2c2ac2d0ade8f27c601b63e0f6d24788eb2bd00bd2612e73379e99cc5e4acc02f6703646f732de17e03fe63fcbc53637ec1fc0c8edc078a2fadf922445afa927751e052624fcf986d10824fa8000000000000000000000000000000000000000
private def T163 : Nat := 163
private def S163 : Nat := 12
private def exps163 : List (Nat × Nat) := [(163, 1)]
private def certs163 : List (Nat × Gap) := [(1,⟨rootFrom (F163*1) (2412295533 <<< 449) 16, 5, 6, 6, 7⟩), (163,⟨rootFrom (F163*163) (3849765957 <<< 452) 16, 8, 9, 9, 10⟩)]
private theorem check163 : (certs163.all fun (r,w) => w.check (F163*r) S163) = true := by decide +kernel
private theorem sBound163 : T163 < (S163+1)^2 := by decide +kernel
private theorem matches163 : (certs163.map Prod.fst) = cores (exps163.map Prod.fst) := by decide +kernel
private theorem T_eq_163 : divProd 163 = T163 := by decide +kernel
private theorem fact_163_checked : F163*T163 = factorial 163 := by
  change F163*T163 = factFrom 1 0 (100+63)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_163 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 163) : factorial 163/Q+1 ≠ y^2 := by
  rw [T_eq_163] at hd
  exact exclude exps163 certs163 fact_163_checked (by decide +kernel) (by decide +kernel)
    sBound163 matches163 check163 hQ hd
#print axioms exclude_163
private def F164 : Nat := 0x1f52a5ba3e53c721de24affbcd7164f862b29350f8c0257f8989667f727b407a9f7a342c81517558cffd17381f8452530d9dec30e77cab28a4eabf5c9ee62b771f2fc575d0994a65ab88074596375d7a4123d77fa23edf5d5f6bafc91123f3a55ce95647800000000000000000000000000000000000000
private def T164 : Nat := 4410944
private def S164 : Nat := 2100
private def exps164 : List (Nat × Nat) := [(2, 6), (41, 3)]
private def certs164 : List (Nat × Gap) := [(1,⟨rootFrom (F164*1) (3004695381 <<< 445) 16, 1073, 1727, 484, 779⟩), (41,⟨rootFrom (F164*41) (2404929728 <<< 448) 16, 164, 481, 641, 1880⟩), (2,⟨rootFrom (F164*2) (4249280959 <<< 445) 16, 1038, 1751, 725, 1223⟩), (82,⟨rootFrom (F164*82) (3401084237 <<< 448) 16, 199, 1801, 219, 1982⟩)]
private theorem check164 : (certs164.all fun (r,w) => w.check (F164*r) S164) = true := by decide +kernel
private theorem sBound164 : T164 < (S164+1)^2 := by decide +kernel
private theorem matches164 : (certs164.map Prod.fst) = cores (exps164.map Prod.fst) := by decide +kernel
private theorem T_eq_164 : divProd 164 = T164 := by decide +kernel
private theorem fact_164_checked : F164*T164 = factorial 164 := by
  change F164*T164 = factFrom 1 0 (100+64)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_164 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 164) : factorial 164/Q+1 ≠ y^2 := by
  rw [T_eq_164] at hd
  exact exclude exps164 certs164 fact_164_checked (by decide +kernel) (by decide +kernel)
    sBound164 matches164 check164 hQ hd
#print axioms exclude_164
private def F165 : Nat := 0x1ec1bc5015129c1a35d69576e800383a64398008b610333cbe9ecd8db03ba091b798de55fc3379918638bad2c6ebfd85b3c7be6309c427e5c4163e361cdc2a2d79a2b691b288850e2755c52a3f21fe1a5a87c3c54b398614c113ac9b3edbbf73a6a67860000000000000000000000000000000000000000
private def T165 : Nat := 741200625
private def S165 : Nat := 27225
private def exps165 : List (Nat × Nat) := [(3, 4), (5, 4), (11, 4)]
private def certs165 : List (Nat × Gap) := [(1,⟨rootFrom (F165*1) (2977421397 <<< 445) 16, 2975, 7506, 8621, 21751⟩), (11,⟨rootFrom (F165*11) (2468747405 <<< 447) 16, 3817, 14118, 3661, 13541⟩), (5,⟨rootFrom (F165*5) (3328858321 <<< 446) 16, 1845, 20983, 952, 10827⟩), (55,⟨rootFrom (F165*55) (2760143508 <<< 448) 16, 18215, 26222, 10833, 15595⟩), (3,⟨rootFrom (F165*3) (2578522568 <<< 446) 16, 311, 901, 9087, 26326⟩), (33,⟨rootFrom (F165*33) (4275995936 <<< 447) 16, 13785, 26882, 12683, 24733⟩), (15,⟨rootFrom (F165*15) (2882875872 <<< 447) 16, 639, 2177, 7523, 25630⟩), (165,⟨rootFrom (F165*165) (2390354396 <<< 449) 16, 2914, 4187, 16415, 23586⟩)]
private theorem check165 : (certs165.all fun (r,w) => w.check (F165*r) S165) = true := by decide +kernel
private theorem sBound165 : T165 < (S165+1)^2 := by decide +kernel
private theorem matches165 : (certs165.map Prod.fst) = cores (exps165.map Prod.fst) := by decide +kernel
private theorem T_eq_165 : divProd 165 = T165 := by decide +kernel
private theorem fact_165_checked : F165*T165 = factorial 165 := by
  change F165*T165 = factFrom 1 0 (100+65)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_165 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 165) : factorial 165/Q+1 ≠ y^2 := by
  rw [T_eq_165] at hd
  exact exclude exps165 certs165 fact_165_checked (by decide +kernel) (by decide +kernel)
    sBound165 matches165 check165 hQ hd
#print axioms exclude_165
private def F166 : Nat := 0x82f812ddeeed78f7f20146e2414267c27d23fb09d461d9d811d185cd862a50f8f74090e08e131000c144d642e1c3b9f747bcd620fe41808a5c1481be1d7b3c3dc2a30affd48d8a4d4b09e2892223f8d215e3240a5081998e433c5782d0a45c6e414103dd86c10000000000000000000000000000000000000000
private def T166 : Nat := 27556
private def S166 : Nat := 166
private def exps166 : List (Nat × Nat) := [(2, 2), (83, 2)]
private def certs166 : List (Nat × Gap) := [(1,⟨rootFrom (F166*1) (3072021121 <<< 456) 16, 10, 81, 11, 89⟩), (83,⟨rootFrom (F166*83) (3498430547 <<< 459) 16, 39, 44, 125, 141⟩), (2,⟨rootFrom (F166*2) (2172246967 <<< 457) 16, 107, 142, 52, 69⟩), (166,⟨rootFrom (F166*166) (2473763963 <<< 460) 16, 92, 149, 21, 34⟩)]
private theorem check166 : (certs166.all fun (r,w) => w.check (F166*r) S166) = true := by decide +kernel
private theorem sBound166 : T166 < (S166+1)^2 := by decide +kernel
private theorem matches166 : (certs166.map Prod.fst) = cores (exps166.map Prod.fst) := by decide +kernel
private theorem T_eq_166 : divProd 166 = T166 := by decide +kernel
private theorem fact_166_checked : F166*T166 = factorial 166 := by
  change F166*T166 = factFrom 1 0 (100+66)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_166 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 166) : factorial 166/Q+1 ≠ y^2 := by
  rw [T_eq_166] at hd
  exact exclude exps166 certs166 fact_166_checked (by decide +kernel) (by decide +kernel)
    sBound166 matches166 check166 hQ hd
#print axioms exclude_166
private def F167 : Nat := 0x371196ced90a51b120fd9171fa388fe8c2e634f9ee10f4bcddddfd269ebda2f3eed661eaab3cfbe6914395a73735701d7d65e278f76842b02d1f8f5d941d652067ead60bf9bb537ae7e13404711ee80b35bbf5936641be34d53d4b3bbd025bed4be7fa44113cfea40000000000000000000000000000000000000000
private def T167 : Nat := 167
private def S167 : Nat := 12
private def exps167 : List (Nat × Nat) := [(167, 1)]
private def certs167 : List (Nat × Gap) := [(1,⟨rootFrom (F167*1) (3984027391 <<< 463) 16, 1, 2, 6, 11⟩), (167,⟨rootFrom (F167*167) (3217811271 <<< 467) 16, 1, 8, 1, 7⟩)]
private theorem check167 : (certs167.all fun (r,w) => w.check (F167*r) S167) = true := by decide +kernel
private theorem sBound167 : T167 < (S167+1)^2 := by decide +kernel
private theorem matches167 : (certs167.map Prod.fst) = cores (exps167.map Prod.fst) := by decide +kernel
private theorem T_eq_167 : divProd 167 = T167 := by decide +kernel
private theorem fact_167_checked : F167*T167 = factorial 167 := by
  change F167*T167 = factFrom 1 0 (100+67)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_167 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 167) : factorial 167/Q+1 ≠ y^2 := by
  rw [T_eq_167] at hd
  exact exclude exps167 certs167 fact_167_checked (by decide +kernel) (by decide +kernel)
    sBound167 matches167 check167 hQ hd
#print axioms exclude_167
private def F168 : Nat := 0x2ad5309b54180d1051ca12ea4e4a6ab134a12621475358c7c57dcc36bbe606cdde9c8cfb32ca794d4a86eab618c51de71f077a8eb11a6e866dfd3b347cf75f671249253ef2ecb10ea41c7f74c3d53a417bf9fb473f709839c6c3191ea3d8e5575bf26a781600000000000000000000000000000000000
private def T168 : Nat := 634562281237118976
private def S168 : Nat := 796594176
private def exps168 : List (Nat × Nat) := [(2, 24), (3, 8), (7, 8)]
private def certs168 : List (Nat × Gap) := [(1,⟨rootFrom (F168*1) (3513645722 <<< 441) 16, 409584834, 627886837, 181606825, 278400286⟩), (7,⟨rootFrom (F168*7) (2324058194 <<< 443) 16, 154878287, 679023580, 63686408, 279216497⟩), (3,⟨rootFrom (F168*3) (3042906455 <<< 442) 16, 169902311, 499353254, 215000597, 631899867⟩), (21,⟨rootFrom (F168*21) (4025386871 <<< 443) 16, 38088293, 447324237, 57841462, 679313401⟩), (2,⟨rootFrom (F168*2) (2484522717 <<< 442) 16, 97465190, 609969793, 48721437, 304915066⟩), (14,⟨rootFrom (F168*14) (3286714617 <<< 443) 16, 561501457, 570051739, 478614689, 485902810⟩), (6,⟨rootFrom (F168*6) (2151659789 <<< 443) 16, 43450317, 294100514, 102867659, 696276425⟩), (42,⟨rootFrom (F168*42) (2846378354 <<< 444) 16, 77313990, 81103171, 741621151, 777968218⟩)]
private theorem check168 : (certs168.all fun (r,w) => w.check (F168*r) S168) = true := by decide +kernel
private theorem sBound168 : T168 < (S168+1)^2 := by decide +kernel
private theorem matches168 : (certs168.map Prod.fst) = cores (exps168.map Prod.fst) := by decide +kernel
private theorem T_eq_168 : divProd 168 = T168 := by decide +kernel
private theorem fact_168_checked : F168*T168 = factorial 168 := by
  change F168*T168 = factFrom 1 0 (100+68)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_168 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 168) : factorial 168/Q+1 ≠ y^2 := by
  rw [T_eq_168] at hd
  exact exclude exps168 certs168 fact_168_checked (by decide +kernel) (by decide +kernel)
    sBound168 matches168 check168 hQ hd
#print axioms exclude_168
theorem band_159_169 {n Q y : Nat} (lo : 159 ≤ n) (hi : n < 169) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn159 : n=159
  · subst n; exact exclude_159 hQ hd
  by_cases hn160 : n=160
  · subst n; exact exclude_160 hQ hd
  by_cases hn161 : n=161
  · subst n; exact exclude_161 hQ hd
  by_cases hn162 : n=162
  · subst n; exact exclude_162 hQ hd
  by_cases hn163 : n=163
  · subst n; exact exclude_163 hQ hd
  by_cases hn164 : n=164
  · subst n; exact exclude_164 hQ hd
  by_cases hn165 : n=165
  · subst n; exact exclude_165 hQ hd
  by_cases hn166 : n=166
  · subst n; exact exclude_166 hQ hd
  by_cases hn167 : n=167
  · subst n; exact exclude_167 hQ hd
  by_cases hn168 : n=168
  · subst n; exact exclude_168 hQ hd
  omega
end KihelFarey
