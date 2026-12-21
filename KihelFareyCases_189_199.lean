module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F189 : Nat := 0xaf374f2b79259084918e5e76aa20da6368b19555eef358b1ebad0e035ca42b6bf984c8d45eea1b009fbc08d315460d45ad7c284401531b544558cb7aaef4bfb58f3aec99b91283a3a4f8c72d58258a09e88bee0402c3067bda549a544a03f53e687c3096af8150d5cc2a7fd5539b99c6e664ddcc903868000000000000000000000000000000000000000000000
private def T189 : Nat := 1275989841
private def S189 : Nat := 35721
private def exps189 : List (Nat × Nat) := [(3, 12), (7, 4)]
private def certs189 : List (Nat × Gap) := [(1,⟨rootFrom (F189*1) (3553258664 <<< 534) 16, 19959, 28766, 6026, 8685⟩), (7,⟨rootFrom (F189*7) (2350259692 <<< 536) 16, 19277, 22371, 11869, 13774⟩), (3,⟨rootFrom (F189*3) (3077212269 <<< 535) 16, 27363, 33596, 16805, 20633⟩), (21,⟨rootFrom (F189*21) (4070769198 <<< 536) 16, 24307, 24689, 14826, 15059⟩)]
private theorem check189 : (certs189.all fun (r,w) => w.check (F189*r) S189) = true := by decide +kernel
private theorem sBound189 : T189 < (S189+1)^2 := by decide +kernel
private theorem matches189 : (certs189.map Prod.fst) = cores (exps189.map Prod.fst) := by decide +kernel
private theorem T_eq_189 : divProd 189 = T189 := by decide +kernel
private theorem fact_189_checked : F189*T189 = factorial 189 := by
  change F189*T189 = factFrom 1 0 (100+89)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_189 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 189) : factorial 189/Q+1 ≠ y^2 := by
  rw [T_eq_189] at hd
  exact exclude exps189 certs189 fact_189_checked (by decide +kernel) (by decide +kernel)
    sBound189 matches189 check189 hQ hd
#print axioms exclude_189
private def F190 : Nat := 0x7f53b30aac623bef7ef98d9b5745454680d016dc9a3cb9ff20af22c9cca19b3fcf40c0f9934f55ad1ec5801962bf52ade5070fe0bad1a1ba0f8d036978f9305af2b1d757fc506ac395751510f006b05230bade1e036a86e6a405a47dc145bd9c8b6918c418236865632b4ad7095e26a39a650733dd4aa943000000000000000000000000000000000000000000000
private def T190 : Nat := 1303210000
private def S190 : Nat := 36100
private def exps190 : List (Nat × Nat) := [(2, 4), (5, 4), (19, 4)]
private def certs190 : List (Nat × Gap) := [(1,⟨rootFrom (F190*1) (3029005402 <<< 538) 16, 1421, 33648, 1287, 30475⟩), (19,⟨rootFrom (F190*19) (3300782112 <<< 540) 16, 16208, 23591, 15927, 23182⟩), (5,⟨rootFrom (F190*5) (3386530992 <<< 539) 16, 1922, 5295, 11785, 32467⟩), (95,⟨rootFrom (F190*95) (3690386591 <<< 541) 16, 14740, 28669, 10069, 19584⟩), (2,⟨rootFrom (F190*2) (4283660520 <<< 538) 16, 32795, 34578, 2152, 2269⟩), (38,⟨rootFrom (F190*38) (2334005415 <<< 541) 16, 13353, 21785, 14783, 24118⟩), (10,⟨rootFrom (F190*10) (2394639029 <<< 540) 16, 17697, 31066, 8182, 14363⟩), (190,⟨rootFrom (F190*190) (2609497384 <<< 542) 16, 767, 31293, 254, 10363⟩)]
private theorem check190 : (certs190.all fun (r,w) => w.check (F190*r) S190) = true := by decide +kernel
private theorem sBound190 : T190 < (S190+1)^2 := by decide +kernel
private theorem matches190 : (certs190.map Prod.fst) = cores (exps190.map Prod.fst) := by decide +kernel
private theorem T_eq_190 : divProd 190 = T190 := by decide +kernel
private theorem fact_190_checked : F190*T190 = factorial 190 := by
  change F190*T190 = factFrom 1 0 (100+90)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_190 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 190) : factorial 190/Q+1 ≠ y^2 := by
  rw [T_eq_190] at hd
  exact exclude exps190 certs190 fact_190_checked (by decide +kernel) (by decide +kernel)
    sBound190 matches190 check190 hQ hd
#print axioms exclude_190
private def F191 : Nat := 0x26a26c2c2a07911c3886e8c9bc59c4cf9ddc9c3c63c38b6dbd99090a66000ca68ca128fcbc68dcd36802e2515c3d98dd12f2b57581f3974018379e4449dcc3add3ad783b67f2e6756a8658663c846a1f983f8c0617396cd406a8ab56874af489a21c44e420682c63eff7c0640a3eaf7e27949a6328d98581b2b4cc30000000000000000000000000000000000000000000000
private def T191 : Nat := 191
private def S191 : Nat := 13
private def exps191 : List (Nat × Nat) := [(191, 1)]
private def certs191 : List (Nat × Gap) := [(1,⟨rootFrom (F191*1) (3337008515 <<< 553) 16, 6, 11, 5, 9⟩), (191,⟨rootFrom (F191*191) (2882398452 <<< 557) 16, 7, 9, 4, 5⟩)]
private theorem check191 : (certs191.all fun (r,w) => w.check (F191*r) S191) = true := by decide +kernel
private theorem sBound191 : T191 < (S191+1)^2 := by decide +kernel
private theorem matches191 : (certs191.map Prod.fst) = cores (exps191.map Prod.fst) := by decide +kernel
private theorem T_eq_191 : divProd 191 = T191 := by decide +kernel
private theorem fact_191_checked : F191*T191 = factorial 191 := by
  change F191*T191 = factFrom 1 0 (100+91)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_191 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 191) : factorial 191/Q+1 ≠ y^2 := by
  rw [T_eq_191] at hd
  exact exclude exps191 certs191 fact_191_checked (by decide +kernel) (by decide +kernel)
    sBound191 matches191 check191 hQ hd
#print axioms exclude_191
private def F192 : Nat := 0xa1f515e185b2dbeb3dbb570e79a812c365a757d08ee679a78426ee103323acc786c3e5c342c548bab3ab2b13bfc792b86318b3273de8c69a350f1479ec3d95eb4d38d109e38441b406e592e19b0367e45094666077d4fc8953bfe8980818dad5dbe5d32fd9ac457fd344504ca257e6587bc87f790d91f77aa6e9450000000000000000000000000000000000000
private def T192 : Nat := 9618527719784448
private def S192 : Nat := 98074093
private def exps192 : List (Nat × Nat) := [(2, 42), (3, 7)]
private def certs192 : List (Nat × Gap) := [(1,⟨rootFrom (F192*1) (3416175943 <<< 534) 16, 30836556, 35461967, 71746103, 82507850⟩), (3,⟨rootFrom (F192*3) (2958495150 <<< 535) 16, 52886371, 54054323, 57751619, 59027016⟩), (2,⟨rootFrom (F192*2) (2415601175 <<< 535) 16, 36409319, 73962757, 32551160, 66125201⟩), (6,⟨rootFrom (F192*6) (4183943965 <<< 535) 16, 28903940, 87439269, 20244229, 61242190⟩)]
private theorem check192 : (certs192.all fun (r,w) => w.check (F192*r) S192) = true := by decide +kernel
private theorem sBound192 : T192 < (S192+1)^2 := by decide +kernel
private theorem matches192 : (certs192.map Prod.fst) = cores (exps192.map Prod.fst) := by decide +kernel
private theorem T_eq_192 : divProd 192 = T192 := by decide +kernel
private theorem fact_192_checked : F192*T192 = factorial 192 := by
  change F192*T192 = factFrom 1 0 (100+92)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_192 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 192) : factorial 192/Q+1 ≠ y^2 := by
  rw [T_eq_192] at hd
  exact exclude exps192 certs192 fact_192_checked (by decide +kernel) (by decide +kernel)
    sBound192 matches192 check192 hQ hd
#print axioms exclude_192
private def F193 : Nat := 0x159e6307b684bbf30aa17dc2e2a53b612d15b26ccad32bc52857e24f1193871432312e2f6c6dad914bf39d2406dd77c9b4da500a00f78e629d8d1f4fb654c87f04b2d1873deaab7533dbacf7355d18622df18f1a687ee225a4b9e1e02b34b15603f6518ca7224ad6ec076267fabb93b357a5e763fc9bb7f4d33fab41dc00000000000000000000000000000000000000000000000
private def T193 : Nat := 193
private def S193 : Nat := 13
private def exps193 : List (Nat × Nat) := [(193, 1)]
private def certs193 : List (Nat × Gap) := [(1,⟨rootFrom (F193*1) (2496230283 <<< 561) 16, 1, 3, 4, 11⟩), (193,⟨rootFrom (F193*193) (2167421212 <<< 565) 16, 3, 13, 1, 4⟩)]
private theorem check193 : (certs193.all fun (r,w) => w.check (F193*r) S193) = true := by decide +kernel
private theorem sBound193 : T193 < (S193+1)^2 := by decide +kernel
private theorem matches193 : (certs193.map Prod.fst) = cores (exps193.map Prod.fst) := by decide +kernel
private theorem T_eq_193 : divProd 193 = T193 := by decide +kernel
private theorem fact_193_checked : F193*T193 = factorial 193 := by
  change F193*T193 = factFrom 1 0 (100+93)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_193 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 193) : factorial 193/Q+1 ≠ y^2 := by
  rw [T_eq_193] at hd
  exact exclude exps193 certs193 fact_193_checked (by decide +kernel) (by decide +kernel)
    sBound193 matches193 check193 hQ hd
#print axioms exclude_193
private def F194 : Nat := 0x1581dbebf63ccad0cc8e2f41e17a27479a60cd3772afc5efb00d88bade059242470bfa7bb7160515d37a468eba4b2bf4368f4a5920a1d396e3ff32f19c51b4fd0b45b0c7345c43a56c5543d39ff9a57425ca0bb9f131b179e72d0c41fb7a5bf7e1a1ea3383f691b624dfc23a93d500770957316a11bd39a5b520fd822e00000000000000000000000000000000000000000000000
private def T194 : Nat := 37636
private def S194 : Nat := 194
private def exps194 : List (Nat × Nat) := [(2, 2), (97, 2)]
private def certs194 : List (Nat × Gap) := [(1,⟨rootFrom (F194*1) (2489788388 <<< 561) 16, 16, 111, 15, 104⟩), (97,⟨rootFrom (F194*97) (3065196473 <<< 564) 16, 26, 107, 35, 144⟩), (2,⟨rootFrom (F194*2) (3521092505 <<< 561) 16, 44, 185, 5, 21⟩), (194,⟨rootFrom (F194*194) (2167421212 <<< 565) 16, 48, 193, 1, 4⟩)]
private theorem check194 : (certs194.all fun (r,w) => w.check (F194*r) S194) = true := by decide +kernel
private theorem sBound194 : T194 < (S194+1)^2 := by decide +kernel
private theorem matches194 : (certs194.map Prod.fst) = cores (exps194.map Prod.fst) := by decide +kernel
private theorem T_eq_194 : divProd 194 = T194 := by decide +kernel
private theorem fact_194_checked : F194*T194 = factorial 194 := by
  change F194*T194 = factFrom 1 0 (100+94)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_194 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 194) : factorial 194/Q+1 ≠ y^2 := by
  rw [T_eq_194] at hd
  exact exclude exps194 certs194 fact_194_checked (by decide +kernel) (by decide +kernel)
    sBound194 matches194 check194 hQ hd
#print axioms exclude_194
private def F195 : Nat := 0x1bf2426706c581a6cc4c9e7ef7a274e1848aa287b97471843ceb7ec29c4764c4a1aab8bcb06519b31c361ab5666662cf9522d2bcc69f7c973139a00807fa1294abfbd5115f24cc8ce9f1a5b191aa786c2c2aebf5d71ef45dcd3dc9d8e0b41a191c9b4d0985573f1b23baa7d20ef8da1df803d0836680b428b4db75a800000000000000000000000000000000000000000000000
private def T195 : Nat := 1445900625
private def S195 : Nat := 38025
private def exps195 : List (Nat × Nat) := [(3, 4), (5, 4), (13, 4)]
private def certs195 : List (Nat × Gap) := [(1,⟨rootFrom (F195*1) (2838129662 <<< 557) 16, 5692, 36795, 715, 4622⟩), (13,⟨rootFrom (F195*13) (2558255506 <<< 559) 16, 627, 11041, 2119, 37314⟩), (5,⟨rootFrom (F195*5) (3173125426 <<< 558) 16, 3190, 17027, 5213, 27825⟩), (65,⟨rootFrom (F195*65) (2860216607 <<< 560) 16, 3922, 27755, 3049, 21577⟩), (3,⟨rootFrom (F195*3) (2457892386 <<< 558) 16, 18279, 20854, 16192, 18473⟩), (39,⟨rootFrom (F195*39) (2215514257 <<< 560) 16, 27134, 31077, 16385, 18766⟩), (15,⟨rootFrom (F195*15) (2748007229 <<< 559) 16, 3095, 20258, 4637, 30351⟩), (195,⟨rootFrom (F195*195) (2477020242 <<< 561) 16, 1758, 12713, 3827, 27675⟩)]
private theorem check195 : (certs195.all fun (r,w) => w.check (F195*r) S195) = true := by decide +kernel
private theorem sBound195 : T195 < (S195+1)^2 := by decide +kernel
private theorem matches195 : (certs195.map Prod.fst) = cores (exps195.map Prod.fst) := by decide +kernel
private theorem T_eq_195 : divProd 195 = T195 := by decide +kernel
private theorem fact_195_checked : F195*T195 = factorial 195 := by
  change F195*T195 = factFrom 1 0 (100+95)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_195 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 195) : factorial 195/Q+1 ≠ y^2 := by
  rw [T_eq_195] at hd
  exact exclude exps195 certs195 fact_195_checked (by decide +kernel) (by decide +kernel)
    sBound195 matches195 check195 hQ hd
#print axioms exclude_195
private def F196 : Nat := 0x17f5325c64f113907c1d6ee1977ad4fa7893ab70c0a17effe73c3fb6a7b338fdb39781ec72c7ece38aa7cea51707556c71fe05036654a24763e6d318b14b3b36cf5ab586fe843318c59d0e3dc5409252d611777b12e99d26ac0d86e8c230a10245b494f0fa4f6c4208eabaeb0182598d2a16d80dbd260a74c33eaf59a30000000000000000000000000000000000000000000000
private def T196 : Nat := 20661046784
private def S196 : Nat := 143739
private def exps196 : List (Nat × Nat) := [(2, 9), (7, 9)]
private def certs196 : List (Nat × Gap) := [(1,⟨rootFrom (F196*1) (2627806237 <<< 559) 16, 16221, 79505, 18056, 88499⟩), (7,⟨rootFrom (F196*7) (3476260899 <<< 560) 16, 67961, 99335, 30441, 44494⟩), (2,⟨rootFrom (F196*2) (3716279220 <<< 559) 16, 425, 124434, 439, 128533⟩), (14,⟨rootFrom (F196*14) (2458087655 <<< 561) 16, 5289, 45599, 15299, 131900⟩)]
private theorem check196 : (certs196.all fun (r,w) => w.check (F196*r) S196) = true := by decide +kernel
private theorem sBound196 : T196 < (S196+1)^2 := by decide +kernel
private theorem matches196 : (certs196.map Prod.fst) = cores (exps196.map Prod.fst) := by decide +kernel
private theorem T_eq_196 : divProd 196 = T196 := by decide +kernel
private theorem fact_196_checked : F196*T196 = factorial 196 := by
  change F196*T196 = factFrom 1 0 (100+96)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_196 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 196) : factorial 196/Q+1 ≠ y^2 := by
  rw [T_eq_196] at hd
  exact exclude exps196 certs196 fact_196_checked (by decide +kernel) (by decide +kernel)
    sBound196 matches196 check196 hQ hd
#print axioms exclude_196
private def F197 : Nat := 0x733fe52314cc2bb91ec8c383adf1569b5f385cf378dfec069f50784a17a4aa476910a7eff861022ba521602ca39d2c2694e6bc5cb78538c01a89b619abc7b71b6ee7a48dcaffd7f298c7386527ced8ce294d4cdf4ecaee25e3892dd1252c85e0259ce9be3cdcc780df6dbd4a3f9ae59c2e8add811324a3ebb61f4a571a2ef26a000000000000000000000000000000000000000000000000
private def T197 : Nat := 197
private def S197 : Nat := 14
private def exps197 : List (Nat × Nat) := [(197, 1)]
private def certs197 : List (Nat × Gap) := [(1,⟨rootFrom (F197*1) (2881771708 <<< 576) 16, 11, 13, 6, 7⟩), (197,⟨rootFrom (F197*197) (2527974587 <<< 580) 16, 3, 4, 10, 13⟩)]
private theorem check197 : (certs197.all fun (r,w) => w.check (F197*r) S197) = true := by decide +kernel
private theorem sBound197 : T197 < (S197+1)^2 := by decide +kernel
private theorem matches197 : (certs197.map Prod.fst) = cores (exps197.map Prod.fst) := by decide +kernel
private theorem T_eq_197 : divProd 197 = T197 := by decide +kernel
private theorem fact_197_checked : F197*T197 = factorial 197 := by
  change F197*T197 = factFrom 1 0 (100+97)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_197 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 197) : factorial 197/Q+1 ≠ y^2 := by
  rw [T_eq_197] at hd
  exact exclude exps197 certs197 fact_197_checked (by decide +kernel) (by decide +kernel)
    sBound197 matches197 check197 hQ hd
#print axioms exclude_197
private def F198 : Nat := 0x1406f47ce7b8882394d60579ea8509d3e3cd815ac642459456e494556fcbc50d75913bf3f2bb94a6af8c362558226107bfbdeca57faa3e2d5182749ca02f6c3bd693c6f031535e4e9f07dc73561aa075fd84d4e5d12043b950229f701325a6ea3f299a8f36bdb7ab2a01683c1f816d2d3913aeccb6b924de6d14b48d7300000000000000000000000000000000000000000000000
private def T198 : Nat := 60254729561664
private def S198 : Nat := 7762392
private def exps198 : List (Nat × Nat) := [(2, 6), (3, 12), (11, 6)]
private def certs198 : List (Nat × Gap) := [(1,⟨rootFrom (F198*1) (2402589893 <<< 561) 16, 1138350, 2862589, 2645809, 6653370⟩), (11,⟨rootFrom (F198*11) (3984244600 <<< 562) 16, 6504267, 6923410, 2774683, 2953487⟩), (3,⟨rootFrom (F198*3) (4161407764 <<< 561) 16, 760928, 3645375, 955583, 4577908⟩), (33,⟨rootFrom (F198*33) (3450457038 <<< 563) 16, 6619273, 7684554, 1929733, 2240297⟩), (2,⟨rootFrom (F198*2) (3397775211 <<< 561) 16, 1481488, 1829889, 5826241, 7196396⟩), (22,⟨rootFrom (F198*22) (2817286375 <<< 563) 16, 2270741, 2576822, 5316720, 6033379⟩), (6,⟨rootFrom (F198*6) (2942559649 <<< 562) 16, 4395772, 5492889, 2237005, 2795327⟩), (66,⟨rootFrom (F198*66) (2439841570 <<< 564) 16, 3119136, 4258915, 3941995, 5382459⟩)]
private theorem check198 : (certs198.all fun (r,w) => w.check (F198*r) S198) = true := by decide +kernel
private theorem sBound198 : T198 < (S198+1)^2 := by decide +kernel
private theorem matches198 : (certs198.map Prod.fst) = cores (exps198.map Prod.fst) := by decide +kernel
private theorem T_eq_198 : divProd 198 = T198 := by decide +kernel
private theorem fact_198_checked : F198*T198 = factorial 198 := by
  change F198*T198 = factFrom 1 0 (100+98)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_198 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 198) : factorial 198/Q+1 ≠ y^2 := by
  rw [T_eq_198] at hd
  exact exclude exps198 certs198 fact_198_checked (by decide +kernel) (by decide +kernel)
    sBound198 matches198 check198 hQ hd
#print axioms exclude_198
theorem band_189_199 {n Q y : Nat} (lo : 189 ≤ n) (hi : n < 199) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn189 : n=189
  · subst n; exact exclude_189 hQ hd
  by_cases hn190 : n=190
  · subst n; exact exclude_190 hQ hd
  by_cases hn191 : n=191
  · subst n; exact exclude_191 hQ hd
  by_cases hn192 : n=192
  · subst n; exact exclude_192 hQ hd
  by_cases hn193 : n=193
  · subst n; exact exclude_193 hQ hd
  by_cases hn194 : n=194
  · subst n; exact exclude_194 hQ hd
  by_cases hn195 : n=195
  · subst n; exact exclude_195 hQ hd
  by_cases hn196 : n=196
  · subst n; exact exclude_196 hQ hd
  by_cases hn197 : n=197
  · subst n; exact exclude_197 hQ hd
  by_cases hn198 : n=198
  · subst n; exact exclude_198 hQ hd
  omega
end KihelFarey
