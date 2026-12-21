module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F139 : Nat := 0x6cc90eb1361a539baaac4df23f35955966b6b83c2d12fb06dc0494c27ebc93075691e37156c4c7a2d5921b75d41e90eef9fbb4883dfaa75dcdcf2969c5082c6d5337622892560599f8e0ab05fac4913d5a28000000000000000000000000000000000
private def T139 : Nat := 139
private def S139 : Nat := 11
private def exps139 : List (Nat × Nat) := [(139, 1)]
private def certs139 : List (Nat × Gap) := [(1,⟨rootFrom (F139*1) (2799787989 <<< 362) 16, 1, 5, 2, 9⟩), (139,⟨rootFrom (F139*139) (4126126696 <<< 365) 16, 2, 5, 3, 7⟩)]
private theorem check139 : (certs139.all fun (r,w) => w.check (F139*r) S139) = true := by decide +kernel
private theorem sBound139 : T139 < (S139+1)^2 := by decide +kernel
private theorem matches139 : (certs139.map Prod.fst) = cores (exps139.map Prod.fst) := by decide +kernel
private theorem T_eq_139 : divProd 139 = T139 := by decide +kernel
private theorem fact_139_checked : F139*T139 = factorial 139 := by
  change F139*T139 = factFrom 1 0 (100+39)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_139 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 139) : factorial 139/Q+1 ≠ y^2 := by
  rw [T_eq_139] at hd
  exact exclude exps139 certs139 fact_139_checked (by decide +kernel) (by decide +kernel)
    sBound139 matches139 check139 hQ hd
#print axioms exclude_139
private def F140 : Nat := 0x4b78cb9cbc96a504fd642dad117cdd350eaa1b5cde8f23fa75c670fbec87d7a4d9bd94d71e627ca2adf43d93a199bffd99f2cd402418c273c57ed9d053fc2c0fbb3dae25af2a2e01e77df473d9eb01a0000000000000000000000000000000
private def T140 : Nat := 7529536000000
private def S140 : Nat := 2744000
private def exps140 : List (Nat × Nat) := [(2, 12), (5, 6), (7, 6)]
private def certs140 : List (Nat × Gap) := [(1,⟨rootFrom (F140*1) (2332020675 <<< 348) 16, 494090, 1186551, 650451, 1562050⟩), (7,⟨rootFrom (F140*7) (3084973378 <<< 349) 16, 2077262, 2440143, 1509371, 1773046⟩), (5,⟨rootFrom (F140*5) (2607278377 <<< 349) 16, 890244, 1976615, 369035, 819371⟩), (35,⟨rootFrom (F140*35) (3449105091 <<< 350) 16, 1187449, 1220310, 2419164, 2486111⟩), (2,⟨rootFrom (F140*2) (3297975265 <<< 348) 16, 1429123, 2185790, 469801, 718543⟩), (14,⟨rootFrom (F140*14) (2181405596 <<< 350) 16, 605788, 2657595, 31643, 138818⟩), (10,⟨rootFrom (F140*10) (3687248441 <<< 349) 16, 365975, 392168, 2422382, 2595753⟩), (70,⟨rootFrom (F140*70) (2438885599 <<< 351) 16, 87948, 492241, 446965, 2501643⟩)]
private theorem check140 : (certs140.all fun (r,w) => w.check (F140*r) S140) = true := by decide +kernel
private theorem sBound140 : T140 < (S140+1)^2 := by decide +kernel
private theorem matches140 : (certs140.map Prod.fst) = cores (exps140.map Prod.fst) := by decide +kernel
private theorem T_eq_140 : divProd 140 = T140 := by decide +kernel
private theorem fact_140_checked : F140*T140 = factorial 140 := by
  change F140*T140 = factFrom 1 0 (100+40)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_140 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 140) : factorial 140/Q+1 ≠ y^2 := by
  rw [T_eq_140] at hd
  exact exclude exps140 certs140 fact_140_checked (by decide +kernel) (by decide +kernel)
    sBound140 matches140 check140 hQ hd
#print axioms exclude_140
private def F141 : Nat := 0x3aa5ecf12ee5f75817c9345935a6d85fffcce3f2d331a313e5899e6229260f9b30af808c2ab8c8562b7af0732057dac9ea1e31fb0a09c52e3b202ab9471312bb478ef6eee4e813fc00876ba266a7888399d320000000000000000000000000000000000
private def T141 : Nat := 19881
private def S141 : Nat := 141
private def exps141 : List (Nat × Nat) := [(3, 2), (47, 2)]
private def certs141 : List (Nat × Gap) := [(1,⟨rootFrom (F141*1) (4111469006 <<< 365) 16, 72, 127, 55, 97⟩), (47,⟨rootFrom (F141*47) (3523351426 <<< 368) 16, 1, 13, 10, 129⟩), (3,⟨rootFrom (F141*3) (3560636606 <<< 366) 16, 1, 8, 17, 135⟩), (141,⟨rootFrom (F141*141) (3051311841 <<< 369) 16, 5, 48, 12, 115⟩)]
private theorem check141 : (certs141.all fun (r,w) => w.check (F141*r) S141) = true := by decide +kernel
private theorem sBound141 : T141 < (S141+1)^2 := by decide +kernel
private theorem matches141 : (certs141.map Prod.fst) = cores (exps141.map Prod.fst) := by decide +kernel
private theorem T_eq_141 : divProd 141 = T141 := by decide +kernel
private theorem fact_141_checked : F141*T141 = factorial 141 := by
  change F141*T141 = factFrom 1 0 (100+41)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_141 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 141) : factorial 141/Q+1 ≠ y^2 := by
  rw [T_eq_141] at hd
  exact exclude exps141 certs141 fact_141_checked (by decide +kernel) (by decide +kernel)
    sBound141 matches141 check141 hQ hd
#print axioms exclude_141
private def F142 : Nat := 0x2013274f417ca0d45717d5c3689dee60d71a21eee83fbb2a9ef6d9380955d6360cc9c90e75df28198c8dd934ef49834133c3da14bcd5c0771f31f388e4662476700edb50e42951856417953983c2fd9519801770000000000000000000000000000000000
private def T142 : Nat := 20164
private def S142 : Nat := 142
private def exps142 : List (Nat × Nat) := [(2, 2), (71, 2)]
private def certs142 : List (Nat × Gap) := [(1,⟨rootFrom (F142*1) (3040548803 <<< 369) 16, 3, 86, 2, 57⟩), (71,⟨rootFrom (F142*71) (3202514951 <<< 372) 16, 110, 139, 19, 24⟩), (2,⟨rootFrom (F142*2) (2149992677 <<< 370) 16, 85, 142, 3, 5⟩), (142,⟨rootFrom (F142*142) (2264520039 <<< 373) 16, 15, 16, 121, 129⟩)]
private theorem check142 : (certs142.all fun (r,w) => w.check (F142*r) S142) = true := by decide +kernel
private theorem sBound142 : T142 < (S142+1)^2 := by decide +kernel
private theorem matches142 : (certs142.map Prod.fst) = cores (exps142.map Prod.fst) := by decide +kernel
private theorem T_eq_142 : divProd 142 = T142 := by decide +kernel
private theorem fact_142_checked : F142*T142 = factorial 142 := by
  change F142*T142 = factFrom 1 0 (100+42)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_142 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 142) : factorial 142/Q+1 ≠ y^2 := by
  rw [T_eq_142] at hd
  exact exclude exps142 certs142 fact_142_checked (by decide +kernel) (by decide +kernel)
    sBound142 matches142 check142 hQ hd
#print axioms exclude_142
private def F143 : Nat := 0x11aac61257104f85f73e8e1b36932f864a9eb3a44a9c2aa535d319615ad9275c2617c2b00c81527a9aa62ff271904bae4aa375126a5c8fbeed92fb6d7fd16f8d6eac6f58b9329e6290559ae4be1600fd743a463240000000000000000000000000000000000
private def T143 : Nat := 20449
private def S143 : Nat := 143
private def exps143 : List (Nat × Nat) := [(11, 2), (13, 2)]
private def certs143 : List (Nat × Gap) := [(1,⟨rootFrom (F143*1) (2256588245 <<< 373) 16, 76, 97, 105, 134⟩), (13,⟨rootFrom (F143*13) (4068122313 <<< 374) 16, 4, 71, 7, 124⟩), (11,⟨rootFrom (F143*11) (3742128258 <<< 374) 16, 6, 7, 121, 141⟩), (143,⟨rootFrom (F143*143) (3373108828 <<< 376) 16, 80, 83, 107, 111⟩)]
private theorem check143 : (certs143.all fun (r,w) => w.check (F143*r) S143) = true := by decide +kernel
private theorem sBound143 : T143 < (S143+1)^2 := by decide +kernel
private theorem matches143 : (certs143.map Prod.fst) = cores (exps143.map Prod.fst) := by decide +kernel
private theorem T_eq_143 : divProd 143 = T143 := by decide +kernel
private theorem fact_143_checked : F143*T143 = factorial 143 := by
  change F143*T143 = factFrom 1 0 (100+43)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_143 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 143) : factorial 143/Q+1 ≠ y^2 := by
  rw [T_eq_143] at hd
  exact exclude exps143 certs143 fact_143_checked (by decide +kernel) (by decide +kernel)
    sBound143 matches143 check143 hQ hd
#print axioms exclude_143
private def F144 : Nat := 0xe809eeee330e3debfbed5d23b2196b806a890f4f2455f3b551160fe0ba33a87f1449ec6207ed15f2f5fe0e0969993fd76f067b401c617e5ce25cd9bf96e0937e438a56d32fdfcf5db952c60f9ab9a9250bad130000000000000000000000000000
private def T144 : Nat := 15407021574586368
private def S144 : Nat := 124125023
private def exps144 : List (Nat × Nat) := [(2, 30), (3, 15)]
private def certs144 : List (Nat × Gap) := [(1,⟨rootFrom (F144*1) (4089028956 <<< 356) 16, 4328708, 32609439, 14272747, 107520829⟩), (3,⟨rootFrom (F144*3) (3541202953 <<< 357) 16, 42962431, 87858313, 33325048, 68149833⟩), (2,⟨rootFrom (F144*2) (2891380103 <<< 357) 16, 33116264, 56009283, 40859395, 69105181⟩), (6,⟨rootFrom (F144*6) (2504008622 <<< 358) 16, 5061499, 6933501, 86309846, 118231655⟩)]
private theorem check144 : (certs144.all fun (r,w) => w.check (F144*r) S144) = true := by decide +kernel
private theorem sBound144 : T144 < (S144+1)^2 := by decide +kernel
private theorem matches144 : (certs144.map Prod.fst) = cores (exps144.map Prod.fst) := by decide +kernel
private theorem T_eq_144 : divProd 144 = T144 := by decide +kernel
private theorem fact_144_checked : F144*T144 = factorial 144 := by
  change F144*T144 = factFrom 1 0 (100+44)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_144 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 144) : factorial 144/Q+1 ≠ y^2 := by
  rw [T_eq_144] at hd
  exact exclude exps144 certs144 fact_144_checked (by decide +kernel) (by decide +kernel)
    sBound144 matches144 check144 hQ hd
#print axioms exclude_144
private def F145 : Nat := 0x5797eabe2bec8eccfee498b70500d99b309294cd4f1340dec48d5711eb893ddb67a6820e0ce5ad134e449ae4d7b26e822505f7633a63988dd07ff1caf2249c3a9f206894a0f81aff494e7fb88c0bde1bd345412d98400000000000000000000000000000000000
private def T145 : Nat := 21025
private def S145 : Nat := 145
private def exps145 : List (Nat × Nat) := [(5, 2), (29, 2)]
private def certs145 : List (Nat × Gap) := [(1,⟨rootFrom (F145*1) (2512323926 <<< 380) 16, 23, 101, 18, 79⟩), (29,⟨rootFrom (F145*29) (3382319597 <<< 382) 16, 33, 59, 80, 143⟩), (5,⟨rootFrom (F145*5) (2808863540 <<< 381) 16, 92, 121, 73, 96⟩), (145,⟨rootFrom (F145*145) (3781548270 <<< 383) 16, 10, 19, 69, 131⟩)]
private theorem check145 : (certs145.all fun (r,w) => w.check (F145*r) S145) = true := by decide +kernel
private theorem sBound145 : T145 < (S145+1)^2 := by decide +kernel
private theorem matches145 : (certs145.map Prod.fst) = cores (exps145.map Prod.fst) := by decide +kernel
private theorem T_eq_145 : divProd 145 = T145 := by decide +kernel
private theorem fact_145_checked : F145*T145 = factorial 145 := by
  change F145*T145 = factFrom 1 0 (100+45)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_145 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 145) : factorial 145/Q+1 ≠ y^2 := by
  rw [T_eq_145] at hd
  exact exclude exps145 certs145 fact_145_checked (by decide +kernel) (by decide +kernel)
    sBound145 matches145 check145 hQ hd
#print axioms exclude_145
private def F146 : Nat := 0x31460da19ed4ed1faf775f5bb87394b5ef741986ea992e0bc751ba0df6cdb73dcfc057e2a83a447658a6b0254aad84347bda9f9478194ca1791a0ded04c60859470f97fae534fd98fd2ce07d8122d015feb394b2dc4f200000000000000000000000000000000000
private def T146 : Nat := 21316
private def S146 : Nat := 146
private def exps146 : List (Nat × Nat) := [(2, 2), (73, 2)]
private def certs146 : List (Nat × Gap) := [(1,⟨rootFrom (F146*1) (3768575511 <<< 383) 16, 14, 113, 15, 121⟩), (73,⟨rootFrom (F146*73) (4024840410 <<< 386) 16, 35, 59, 54, 91⟩), (2,⟨rootFrom (F146*2) (2664785299 <<< 384) 16, 104, 145, 33, 46⟩), (146,⟨rootFrom (F146*146) (2845991947 <<< 387) 16, 3, 82, 4, 109⟩)]
private theorem check146 : (certs146.all fun (r,w) => w.check (F146*r) S146) = true := by decide +kernel
private theorem sBound146 : T146 < (S146+1)^2 := by decide +kernel
private theorem matches146 : (certs146.map Prod.fst) = cores (exps146.map Prod.fst) := by decide +kernel
private theorem T_eq_146 : divProd 146 = T146 := by decide +kernel
private theorem fact_146_checked : F146*T146 = factorial 146 := by
  change F146*T146 = factFrom 1 0 (100+46)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_146 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 146) : factorial 146/Q+1 ≠ y^2 := by
  rw [T_eq_146] at hd
  exact exclude exps146 certs146 fact_146_checked (by decide +kernel) (by decide +kernel)
    sBound146 matches146 check146 hQ hd
#print axioms exclude_146
private def F147 : Nat := 0x309b0468450eeeabc8adb7fec81fa76a1fcccf9375153391f9896cb1e0d269e87520046dc239a4aab75688d18fbd5f556de3af024467c3115e91c1fce3e79c61978b809b530c31a96e692f6d505d56a42aee895eeab0800000000000000000000000000000000000
private def T147 : Nat := 3176523
private def S147 : Nat := 1782
private def exps147 : List (Nat × Nat) := [(3, 3), (7, 6)]
private def certs147 : List (Nat × Gap) := [(1,⟨rootFrom (F147*1) (3742938943 <<< 383) 16, 688, 1683, 251, 614⟩), (7,⟨rootFrom (F147*7) (2475721404 <<< 385) 16, 129, 224, 1013, 1759⟩), (3,⟨rootFrom (F147*3) (3241480209 <<< 384) 16, 16, 505, 41, 1294⟩), (21,⟨rootFrom (F147*21) (4288075256 <<< 385) 16, 1181, 1376, 751, 875⟩)]
private theorem check147 : (certs147.all fun (r,w) => w.check (F147*r) S147) = true := by decide +kernel
private theorem sBound147 : T147 < (S147+1)^2 := by decide +kernel
private theorem matches147 : (certs147.map Prod.fst) = cores (exps147.map Prod.fst) := by decide +kernel
private theorem T_eq_147 : divProd 147 = T147 := by decide +kernel
private theorem fact_147_checked : F147*T147 = factorial 147 := by
  change F147*T147 = factFrom 1 0 (100+47)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_147 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 147) : factorial 147/Q+1 ≠ y^2 := by
  rw [T_eq_147] at hd
  exact exclude exps147 certs147 fact_147_checked (by decide +kernel) (by decide +kernel)
    sBound147 matches147 check147 hQ hd
#print axioms exclude_147
private def F148 : Nat := 0x1b88c926cdabc1dd1a36e16fc0bda630afcb56ee17f8b1c00fec9013a3a25a72712e36af82d41396c9422c4ae2513f67f742b259e0b1140584464ddf9d95b30e451dd632926781e98b74788fbec96d252e98cd6502c7d3180000000000000000000000000000000000
private def T148 : Nat := 3241792
private def S148 : Nat := 1800
private def exps148 : List (Nat × Nat) := [(2, 6), (37, 3)]
private def certs148 : List (Nat × Gap) := [(1,⟨rootFrom (F148*1) (2817131026 <<< 387) 16, 743, 1417, 603, 1150⟩), (37,⟨rootFrom (F148*37) (4283984762 <<< 389) 16, 1703, 1708, 1022, 1025⟩), (2,⟨rootFrom (F148*2) (3984024904 <<< 387) 16, 183, 1688, 125, 1153⟩), (74,⟨rootFrom (F148*74) (3029234676 <<< 390) 16, 239, 457, 808, 1545⟩)]
private theorem check148 : (certs148.all fun (r,w) => w.check (F148*r) S148) = true := by decide +kernel
private theorem sBound148 : T148 < (S148+1)^2 := by decide +kernel
private theorem matches148 : (certs148.map Prod.fst) = cores (exps148.map Prod.fst) := by decide +kernel
private theorem T_eq_148 : divProd 148 = T148 := by decide +kernel
private theorem fact_148_checked : F148*T148 = factorial 148 := by
  change F148*T148 = factFrom 1 0 (100+48)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_148 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 148) : factorial 148/Q+1 ≠ y^2 := by
  rw [T_eq_148] at hd
  exact exclude exps148 certs148 fact_148_checked (by decide +kernel) (by decide +kernel)
    sBound148 matches148 check148 hQ hd
#print axioms exclude_148
theorem band_139_149 {n Q y : Nat} (lo : 139 ≤ n) (hi : n < 149) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn139 : n=139
  · subst n; exact exclude_139 hQ hd
  by_cases hn140 : n=140
  · subst n; exact exclude_140 hQ hd
  by_cases hn141 : n=141
  · subst n; exact exclude_141 hQ hd
  by_cases hn142 : n=142
  · subst n; exact exclude_142 hQ hd
  by_cases hn143 : n=143
  · subst n; exact exclude_143 hQ hd
  by_cases hn144 : n=144
  · subst n; exact exclude_144 hQ hd
  by_cases hn145 : n=145
  · subst n; exact exclude_145 hQ hd
  by_cases hn146 : n=146
  · subst n; exact exclude_146 hQ hd
  by_cases hn147 : n=147
  · subst n; exact exclude_147 hQ hd
  by_cases hn148 : n=148
  · subst n; exact exclude_148 hQ hd
  omega
end KihelFarey
