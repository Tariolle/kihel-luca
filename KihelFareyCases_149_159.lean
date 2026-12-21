module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F149 : Nat := 0x55201f820b12e5d6042f736e732d526fbd3cf1bd0ff449e8fc3b285df780cb08979113e914c4909fc82ea8d7733797baf81b1f4c85fcf51a1e352a79393cf4163a06825b5148294f7bb8114ac7a2d38357d33fe02d5cafcacee000000000000000000000000000000000000
private def T149 : Nat := 149
private def S149 : Nat := 12
private def exps149 : List (Nat × Nat) := [(149, 1)]
private def certs149 : List (Nat × Gap) := [(1,⟨rootFrom (F149*1) (2476678691 <<< 398) 16, 1, 8, 1, 7⟩), (149,⟨rootFrom (F149*149) (3778964523 <<< 401) 16, 1, 4, 3, 11⟩)]
private theorem check149 : (certs149.all fun (r,w) => w.check (F149*r) S149) = true := by decide +kernel
private theorem sBound149 : T149 < (S149+1)^2 := by decide +kernel
private theorem matches149 : (certs149.map Prod.fst) = cores (exps149.map Prod.fst) := by decide +kernel
private theorem T_eq_149 : divProd 149 = T149 := by decide +kernel
private theorem fact_149_checked : F149*T149 = factorial 149 := by
  change F149*T149 = factFrom 1 0 (100+49)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_149 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 149) : factorial 149/Q+1 ≠ y^2 := by
  rw [T_eq_149] at hd
  exact exclude exps149 certs149 fact_149_checked (by decide +kernel) (by decide +kernel)
    sBound149 matches149 check149 hQ hd
#print axioms exclude_149
private def F150 : Nat := 0x2cd6157a35ab701a7c98ef96f343c12112fe4f728a02ad35ba5ef78d7a197a5a38082584d87a41f1bf88afa8c3d1736fb8b89a1c6a0d186cb7941baedafeb8d2c5577e348e360527052d487dc7be3854ff7a7a150073900000000000000000000000000000000000
private def T150 : Nat := 11390625000000
private def S150 : Nat := 3375000
private def exps150 : List (Nat × Nat) := [(2, 6), (3, 6), (5, 12)]
private def certs150 : List (Nat × Gap) := [(1,⟨rootFrom (F150*1) (3594881583 <<< 383) 16, 2431771, 3115985, 1562404, 2002009⟩), (5,⟨rootFrom (F150*5) (4019199795 <<< 384) 16, 3100523, 3156854, 603251, 614211⟩), (3,⟨rootFrom (F150*3) (3113258774 <<< 384) 16, 544949, 2400739, 291581, 1284542⟩), (15,⟨rootFrom (F150*15) (3480729125 <<< 385) 16, 627309, 735592, 2426497, 2845347⟩), (2,⟨rootFrom (F150*2) (2541965145 <<< 384) 16, 751309, 1371121, 1305622, 2382729⟩), (10,⟨rootFrom (F150*10) (2842003430 <<< 385) 16, 381880, 1525643, 838427, 3349587⟩), (6,⟨rootFrom (F150*6) (2201406391 <<< 385) 16, 1885699, 3090848, 530060, 868821⟩), (30,⟨rootFrom (F150*30) (2461247168 <<< 386) 16, 107049, 1367303, 234884, 3000099⟩)]
private theorem check150 : (certs150.all fun (r,w) => w.check (F150*r) S150) = true := by decide +kernel
private theorem sBound150 : T150 < (S150+1)^2 := by decide +kernel
private theorem matches150 : (certs150.map Prod.fst) = cores (exps150.map Prod.fst) := by decide +kernel
private theorem T_eq_150 : divProd 150 = T150 := by decide +kernel
private theorem fact_150_checked : F150*T150 = factorial 150 := by
  change F150*T150 = factFrom 1 0 (100+50)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_150 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 150) : factorial 150/Q+1 ≠ y^2 := by
  rw [T_eq_150] at hd
  exact exclude exps150 certs150 fact_150_checked (by decide +kernel) (by decide +kernel)
    sBound150 matches150 check150 hQ hd
#print axioms exclude_150
private def F151 : Nat := 0x1d07da7ecb62cbddc2a166afb4cb7ed3175b5eb8e806e18cb2b4f4be3bbe2e3dc8207bf84713210a5db6d998a9ccff80c548cfe68ad9ca5e8e3945a223632785ec7de448c0724a0699433ff5aea1297e14dd8d12a5b851fb7c19284000000000000000000000000000000000000
private def T151 : Nat := 151
private def S151 : Nat := 12
private def exps151 : List (Nat × Nat) := [(151, 1)]
private def certs151 : List (Nat × Gap) := [(1,⟨rootFrom (F151*1) (2892667137 <<< 405) 16, 11, 12, 1, 1⟩), (151,⟨rootFrom (F151*151) (2221605555 <<< 409) 16, 0, 1, 1, 12⟩)]
private theorem check151 : (certs151.all fun (r,w) => w.check (F151*r) S151) = true := by decide +kernel
private theorem sBound151 : T151 < (S151+1)^2 := by decide +kernel
private theorem matches151 : (certs151.map Prod.fst) = cores (exps151.map Prod.fst) := by decide +kernel
private theorem T_eq_151 : divProd 151 = T151 := by decide +kernel
private theorem fact_151_checked : F151*T151 = factorial 151 := by
  change F151*T151 = factFrom 1 0 (100+51)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_151 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 151) : factorial 151/Q+1 ≠ y^2 := by
  rw [T_eq_151] at hd
  exact exclude exps151 certs151 fact_151_checked (by decide +kernel) (by decide +kernel)
    sBound151 matches151 check151 hQ hd
#print axioms exclude_151
private def F152 : Nat := 0x51ce3ef111f05dc0958a0cf1c5ecf627fcd81e23c58d8c8f1fa062766992715bdf36ec651b70173c601f8b6bfa9fb8221eca6a63b9cdbb81f518f878fb19deee77a02f4e386bf845a7123a2f7019f7972a301d1324628a3b9be0a0000000000000000000000000000000000
private def T152 : Nat := 533794816
private def S152 : Nat := 23104
private def exps152 : List (Nat × Nat) := [(2, 12), (19, 4)]
private def certs152 : List (Nat × Gap) := [(1,⟨rootFrom (F152*1) (2427904069 <<< 398) 16, 25, 191, 3011, 23004⟩), (19,⟨rootFrom (F152*19) (2645747121 <<< 400) 16, 2046, 3229, 14533, 22936⟩), (2,⟨rootFrom (F152*2) (3433574863 <<< 398) 16, 5906, 15973, 2931, 7927⟩), (38,⟨rootFrom (F152*38) (3741651460 <<< 400) 16, 455, 4318, 2022, 19189⟩)]
private theorem check152 : (certs152.all fun (r,w) => w.check (F152*r) S152) = true := by decide +kernel
private theorem sBound152 : T152 < (S152+1)^2 := by decide +kernel
private theorem matches152 : (certs152.map Prod.fst) = cores (exps152.map Prod.fst) := by decide +kernel
private theorem T_eq_152 : divProd 152 = T152 := by decide +kernel
private theorem fact_152_checked : F152*T152 = factorial 152 := by
  change F152*T152 = factFrom 1 0 (100+52)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_152 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 152) : factorial 152/Q+1 ≠ y^2 := by
  rw [T_eq_152] at hd
  exact exclude exps152 certs152 fact_152_checked (by decide +kernel) (by decide +kernel)
    sBound152 matches152 check152 hQ hd
#print axioms exclude_152
private def F153 : Nat := 0x1c76c40dddab87066bea11b8b0372afefaa740e350a8f2ee47212ac1c258b8e1aa39a3186a84fe2211d926cca5a79bc6d6b6df32d08ed9401716a834f012eaca2707b2dea9d05efa3b862502f3b9cdd92d619351add8e31949324a0000000000000000000000000000000000000
private def T153 : Nat := 3581577
private def S153 : Nat := 1892
private def exps153 : List (Nat × Nat) := [(3, 6), (17, 3)]
private def certs153 : List (Nat × Gap) := [(1,⟨rootFrom (F153*1) (2864292056 <<< 405) 16, 1217, 1824, 405, 607⟩), (17,⟨rootFrom (F153*17) (2952444672 <<< 407) 16, 285, 1526, 206, 1103⟩), (3,⟨rootFrom (F153*3) (2480549684 <<< 406) 16, 3, 250, 22, 1833⟩), (51,⟨rootFrom (F153*51) (2556892089 <<< 408) 16, 1093, 1463, 836, 1119⟩)]
private theorem check153 : (certs153.all fun (r,w) => w.check (F153*r) S153) = true := by decide +kernel
private theorem sBound153 : T153 < (S153+1)^2 := by decide +kernel
private theorem matches153 : (certs153.map Prod.fst) = cores (exps153.map Prod.fst) := by decide +kernel
private theorem T_eq_153 : divProd 153 = T153 := by decide +kernel
private theorem fact_153_checked : F153*T153 = factorial 153 := by
  change F153*T153 = factFrom 1 0 (100+53)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_153 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 153) : factorial 153/Q+1 ≠ y^2 := by
  rw [T_eq_153] at hd
  exact exclude exps153 certs153 fact_153_checked (by decide +kernel) (by decide +kernel)
    sBound153 matches153 check153 hQ hd
#print axioms exclude_153
private def F154 : Nat := 0x1be9bc50fc7c7e8beaf7d61e40c74e516987c0a9b75d0975a22cb8a6cd7c1e48327ec668440f6f901ba752f8c47a55836f99055d13bf746014fecb10d3c3e88948b1d4b4ba5051017aeb2f08d56641268f4e3b56375a4444fd67664000000000000000000000000000000000000
private def T154 : Nat := 562448656
private def S154 : Nat := 23716
private def exps154 : List (Nat × Nat) := [(2, 4), (7, 4), (11, 4)]
private def certs154 : List (Nat × Gap) := [(1,⟨rootFrom (F154*1) (2836438447 <<< 405) 16, 995, 4244, 5024, 21429⟩), (11,⟨rootFrom (F154*11) (2351850517 <<< 407) 16, 7101, 8978, 12719, 16081⟩), (7,⟨rootFrom (F154*7) (3752255369 <<< 406) 16, 815, 18741, 611, 14050⟩), (77,⟨rootFrom (F154*77) (3111205794 <<< 408) 16, 6362, 8203, 17759, 22898⟩), (2,⟨rootFrom (F154*2) (4011329720 <<< 405) 16, 6997, 7649, 16473, 18008⟩), (22,⟨rootFrom (F154*22) (3326018898 <<< 407) 16, 14509, 18853, 7171, 9318⟩), (14,⟨rootFrom (F154*14) (2653245216 <<< 407) 16, 17286, 21947, 1973, 2505⟩), (154,⟨rootFrom (F154*154) (2199954715 <<< 409) 16, 5003, 13120, 7723, 20253⟩)]
private theorem check154 : (certs154.all fun (r,w) => w.check (F154*r) S154) = true := by decide +kernel
private theorem sBound154 : T154 < (S154+1)^2 := by decide +kernel
private theorem matches154 : (certs154.map Prod.fst) = cores (exps154.map Prod.fst) := by decide +kernel
private theorem T_eq_154 : divProd 154 = T154 := by decide +kernel
private theorem fact_154_checked : F154*T154 = factorial 154 := by
  change F154*T154 = factFrom 1 0 (100+54)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_154 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 154) : factorial 154/Q+1 ≠ y^2 := by
  rw [T_eq_154] at hd
  exact exclude exps154 certs154 fact_154_checked (by decide +kernel) (by decide +kernel)
    sBound154 matches154 check154 hQ hd
#print axioms exclude_154
private def F155 : Nat := 0x609886712931cf7024d34f9f2588a60681043d6c2b80157b5a9c439e107b3d902cb911676ab59d2cac66013b86aeb92c68c53f1d25902bfcd0c65a2913c6e9725a14a031e5da84f820bcba94c605b60bbaa62e2fe78686b11fae55e4c2c0000000000000000000000000000000000000
private def T155 : Nat := 24025
private def S155 : Nat := 155
private def exps155 : List (Nat × Nat) := [(5, 2), (31, 2)]
private def certs155 : List (Nat × Gap) := [(1,⟨rootFrom (F155*1) (2638268570 <<< 416) 16, 38, 63, 73, 121⟩), (31,⟨rootFrom (F155*31) (3672314431 <<< 418) 16, 63, 89, 80, 113⟩), (5,⟨rootFrom (F155*5) (2949673933 <<< 417) 16, 8, 71, 15, 133⟩), (155,⟨rootFrom (F155*155) (4105772351 <<< 419) 16, 9, 49, 25, 136⟩)]
private theorem check155 : (certs155.all fun (r,w) => w.check (F155*r) S155) = true := by decide +kernel
private theorem sBound155 : T155 < (S155+1)^2 := by decide +kernel
private theorem matches155 : (certs155.map Prod.fst) = cores (exps155.map Prod.fst) := by decide +kernel
private theorem T_eq_155 : divProd 155 = T155 := by decide +kernel
private theorem fact_155_checked : F155*T155 = factorial 155 := by
  change F155*T155 = factFrom 1 0 (100+55)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_155 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 155) : factorial 155/Q+1 ≠ y^2 := by
  rw [T_eq_155] at hd
  exact exclude exps155 certs155 fact_155_checked (by decide +kernel) (by decide +kernel)
    sBound155 matches155 check155 hQ hd
#print axioms exclude_155
private def F156 : Nat := 0x1a56c5dd4f80f5814d58925f8db257b81a7a2e678c2f1d0bf9bd1a4dead3cc05aa758bb5d5b5a5b96bc22ea4f5d41966ca8c5849cbfe05b08fe709eebe9c29a201d778bf7433f05e888f3ec1f295da9ec13562cbf046295d3f69149500000000000000000000000000000000000
private def T156 : Nat := 14412774445056
private def S156 : Nat := 3796416
private def exps156 : List (Nat × Nat) := [(2, 12), (3, 6), (13, 6)]
private def certs156 : List (Nat × Gap) := [(1,⟨rootFrom (F156*1) (2755301688 <<< 405) 16, 879217, 3745926, 593421, 2528285⟩), (13,⟨rootFrom (F156*13) (2483595379 <<< 407) 16, 3464383, 3495604, 2109411, 2128421⟩), (3,⟨rootFrom (F156*3) (2386161257 <<< 406) 16, 165832, 475065, 1272081, 3644177⟩), (39,⟨rootFrom (F156*39) (2150856691 <<< 408) 16, 209644, 2260723, 265839, 2866709⟩), (2,⟨rootFrom (F156*2) (3896585015 <<< 405) 16, 1238713, 2032965, 1732929, 2844068⟩), (26,⟨rootFrom (F156*26) (3512334268 <<< 407) 16, 562429, 1791908, 977500, 3114331⟩), (6,⟨rootFrom (F156*6) (3374541611 <<< 406) 16, 410336, 1470687, 654527, 2345893⟩), (78,⟨rootFrom (F156*78) (3041770703 <<< 408) 16, 1242445, 1403461, 3262591, 3685410⟩)]
private theorem check156 : (certs156.all fun (r,w) => w.check (F156*r) S156) = true := by decide +kernel
private theorem sBound156 : T156 < (S156+1)^2 := by decide +kernel
private theorem matches156 : (certs156.map Prod.fst) = cores (exps156.map Prod.fst) := by decide +kernel
private theorem T_eq_156 : divProd 156 = T156 := by decide +kernel
private theorem fact_156_checked : F156*T156 = factorial 156 := by
  change F156*T156 = factFrom 1 0 (100+56)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_156 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 156) : factorial 156/Q+1 ≠ y^2 := by
  rw [T_eq_156] at hd
  exact exclude exps156 certs156 fact_156_checked (by decide +kernel) (by decide +kernel)
    sBound156 matches156 check156 hQ hd
#print axioms exclude_156
private def F157 : Nat := 0x1594292c26e6562e89d83cfae3dbc3629adba8b5985d06fe8356b1977f2793ad876b620eaa3aaf0efb9981ce64701b8e8f0df8978d9ef9a1543290328a3c9fe8da3648a5fb14727364fa509a57b74504156cbf30465b977a38d5453ce662e1a500000000000000000000000000000000000000
private def T157 : Nat := 157
private def S157 : Nat := 12
private def exps157 : List (Nat × Nat) := [(157, 1)]
private def certs157 : List (Nat × Gap) := [(1,⟨rootFrom (F157*1) (2493923047 <<< 427) 16, 7, 11, 2, 3⟩), (157,⟨rootFrom (F157*157) (3906095777 <<< 430) 16, 11, 12, 1, 1⟩)]
private theorem check157 : (certs157.all fun (r,w) => w.check (F157*r) S157) = true := by decide +kernel
private theorem sBound157 : T157 < (S157+1)^2 := by decide +kernel
private theorem matches157 : (certs157.map Prod.fst) = cores (exps157.map Prod.fst) := by decide +kernel
private theorem T_eq_157 : divProd 157 = T157 := by decide +kernel
private theorem fact_157_checked : F157*T157 = factorial 157 := by
  change F157*T157 = factFrom 1 0 (100+57)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_157 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 157) : factorial 157/Q+1 ≠ y^2 := by
  rw [T_eq_157] at hd
  exact exclude exps157 certs157 fact_157_checked (by decide +kernel) (by decide +kernel)
    sBound157 matches157 check157 hQ hd
#print axioms exclude_157
private def F158 : Nat := 0x157132a226a74f27c34d25e919814226080e1deb88d118c5d04790100e8d66ff1048ad96ac6470618559587a7401388c0949d4fe4a4b5606623f348cf44c7187c8a0e07e0b50445bfb05b14ed58a5ce20853c13812107af972cd708be82b2abf80000000000000000000000000000000000000
private def T158 : Nat := 24964
private def S158 : Nat := 158
private def exps158 : List (Nat × Nat) := [(2, 2), (79, 2)]
private def certs158 : List (Nat × Gap) := [(1,⟨rootFrom (F158*1) (2486018359 <<< 427) 16, 43, 105, 34, 83⟩), (79,⟨rootFrom (F158*79) (2762026812 <<< 430) 16, 107, 137, 25, 32⟩), (2,⟨rootFrom (F158*2) (3515760879 <<< 427) 16, 47, 96, 71, 145⟩), (158,⟨rootFrom (F158*158) (3906095777 <<< 430) 16, 130, 139, 29, 31⟩)]
private theorem check158 : (certs158.all fun (r,w) => w.check (F158*r) S158) = true := by decide +kernel
private theorem sBound158 : T158 < (S158+1)^2 := by decide +kernel
private theorem matches158 : (certs158.map Prod.fst) = cores (exps158.map Prod.fst) := by decide +kernel
private theorem T_eq_158 : divProd 158 = T158 := by decide +kernel
private theorem fact_158_checked : F158*T158 = factorial 158 := by
  change F158*T158 = factFrom 1 0 (100+58)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_158 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 158) : factorial 158/Q+1 ≠ y^2 := by
  rw [T_eq_158] at hd
  exact exclude exps158 certs158 fact_158_checked (by decide +kernel) (by decide +kernel)
    sBound158 matches158 check158 hQ hd
#print axioms exclude_158
theorem band_149_159 {n Q y : Nat} (lo : 149 ≤ n) (hi : n < 159) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn149 : n=149
  · subst n; exact exclude_149 hQ hd
  by_cases hn150 : n=150
  · subst n; exact exclude_150 hQ hd
  by_cases hn151 : n=151
  · subst n; exact exclude_151 hQ hd
  by_cases hn152 : n=152
  · subst n; exact exclude_152 hQ hd
  by_cases hn153 : n=153
  · subst n; exact exclude_153 hQ hd
  by_cases hn154 : n=154
  · subst n; exact exclude_154 hQ hd
  by_cases hn155 : n=155
  · subst n; exact exclude_155 hQ hd
  by_cases hn156 : n=156
  · subst n; exact exclude_156 hQ hd
  by_cases hn157 : n=157
  · subst n; exact exclude_157 hQ hd
  by_cases hn158 : n=158
  · subst n; exact exclude_158 hQ hd
  omega
end KihelFarey
