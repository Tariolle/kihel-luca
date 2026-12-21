module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F129 : Nat := 0x2384b6165519973320bf8deabb55825e6ac1a68fb84c470c8d240bd0d63349872586beca5394beec468f3323f01a5a4b0a821c6e3f3ab4b847eb173e880c586b95d49dc86471e1520580000000000000000000000000000000
private def T129 : Nat := 16641
private def S129 : Nat := 129
private def exps129 : List (Nat × Nat) := [(3, 2), (43, 2)]
private def certs129 : List (Nat × Gap) := [(1,⟨rootFrom (F129*1) (3199606661 <<< 323) 16, 39, 94, 22, 53⟩), (43,⟨rootFrom (F129*43) (2622652998 <<< 326) 16, 2, 97, 1, 48⟩), (3,⟨rootFrom (F129*3) (2770940651 <<< 324) 16, 26, 35, 81, 109⟩), (129,⟨rootFrom (F129*129) (2271284121 <<< 327) 16, 33, 64, 49, 95⟩)]
private theorem check129 : (certs129.all fun (r,w) => w.check (F129*r) S129) = true := by decide +kernel
private theorem sBound129 : T129 < (S129+1)^2 := by decide +kernel
private theorem matches129 : (certs129.map Prod.fst) = cores (exps129.map Prod.fst) := by decide +kernel
private theorem T_eq_129 : divProd 129 = T129 := by decide +kernel
private theorem fact_129_checked : F129*T129 = factorial 129 := by
  change F129*T129 = factFrom 1 0 (100+29)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_129 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 129) : factorial 129/Q+1 ≠ y^2 := by
  rw [T_eq_129] at hd
  exact exclude exps129 certs129 fact_129_checked (by decide +kernel) (by decide +kernel)
    sBound129 matches129 check129 hQ hd
#print axioms exclude_129
private def F130 : Nat := 0x44df3c1e8a5142f813ed3de3a5ec7066da2fd2f9e85a6aa92e8467ce54ff614390aeaad355bee485178527a616b6b00c015d00092472b9994d15f79108cdc5ed9a6effbb7d54246cb0000000000000000000000000000000
private def T130 : Nat := 285610000
private def S130 : Nat := 16900
private def exps130 : List (Nat × Nat) := [(2, 4), (5, 4), (13, 4)]
private def certs130 : List (Nat × Gap) := [(1,⟨rootFrom (F130*1) (2227723371 <<< 320) 16, 1815, 2246, 12326, 15253⟩), (13,⟨rootFrom (F130*13) (4016085421 <<< 321) 16, 13999, 15488, 5829, 6449⟩), (5,⟨rootFrom (F130*5) (2490670446 <<< 321) 16, 262, 7353, 447, 12545⟩), (65,⟨rootFrom (F130*65) (2245060001 <<< 323) 16, 1428, 7919, 2867, 15899⟩), (2,⟨rootFrom (F130*2) (3150476605 <<< 320) 16, 2141, 4953, 5871, 13582⟩), (26,⟨rootFrom (F130*26) (2839801235 <<< 322) 16, 4562, 7163, 7121, 11181⟩), (10,⟨rootFrom (F130*10) (3522339925 <<< 321) 16, 7743, 13289, 2171, 3726⟩), (130,⟨rootFrom (F130*130) (3174994302 <<< 323) 16, 6762, 7003, 15937, 16505⟩)]
private theorem check130 : (certs130.all fun (r,w) => w.check (F130*r) S130) = true := by decide +kernel
private theorem sBound130 : T130 < (S130+1)^2 := by decide +kernel
private theorem matches130 : (certs130.map Prod.fst) = cores (exps130.map Prod.fst) := by decide +kernel
private theorem T_eq_130 : divProd 130 = T130 := by decide +kernel
private theorem fact_130_checked : F130*T130 = factorial 130 := by
  change F130*T130 = factFrom 1 0 (100+30)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_130 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 130) : factorial 130/Q+1 ≠ y^2 := by
  rw [T_eq_130] at hd
  exact exclude exps130 certs130 fact_130_checked (by decide +kernel) (by decide +kernel)
    sBound130 matches130 check130 hQ hd
#print axioms exclude_130
private def F131 : Nat := 0x494748bb19c4de7c466e96ba40caf9a9cb3be322a764157e85f1f7a513e55a70a3b4ab3ff3d92377be4fe8ac03385c5c2caf60481730bdcfa7b725a9fd46894d40e361608a339f129c531cb00000000000000000000000000000000
private def T131 : Nat := 131
private def S131 : Nat := 11
private def exps131 : List (Nat × Nat) := [(131, 1)]
private def certs131 : List (Nat × Gap) := [(1,⟨rootFrom (F131*1) (2297883604 <<< 334) 16, 10, 11, 1, 1⟩), (131,⟨rootFrom (F131*131) (3287559996 <<< 337) 16, 8, 9, 9, 10⟩)]
private theorem check131 : (certs131.all fun (r,w) => w.check (F131*r) S131) = true := by decide +kernel
private theorem sBound131 : T131 < (S131+1)^2 := by decide +kernel
private theorem matches131 : (certs131.map Prod.fst) = cores (exps131.map Prod.fst) := by decide +kernel
private theorem T_eq_131 : divProd 131 = T131 := by decide +kernel
private theorem fact_131_checked : F131*T131 = factorial 131 := by
  change F131*T131 = factFrom 1 0 (100+31)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_131 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 131) : factorial 131/Q+1 ≠ y^2 := by
  rw [T_eq_131] at hd
  exact exclude exps131 certs131 fact_131_checked (by decide +kernel) (by decide +kernel)
    sBound131 matches131 check131 hQ hd
#print axioms exclude_131
private def F132 : Nat := 0x404d0f2d158209abfd1693dd3ceae7fe1909ce1a6601da12c16ebe5e1fdbac476429b4896b407061c65d15d976b9b21d2eb13ce6173fa5ee072e5655e5b74d27ca6e883fcec859ba90400000000000000000000000000000
private def T132 : Nat := 5289852801024
private def S132 : Nat := 2299968
private def exps132 : List (Nat × Nat) := [(2, 12), (3, 6), (11, 6)]
private def certs132 : List (Nat × Gap) := [(1,⟨rootFrom (F132*1) (2152527881 <<< 320) 16, 514032, 2297981, 4085, 18262⟩), (11,⟨rootFrom (F132*11) (3569563666 <<< 321) 16, 1732135, 2205806, 202636, 258049⟩), (3,⟨rootFrom (F132*3) (3728287655 <<< 320) 16, 1235580, 1975811, 231851, 370752⟩), (33,⟨rootFrom (F132*33) (3091332816 <<< 322) 16, 36595, 349589, 211274, 2018283⟩), (2,⟨rootFrom (F132*2) (3044134123 <<< 320) 16, 100945, 1629812, 80958, 1307111⟩), (22,⟨rootFrom (F132*22) (2524062674 <<< 322) 16, 533792, 756545, 1536289, 2177387⟩), (6,⟨rootFrom (F132*6) (2636297483 <<< 321) 16, 1739635, 2081774, 367824, 440165⟩), (66,⟨rootFrom (F132*66) (2185902397 <<< 323) 16, 1267231, 1987438, 397673, 623683⟩)]
private theorem check132 : (certs132.all fun (r,w) => w.check (F132*r) S132) = true := by decide +kernel
private theorem sBound132 : T132 < (S132+1)^2 := by decide +kernel
private theorem matches132 : (certs132.map Prod.fst) = cores (exps132.map Prod.fst) := by decide +kernel
private theorem T_eq_132 : divProd 132 = T132 := by decide +kernel
private theorem fact_132_checked : F132*T132 = factorial 132 := by
  change F132*T132 = factFrom 1 0 (100+32)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_132 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 132) : factorial 132/Q+1 ≠ y^2 := by
  rw [T_eq_132] at hd
  exact exclude exps132 certs132 fact_132_checked (by decide +kernel) (by decide +kernel)
    sBound132 matches132 check132 hQ hd
#print axioms exclude_132
private def F133 : Nat := 0x25374d07341848ef0e3c8e4b679547e12695c88efbb092f9f8c75e956ea55aa75778e64044e567ff7dad370a208d7f06fe45f0cef566dc119cc96fab79be800470152a06c6304acdb141e8d3400000000000000000000000000000000
private def T133 : Nat := 17689
private def S133 : Nat := 133
private def exps133 : List (Nat × Nat) := [(7, 2), (19, 2)]
private def certs133 : List (Nat × Gap) := [(1,⟨rootFrom (F133*1) (3275177429 <<< 337) 16, 13, 24, 71, 131⟩), (19,⟨rootFrom (F133*19) (3569041858 <<< 339) 16, 4, 77, 5, 96⟩), (7,⟨rootFrom (F133*7) (2166326244 <<< 339) 16, 80, 107, 83, 111⟩), (133,⟨rootFrom (F133*133) (2360699294 <<< 341) 16, 38, 81, 61, 130⟩)]
private theorem check133 : (certs133.all fun (r,w) => w.check (F133*r) S133) = true := by decide +kernel
private theorem sBound133 : T133 < (S133+1)^2 := by decide +kernel
private theorem matches133 : (certs133.map Prod.fst) = cores (exps133.map Prod.fst) := by decide +kernel
private theorem T_eq_133 : divProd 133 = T133 := by decide +kernel
private theorem fact_133_checked : F133*T133 = factorial 133 := by
  change F133*T133 = factFrom 1 0 (100+33)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_133 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 133) : factorial 133/Q+1 ≠ y^2 := by
  rw [T_eq_133] at hd
  exact exclude exps133 certs133 fact_133_checked (by decide +kernel) (by decide +kernel)
    sBound133 matches133 check133 hQ hd
#print axioms exclude_133
private def F134 : Nat := 0x1330cad11ffd6366509660080fd2d20eb824909729a6894813fe26235e67e0a24e2c2f818b2b19aa10dba0003321151f1efb929967d749490d5536f6aeeb6f033e5cf178397727e2db70dc1092e00000000000000000000000000000000
private def T134 : Nat := 17956
private def S134 : Nat := 134
private def exps134 : List (Nat × Nat) := [(2, 2), (67, 2)]
private def certs134 : List (Nat × Gap) := [(1,⟨rootFrom (F134*1) (2351874219 <<< 341) 16, 43, 87, 44, 89⟩), (67,⟨rootFrom (F134*67) (2406365020 <<< 344) 16, 24, 77, 29, 93⟩), (2,⟨rootFrom (F134*2) (3326052418 <<< 341) 16, 30, 53, 47, 83⟩), (134,⟨rootFrom (F134*134) (3403114047 <<< 344) 16, 4, 79, 3, 59⟩)]
private theorem check134 : (certs134.all fun (r,w) => w.check (F134*r) S134) = true := by decide +kernel
private theorem sBound134 : T134 < (S134+1)^2 := by decide +kernel
private theorem matches134 : (certs134.map Prod.fst) = cores (exps134.map Prod.fst) := by decide +kernel
private theorem T_eq_134 : divProd 134 = T134 := by decide +kernel
private theorem fact_134_checked : F134*T134 = factorial 134 := by
  change F134*T134 = factFrom 1 0 (100+34)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_134 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 134) : factorial 134/Q+1 ≠ y^2 := by
  rw [T_eq_134] at hd
  exact exclude exps134 certs134 fact_134_checked (by decide +kernel) (by decide +kernel)
    sBound134 matches134 check134 hQ hd
#print axioms exclude_134
private def F135 : Nat := 0x23da9abf97994b209d62623177e24147a5df82a9a25cbefa473c442e204216ebfe289e20dbb61e51c1a898f5a6eae1be72d1ad016dffcfcb95d960be0c9c2096e2f3036dee8f7c462e5f57e4800000000000000000000000000000000
private def T135 : Nat := 332150625
private def S135 : Nat := 18225
private def exps135 : List (Nat × Nat) := [(3, 12), (5, 4)]
private def certs135 : List (Nat × Gap) := [(1,⟨rootFrom (F135*1) (3214683490 <<< 337) 16, 1970, 5489, 5049, 14068⟩), (5,⟨rootFrom (F135*5) (3594125404 <<< 338) 16, 12307, 15224, 2966, 3669⟩), (3,⟨rootFrom (F135*3) (2783997567 <<< 338) 16, 859, 2726, 5056, 16045⟩), (15,⟨rootFrom (F135*15) (3112603905 <<< 339) 16, 5905, 14832, 4758, 11951⟩)]
private theorem check135 : (certs135.all fun (r,w) => w.check (F135*r) S135) = true := by decide +kernel
private theorem sBound135 : T135 < (S135+1)^2 := by decide +kernel
private theorem matches135 : (certs135.map Prod.fst) = cores (exps135.map Prod.fst) := by decide +kernel
private theorem T_eq_135 : divProd 135 = T135 := by decide +kernel
private theorem fact_135_checked : F135*T135 = factorial 135 := by
  change F135*T135 = factFrom 1 0 (100+35)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_135 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 135) : factorial 135/Q+1 ≠ y^2 := by
  rw [T_eq_135] at hd
  exact exclude exps135 certs135 fact_135_checked (by decide +kernel) (by decide +kernel)
    sBound135 matches135 check135 hQ hd
#print axioms exclude_135
private def F136 : Nat := 0x127e4abfce00ce12b41c93a9855f01d55ad863689a94829c57e9e2f14be06434d54c0038882b6e8208843a6781c6bb365772c23067ade43c63c23880539510c3d96140b80b3f165d9ef4d9c14e1e4000000000000000000000000000000
private def T136 : Nat := 342102016
private def S136 : Nat := 18496
private def exps136 : List (Nat × Nat) := [(2, 12), (17, 4)]
private def certs136 : List (Nat × Gap) := [(1,⟨rootFrom (F136*1) (2308752674 <<< 341) 16, 3265, 10003, 6012, 18419⟩), (17,⟨rootFrom (F136*17) (2379807785 <<< 343) 16, 4384, 9123, 6187, 12875⟩), (2,⟨rootFrom (F136*2) (3265069344 <<< 341) 16, 4922, 11749, 7653, 18268⟩), (34,⟨rootFrom (F136*34) (3365556445 <<< 343) 16, 2799, 5326, 8716, 16585⟩)]
private theorem check136 : (certs136.all fun (r,w) => w.check (F136*r) S136) = true := by decide +kernel
private theorem sBound136 : T136 < (S136+1)^2 := by decide +kernel
private theorem matches136 : (certs136.map Prod.fst) = cores (exps136.map Prod.fst) := by decide +kernel
private theorem T_eq_136 : divProd 136 = T136 := by decide +kernel
private theorem fact_136_checked : F136*T136 = factorial 136 := by
  change F136*T136 = factFrom 1 0 (100+36)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_136 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 136) : factorial 136/Q+1 ≠ y^2 := by
  rw [T_eq_136] at hd
  exact exclude exps136 certs136 fact_136_checked (by decide +kernel) (by decide +kernel)
    sBound136 matches136 check136 hQ hd
#print axioms exclude_136
private def F137 : Nat := 0x179185413b0854a0241c1f4b5de1d97528db9f8872685e0841a62961e5e40394b908f0940bc1e1c0a5dc8bf2a38b05dcbc28576cf251c3cbda5ea843c3050c32a88c0a1bcd0d317fe6312977738f5b2e4000000000000000000000000000000000
private def T137 : Nat := 137
private def S137 : Nat := 11
private def exps137 : List (Nat × Nat) := [(137, 1)]
private def certs137 : List (Nat × Gap) := [(1,⟨rootFrom (F137*1) (2606365324 <<< 355) 16, 1, 8, 1, 7⟩), (137,⟨rootFrom (F137*137) (3813340496 <<< 358) 16, 2, 9, 1, 4⟩)]
private theorem check137 : (certs137.all fun (r,w) => w.check (F137*r) S137) = true := by decide +kernel
private theorem sBound137 : T137 < (S137+1)^2 := by decide +kernel
private theorem matches137 : (certs137.map Prod.fst) = cores (exps137.map Prod.fst) := by decide +kernel
private theorem T_eq_137 : divProd 137 = T137 := by decide +kernel
private theorem fact_137_checked : F137*T137 = factorial 137 := by
  change F137*T137 = factFrom 1 0 (100+37)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_137 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 137) : factorial 137/Q+1 ≠ y^2 := by
  rw [T_eq_137] at hd
  exact exclude exps137 certs137 fact_137_checked (by decide +kernel) (by decide +kernel)
    sBound137 matches137 check137 hQ hd
#print axioms exclude_137
private def F138 : Nat := 0x5084a8e13d1bf4566fb1fa83af0f8e1e3a5c69598014b4a67aa07bcbec4db456c7247160d3c2194b09ad4e144501dc45f4bb779e453d339099aa476ca030bd693b51d1086fd65ae860b4f26e8238a800000000000000000000000000000000
private def T138 : Nat := 362673936
private def S138 : Nat := 19044
private def exps138 : List (Nat × Nat) := [(2, 4), (3, 4), (23, 4)]
private def certs138 : List (Nat × Gap) := [(1,⟨rootFrom (F138*1) (2408723294 <<< 348) 16, 3361, 14039, 1576, 6583⟩), (23,⟨rootFrom (F138*23) (2887957776 <<< 350) 16, 8439, 15545, 9281, 17096⟩), (3,⟨rootFrom (F138*3) (4172031126 <<< 348) 16, 5677, 7548, 9846, 13091⟩), (69,⟨rootFrom (F138*69) (2501044799 <<< 351) 16, 9796, 16001, 1885, 3079⟩), (2,⟨rootFrom (F138*2) (3406449150 <<< 348) 16, 2189, 14778, 1703, 11497⟩), (46,⟨rootFrom (F138*46) (4084189054 <<< 350) 16, 6920, 11331, 7091, 11611⟩), (6,⟨rootFrom (F138*6) (2950071501 <<< 349) 16, 8613, 11569, 6046, 8121⟩), (138,⟨rootFrom (F138*138) (3537011475 <<< 351) 16, 1237, 15201, 693, 8516⟩)]
private theorem check138 : (certs138.all fun (r,w) => w.check (F138*r) S138) = true := by decide +kernel
private theorem sBound138 : T138 < (S138+1)^2 := by decide +kernel
private theorem matches138 : (certs138.map Prod.fst) = cores (exps138.map Prod.fst) := by decide +kernel
private theorem T_eq_138 : divProd 138 = T138 := by decide +kernel
private theorem fact_138_checked : F138*T138 = factorial 138 := by
  change F138*T138 = factFrom 1 0 (100+38)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_138 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 138) : factorial 138/Q+1 ≠ y^2 := by
  rw [T_eq_138] at hd
  exact exclude exps138 certs138 fact_138_checked (by decide +kernel) (by decide +kernel)
    sBound138 matches138 check138 hQ hd
#print axioms exclude_138
theorem band_129_139 {n Q y : Nat} (lo : 129 ≤ n) (hi : n < 139) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn129 : n=129
  · subst n; exact exclude_129 hQ hd
  by_cases hn130 : n=130
  · subst n; exact exclude_130 hQ hd
  by_cases hn131 : n=131
  · subst n; exact exclude_131 hQ hd
  by_cases hn132 : n=132
  · subst n; exact exclude_132 hQ hd
  by_cases hn133 : n=133
  · subst n; exact exclude_133 hQ hd
  by_cases hn134 : n=134
  · subst n; exact exclude_134 hQ hd
  by_cases hn135 : n=135
  · subst n; exact exclude_135 hQ hd
  by_cases hn136 : n=136
  · subst n; exact exclude_136 hQ hd
  by_cases hn137 : n=137
  · subst n; exact exclude_137 hQ hd
  by_cases hn138 : n=138
  · subst n; exact exclude_138 hQ hd
  omega
end KihelFarey
