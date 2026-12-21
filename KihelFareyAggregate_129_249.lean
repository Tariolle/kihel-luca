module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private noncomputable def F129 : Nat := 0x2384b6165519973320bf8deabb55825e6ac1a68fb84c470c8d240bd0d63349872586beca5394beec468f3323f01a5a4b0a821c6e3f3ab4b847eb173e880c586b95d49dc86471e1520580000000000000000000000000000000
private noncomputable def T129 : Nat := 16641
private noncomputable def S129 : Nat := 129
private noncomputable def exps129 : List (Nat × Nat) := [(3, 2), (43, 2)]
private noncomputable def certs129 : List (Nat × Gap) := [(1,⟨rootShift (F129*1) 0xabd1df2de7965039bfe1f4344 355 2, 39, 94, 22, 53⟩), (43,⟨rootShift (F129*43) 0xd19e42b0a016c730848765a05 358 2, 2, 97, 1, 48⟩), (3,⟨rootShift (F129*3) 0xc6668284feb7c7a761c16199c 356 2, 26, 35, 81, 109⟩), (129,⟨rootShift (F129*129) 0x1e417aea47f2ac0d57e2fa7ffc 359 2, 33, 64, 49, 95⟩)]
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
private noncomputable def F130 : Nat := 0x44df3c1e8a5142f813ed3de3a5ec7066da2fd2f9e85a6aa92e8467ce54ff614390aeaad355bee485178527a616b6b00c015d00092472b9994d15f79108cdc5ed9a6effbb7d54246cb0000000000000000000000000000000
private noncomputable def T130 : Nat := 285610000
private noncomputable def S130 : Nat := 16900
private noncomputable def exps130 : List (Nat × Nat) := [(2, 4), (5, 4), (13, 4)]
private noncomputable def certs130 : List (Nat × Gap) := [(1,⟨rootShift (F130*1) 0x7b63bd28a6188a93a21ef0ec0 352 2, 1815, 2246, 12326, 15253⟩), (13,⟨rootShift (F130*13) 0x4471b9976f852870bfcd3f0b1 353 2, 13999, 15488, 5829, 6449⟩), (5,⟨rootShift (F130*5) 0x6e5ceebd481ab6c27527f3d74 353 2, 262, 7353, 447, 12545⟩), (65,⟨rootShift (F130*65) 0xf4dfa1047cff335fb428ce959 355 2, 1428, 7919, 2867, 15899⟩), (2,⟨rootShift (F130*2) 0x573fe7856bed6b0c419da7dda 352 2, 2141, 4953, 5871, 13582⟩), (26,⟨rootShift (F130*26) 0x60cb7609a1af5d6c0448bd407 354 2, 4562, 7163, 7121, 11181⟩), (10,⟨rootShift (F130*10) 0x4e09d7182dc982eb8fb40c680 353 2, 7743, 13289, 2171, 3726⟩), (130,⟨rootShift (F130*130) 0xad26d8f8add8f78b8fc1f814e 355 2, 6762, 7003, 15937, 16505⟩)]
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
private noncomputable def F131 : Nat := 0x494748bb19c4de7c466e96ba40caf9a9cb3be322a764157e85f1f7a513e55a70a3b4ab3ff3d92377be4fe8ac03385c5c2caf60481730bdcfa7b725a9fd46894d40e361608a339f129c531cb00000000000000000000000000000000
private noncomputable def T131 : Nat := 131
private noncomputable def S131 : Nat := 11
private noncomputable def exps131 : List (Nat × Nat) := [(131, 1)]
private noncomputable def certs131 : List (Nat × Gap) := [(1,⟨rootShift (F131*1) 0x3bcfa47658dfb98227af817256 366 2, 10, 11, 1, 1⟩), (131,⟨rootShift (F131*131) 0x539c8cf2201df5d4c50c299e45 369 2, 8, 9, 9, 10⟩)]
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
private noncomputable def F132 : Nat := 0x404d0f2d158209abfd1693dd3ceae7fe1909ce1a6601da12c16ebe5e1fdbac476429b4896b407061c65d15d976b9b21d2eb13ce6173fa5ee072e5655e5b74d27ca6e883fcec859ba90400000000000000000000000000000
private noncomputable def T132 : Nat := 5289852801024
private noncomputable def S132 : Nat := 2299968
private noncomputable def exps132 : List (Nat × Nat) := [(2, 12), (3, 6), (11, 6)]
private noncomputable def certs132 : List (Nat × Gap) := [(1,⟨rootShift (F132*1) 0x7fb33623c7436d6389eed2dae 352 2, 514032, 2297981, 4085, 18262⟩), (11,⟨rootShift (F132*11) 0x4d018ad1956a8829a59c89ab8 353 2, 1732135, 2205806, 202636, 258049⟩), (3,⟨rootShift (F132*3) 0x49ba479db3c943bb10774f52d 352 2, 1235580, 1975811, 231851, 370752⟩), (33,⟨rootShift (F132*33) 0x58eb3ce47ea7dcaf868e2f429 354 2, 36595, 349589, 211274, 2018283⟩), (2,⟨rootShift (F132*2) 0x5a4c2d652e2dc7e08f617cbe4 352 2, 100945, 1629812, 80958, 1307111⟩), (22,⟨rootShift (F132*22) 0x6ce728a8e64f4c3a3877b7f17 354 2, 533792, 756545, 1536289, 2177387⟩), (6,⟨rootShift (F132*6) 0x6844432cd1429c811cc192a0f 353 2, 1739635, 2081774, 367824, 440165⟩), (66,⟨rootShift (F132*66) 0xfb8028cf664af22421356acbc 355 2, 1267231, 1987438, 397673, 623683⟩)]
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
private noncomputable def F133 : Nat := 0x25374d07341848ef0e3c8e4b679547e12695c88efbb092f9f8c75e956ea55aa75778e64044e567ff7dad370a208d7f06fe45f0cef566dc119cc96fab79be800470152a06c6304acdb141e8d3400000000000000000000000000000000
private noncomputable def T133 : Nat := 17689
private noncomputable def S133 : Nat := 133
private noncomputable def exps133 : List (Nat × Nat) := [(7, 2), (19, 2)]
private noncomputable def certs133 : List (Nat × Gap) := [(1,⟨rootShift (F133*1) 0x53ed79b61bb384a34b5d9fe46e 369 2, 13, 24, 71, 131⟩), (19,⟨rootShift (F133*19) 0x9a08d9528c3a72cb34e1e0cb06 371 2, 4, 77, 5, 96⟩), (7,⟨rootShift (F133*7) 0xfdc5f8a0a356b004183b8122ba 371 2, 80, 107, 83, 111⟩), (133,⟨rootShift (F133*133) 0xe8e0dd248bbb6545ca09a31d65 373 2, 38, 81, 61, 130⟩)]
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
private noncomputable def F134 : Nat := 0x1330cad11ffd6366509660080fd2d20eb824909729a6894813fe26235e67e0a24e2c2f818b2b19aa10dba0003321151f1efb929967d749490d5536f6aeeb6f033e5cf178397727e2db70dc1092e00000000000000000000000000000000
private noncomputable def T134 : Nat := 17956
private noncomputable def S134 : Nat := 134
private noncomputable def exps134 : List (Nat × Nat) := [(2, 2), (67, 2)]
private noncomputable def certs134 : List (Nat × Gap) := [(1,⟨rootShift (F134*1) 0xe9c0915363ac84b768e0611edf 373 2, 43, 87, 44, 89⟩), (67,⟨rootShift (F134*67) 0x1c8eb05bf6f2b2bbcd543ae667a 376 2, 24, 77, 29, 93⟩), (2,⟨rootShift (F134*2) 0xa549abd37a3d01e19166232c5b 373 2, 30, 53, 47, 83⟩), (134,⟨rootShift (F134*134) 0x1431700d04bd7a61088250d0f21 376 2, 4, 79, 3, 59⟩)]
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
private noncomputable def F135 : Nat := 0x23da9abf97994b209d62623177e24147a5df82a9a25cbefa473c442e204216ebfe289e20dbb61e51c1a898f5a6eae1be72d1ad016dffcfcb95d960be0c9c2096e2f3036dee8f7c462e5f57e4800000000000000000000000000000000
private noncomputable def T135 : Nat := 332150625
private noncomputable def S135 : Nat := 18225
private noncomputable def exps135 : List (Nat × Nat) := [(3, 12), (5, 4)]
private noncomputable def certs135 : List (Nat × Gap) := [(1,⟨rootShift (F135*1) 0x5581ca0e331487a5400862302b 369 2, 1970, 5489, 5049, 14068⟩), (5,⟨rootShift (F135*5) 0x4c7ad29edcbe52d8d1db5ec3af 370 2, 12307, 15224, 2966, 3669⟩), (3,⟨rootShift (F135*3) 0x62bc26c6742635b1789ee5b97b 370 2, 859, 2726, 5056, 16045⟩), (15,⟨rootShift (F135*15) 0xb09f5ab4060f3ffb4cdb364790 371 2, 5905, 14832, 4758, 11951⟩)]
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
private noncomputable def F136 : Nat := 0x127e4abfce00ce12b41c93a9855f01d55ad863689a94829c57e9e2f14be06434d54c0038882b6e8208843a6781c6bb365772c23067ade43c63c23880539510c3d96140b80b3f165d9ef4d9c14e1e4000000000000000000000000000000
private noncomputable def T136 : Nat := 342102016
private noncomputable def S136 : Nat := 18496
private noncomputable def exps136 : List (Nat × Nat) := [(2, 12), (17, 4)]
private noncomputable def certs136 : List (Nat × Gap) := [(1,⟨rootShift (F136*1) 0xee1e3c316aa5c17dca88437029 373 2, 3265, 10003, 6012, 18419⟩), (17,⟨rootShift (F136*17) 0x1ce0459696f65703d1ccea4c570 375 2, 4384, 9123, 6187, 12875⟩), (2,⟨rootShift (F136*2) 0xa85ffb3eecc006bbb9c6c8f89b 373 2, 4922, 11749, 7653, 18268⟩), (34,⟨rootShift (F136*34) 0x146b20234e018f2d516878dfc69 375 2, 2799, 5326, 8716, 16585⟩)]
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
private noncomputable def F137 : Nat := 0x179185413b0854a0241c1f4b5de1d97528db9f8872685e0841a62961e5e40394b908f0940bc1e1c0a5dc8bf2a38b05dcbc28576cf251c3cbda5ea843c3050c32a88c0a1bcd0d317fe6312977738f5b2e4000000000000000000000000000000000
private noncomputable def T137 : Nat := 137
private noncomputable def S137 : Nat := 11
private noncomputable def exps137 : List (Nat × Nat) := [(137, 1)]
private noncomputable def certs137 : List (Nat × Gap) := [(1,⟨rootShift (F137*1) 0xd2ed9b3033f361dfecfbcde591b 387 2, 1, 8, 1, 7⟩), (137,⟨rootShift (F137*137) 0x902a9d5c23cd8f789aae2922f48 390 2, 2, 9, 1, 4⟩)]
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
private noncomputable def F138 : Nat := 0x5084a8e13d1bf4566fb1fa83af0f8e1e3a5c69598014b4a67aa07bcbec4db456c7247160d3c2194b09ad4e144501dc45f4bb779e453d339099aa476ca030bd693b51d1086fd65ae860b4f26e8238a800000000000000000000000000000000
private noncomputable def T138 : Nat := 362673936
private noncomputable def S138 : Nat := 19044
private noncomputable def exps138 : List (Nat × Nat) := [(2, 4), (3, 4), (23, 4)]
private noncomputable def certs138 : List (Nat × Gap) := [(1,⟨rootShift (F138*1) 0x390f100ab4a97773e789ca2c0fe 380 2, 3361, 14039, 1576, 6583⟩), (23,⟨rootShift (F138*23) 0x2f9721e833d61ff731e31407d96 382 2, 8439, 15545, 9281, 17096⟩), (3,⟨rootShift (F138*3) 0x20f1643d536bd48f49795fedc21 380 2, 5677, 7548, 9846, 13091⟩), (69,⟨rootShift (F138*69) 0x6de7bd3c01d5e98c377e3ff226d 383 2, 9796, 16001, 1885, 3079⟩), (2,⟨rootShift (F138*2) 0x2858c0c8b3d237cb5fa606d3855 380 2, 2189, 14778, 1703, 11497⟩), (46,⟨rootShift (F138*46) 0x21a6c68bd305b622bfb9a13f65e 382 2, 6920, 11331, 7091, 11611⟩), (6,⟨rootShift (F138*6) 0x2e969de17eaa444701ca85d1a60 381 2, 8613, 11569, 6046, 8121⟩), (138,⟨rootShift (F138*138) 0x4db6f8d3ab4ccf570361e22cd7c 383 2, 1237, 15201, 693, 8516⟩)]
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

private noncomputable def F139 : Nat := 0x6cc90eb1361a539baaac4df23f35955966b6b83c2d12fb06dc0494c27ebc93075691e37156c4c7a2d5921b75d41e90eef9fbb4883dfaa75dcdcf2969c5082c6d5337622892560599f8e0ab05fac4913d5a28000000000000000000000000000000000
private noncomputable def T139 : Nat := 139
private noncomputable def S139 : Nat := 11
private noncomputable def exps139 : List (Nat × Nat) := [(139, 1)]
private noncomputable def certs139 : List (Nat × Gap) := [(1,⟨rootShift (F139*1) 0x188b663c341e86f1631d6ded3507 394 2, 1, 5, 2, 9⟩), (139,⟨rootShift (F139*139) 0x214f373424f4223008d8e1ef7a1e 397 2, 2, 5, 3, 7⟩)]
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
private noncomputable def F140 : Nat := 0x4b78cb9cbc96a504fd642dad117cdd350eaa1b5cde8f23fa75c670fbec87d7a4d9bd94d71e627ca2adf43d93a199bffd99f2cd402418c273c57ed9d053fc2c0fbb3dae25af2a2e01e77df473d9eb01a0000000000000000000000000000000
private noncomputable def T140 : Nat := 7529536000000
private noncomputable def S140 : Nat := 2744000
private noncomputable def exps140 : List (Nat × Nat) := [(2, 12), (5, 6), (7, 6)]
private noncomputable def certs140 : List (Nat × Gap) := [(1,⟨rootShift (F140*1) 0x3aef811dc9e62328073fff95eb2 380 2, 494090, 1186551, 650451, 1562050⟩), (7,⟨rootShift (F140*7) 0x2c8d14ce13f4ef9de041366f88b 381 2, 2077262, 2440143, 1509371, 1773046⟩), (5,⟨rootShift (F140*5) 0x34b6ac94bde5779f4aef7d4fc4b 381 2, 890244, 1976615, 369035, 819371⟩), (35,⟨rootShift (F140*35) 0x27d903ca21350de5f6957448bbd 382 2, 1187449, 1220310, 2419164, 2486111⟩), (2,⟨rootShift (F140*2) 0x29ac7a05630305747db6ab177e7 380 2, 1429123, 2185790, 469801, 718543⟩), (14,⟨rootShift (F140*14) 0x3f013879fb5658a0efa9bede477 382 2, 605788, 2657595, 31643, 138818⟩), (10,⟨rootShift (F140*10) 0x25462cf3f63f40051574d8f886f 381 2, 365975, 392168, 2422382, 2595753⟩), (70,⟨rootShift (F140*70) 0x70b4d3b4397163e02e5b7f73fda 383 2, 87948, 492241, 446965, 2501643⟩)]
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
private noncomputable def F141 : Nat := 0x3aa5ecf12ee5f75817c9345935a6d85fffcce3f2d331a313e5899e6229260f9b30af808c2ab8c8562b7af0732057dac9ea1e31fb0a09c52e3b202ab9471312bb478ef6eee4e813fc00876ba266a7888399d320000000000000000000000000000000000
private noncomputable def T141 : Nat := 19881
private noncomputable def S141 : Nat := 141
private noncomputable def exps141 : List (Nat × Nat) := [(3, 2), (47, 2)]
private noncomputable def certs141 : List (Nat × Gap) := [(1,⟨rootShift (F141*1) 0x216d9da4847987ea5cffbf7874d0 397 2, 72, 127, 55, 97⟩), (47,⟨rootShift (F141*47) 0x4e041ad9151848b4da6d6d4171e7 400 2, 1, 13, 10, 129⟩), (3,⟨rootShift (F141*3) 0x26997bcab494df7b69e7d5447632 398 2, 1, 8, 17, 135⟩), (141,⟨rootShift (F141*141) 0x5a15ccdd4a769680553745074915 401 2, 5, 48, 12, 115⟩)]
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
private noncomputable def F142 : Nat := 0x2013274f417ca0d45717d5c3689dee60d71a21eee83fbb2a9ef6d9380955d6360cc9c90e75df28198c8dd934ef49834133c3da14bcd5c0771f31f388e4662476700edb50e42951856417953983c2fd9519801770000000000000000000000000000000000
private noncomputable def T142 : Nat := 20164
private noncomputable def S142 : Nat := 142
private noncomputable def exps142 : List (Nat × Nat) := [(2, 2), (71, 2)]
private noncomputable def certs142 : List (Nat × Gap) := [(1,⟨rootShift (F142*1) 0x5a676f6923ee3bd578549bb8347a 401 2, 3, 86, 2, 57⟩), (71,⟨rootShift (F142*71) 0xaba9ed529010248ce7ffa77f86f4 404 2, 110, 139, 19, 24⟩), (2,⟨rootShift (F142*2) 0x7fd9c28b3b4a47465c7fe0257c6f 402 2, 85, 142, 3, 5⟩), (142,⟨rootShift (F142*142) 0xf2c4ed1077a571c4e863d7d7bd4d 405 2, 15, 16, 121, 129⟩)]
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
private noncomputable def F143 : Nat := 0x11aac61257104f85f73e8e1b36932f864a9eb3a44a9c2aa535d319615ad9275c2617c2b00c81527a9aa62ff271904bae4aa375126a5c8fbeed92fb6d7fd16f8d6eac6f58b9329e6290559ae4be1600fd743a463240000000000000000000000000000000000
private noncomputable def T143 : Nat := 20449
private noncomputable def S143 : Nat := 143
private noncomputable def exps143 : List (Nat × Nat) := [(11, 2), (13, 2)]
private noncomputable def certs143 : List (Nat × Gap) := [(1,⟨rootShift (F143*1) 0xf39f605902dd4931e4d03f4235c9 405 2, 76, 97, 105, 134⟩), (13,⟨rootShift (F143*13) 0x87233226c2d95f58675ef0dacd74 406 2, 4, 71, 7, 124⟩), (11,⟨rootShift (F143*11) 0x92e8f168e9c787671dde88b22c93 406 2, 6, 7, 121, 141⟩), (143,⟨rootShift (F143*143) 0x145f6c0945648f4958699a13e08f0 408 2, 80, 83, 107, 111⟩)]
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
private noncomputable def F144 : Nat := 0xe809eeee330e3debfbed5d23b2196b806a890f4f2455f3b551160fe0ba33a87f1449ec6207ed15f2f5fe0e0969993fd76f067b401c617e5ce25cd9bf96e0937e438a56d32fdfcf5db952c60f9ab9a9250bad130000000000000000000000000000
private noncomputable def T144 : Nat := 15407021574586368
private noncomputable def S144 : Nat := 124125023
private noncomputable def exps144 : List (Nat × Nat) := [(2, 30), (3, 15)]
private noncomputable def certs144 : List (Nat × Gap) := [(1,⟨rootShift (F144*1) 0x867250bf7425842be5362c9117e 388 2, 4328708, 32609439, 14272747, 107520829⟩), (3,⟨rootShift (F144*3) 0x9b3ed8ebbe056742082faaff00b 389 2, 42962431, 87858313, 33325048, 68149833⟩), (2,⟨rootShift (F144*2) 0xbe22d934dd8449c68252601f45b 389 2, 33116264, 56009283, 40859395, 69105181⟩), (6,⟨rootShift (F144*6) 0xdb8cdfac7bf989bf0128122815f 390 2, 5061499, 6933501, 86309846, 118231655⟩)]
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
private noncomputable def F145 : Nat := 0x5797eabe2bec8eccfee498b70500d99b309294cd4f1340dec48d5711eb893ddb67a6820e0ce5ad134e449ae4d7b26e822505f7633a63988dd07ff1caf2249c3a9f206894a0f81aff494e7fb88c0bde1bd345412d98400000000000000000000000000000000000
private noncomputable def T145 : Nat := 21025
private noncomputable def S145 : Nat := 145
private noncomputable def exps145 : List (Nat × Nat) := [(5, 2), (29, 2)]
private noncomputable def certs145 : List (Nat × Gap) := [(1,⟨rootShift (F145*1) 0x36b4b62d3fb579a9606d87e4cc887 412 2, 23, 101, 18, 79⟩), (29,⟨rootShift (F145*29) 0x28a2704b305c90d98b469e77f5f48 414 2, 33, 59, 80, 143⟩), (5,⟨rootShift (F145*5) 0x30ee31e3cbd66d7acedc517ef0c4d 413 2, 92, 121, 73, 96⟩), (145,⟨rootShift (F145*145) 0x48b072ad5af63d39414978ea94860 415 2, 10, 19, 69, 131⟩)]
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
private noncomputable def F146 : Nat := 0x31460da19ed4ed1faf775f5bb87394b5ef741986ea992e0bc751ba0df6cdb73dcfc057e2a83a447658a6b0254aad84347bda9f9478194ca1791a0ded04c60859470f97fae534fd98fd2ce07d8122d015feb394b2dc4f200000000000000000000000000000000000
private noncomputable def T146 : Nat := 21316
private noncomputable def S146 : Nat := 146
private noncomputable def exps146 : List (Nat × Nat) := [(2, 2), (73, 2)]
private noncomputable def certs146 : List (Nat × Gap) := [(1,⟨rootShift (F146*1) 0x48f08138626168106e32024149a66 415 2, 14, 113, 15, 121⟩), (73,⟨rootShift (F146*73) 0x444b9c6c8b9b1678e3fc70fa59e9a 418 2, 35, 59, 54, 91⟩), (2,⟨rootShift (F146*2) 0x6726e8d3f867ed35b7d900104ff24 416 2, 104, 145, 33, 46⟩), (146,⟨rootShift (F146*146) 0xc12b1ea34e6b9befacc414cf9f035 419 2, 3, 82, 4, 109⟩)]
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
private noncomputable def F147 : Nat := 0x309b0468450eeeabc8adb7fec81fa76a1fcccf9375153391f9896cb1e0d269e87520046dc239a4aab75688d18fbd5f556de3af024467c3115e91c1fce3e79c61978b809b530c31a96e692f6d505d56a42aee895eeab0800000000000000000000000000000000000
private noncomputable def T147 : Nat := 3176523
private noncomputable def S147 : Nat := 1782
private noncomputable def exps147 : List (Nat × Nat) := [(3, 3), (7, 6)]
private noncomputable def certs147 : List (Nat × Gap) := [(1,⟨rootShift (F147*1) 0x4970660cef540bd86ef33a614be86 415 2, 688, 1683, 251, 614⟩), (7,⟨rootShift (F147*7) 0x6f0787f2dd5343337e8f6c6649667 417 2, 129, 224, 1013, 1759⟩), (3,⟨rootShift (F147*3) 0x54ccd496c2cdc152d46a575341380 416 2, 16, 505, 41, 1294⟩), (21,⟨rootShift (F147*21) 0x401a555354df895298b19c82da9f3 417 2, 1181, 1376, 751, 875⟩)]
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
private noncomputable def F148 : Nat := 0x1b88c926cdabc1dd1a36e16fc0bda630afcb56ee17f8b1c00fec9013a3a25a72712e36af82d41396c9422c4ae2513f67f742b259e0b1140584464ddf9d95b30e451dd632926781e98b74788fbec96d252e98cd6502c7d3180000000000000000000000000000000000
private noncomputable def T148 : Nat := 3241792
private noncomputable def S148 : Nat := 1800
private noncomputable def exps148 : List (Nat × Nat) := [(2, 6), (37, 3)]
private noncomputable def certs148 : List (Nat × Gap) := [(1,⟨rootShift (F148*1) 0xc325bc7115216550e6164e0ef4207 419 2, 743, 1417, 603, 1150⟩), (37,⟨rootShift (F148*37) 0x805401409988103ae30a4ad4bf938 421 2, 1703, 1708, 1022, 1025⟩), (2,⟨rootShift (F148*2) 0x89fd743756920e60b9ab4d089c540 419 2, 183, 1688, 125, 1153⟩), (74,⟨rootShift (F148*74) 0xb57bc038f97ab75169f2e7b47ac00 422 2, 239, 457, 808, 1545⟩)]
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

private noncomputable def F149 : Nat := 0x55201f820b12e5d6042f736e732d526fbd3cf1bd0ff449e8fc3b285df780cb08979113e914c4909fc82ea8d7733797baf81b1f4c85fcf51a1e352a79393cf4163a06825b5148294f7bb8114ac7a2d38357d33fe02d5cafcacee000000000000000000000000000000000000
private noncomputable def T149 : Nat := 149
private noncomputable def S149 : Nat := 12
private noncomputable def exps149 : List (Nat × Nat) := [(149, 1)]
private noncomputable def certs149 : List (Nat × Gap) := [(1,⟨rootShift (F149*1) 0x377e45bb11f5a6274d6c3c08f8e5da 430 2, 1, 8, 1, 7⟩), (149,⟨rootShift (F149*149) 0x48bd2bbfd62b48a881af2720d5b0a6 433 2, 1, 4, 3, 11⟩)]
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
private noncomputable def F150 : Nat := 0x2cd6157a35ab701a7c98ef96f343c12112fe4f728a02ad35ba5ef78d7a197a5a38082584d87a41f1bf88afa8c3d1736fb8b89a1c6a0d186cb7941baedafeb8d2c5577e348e360527052d487dc7be3854ff7a7a150073900000000000000000000000000000000000
private noncomputable def T150 : Nat := 11390625000000
private noncomputable def S150 : Nat := 3375000
private noncomputable def exps150 : List (Nat × Nat) := [(2, 6), (3, 6), (5, 12)]
private noncomputable def certs150 : List (Nat × Gap) := [(1,⟨rootShift (F150*1) 0x4c76b450eb3db2e45e269d0df9f01 415 2, 2431771, 3115985, 1562404, 2002009⟩), (5,⟨rootShift (F150*5) 0x446425d885c753af3c422386aa547 416 2, 3100523, 3156854, 603251, 614211⟩), (3,⟨rootShift (F150*3) 0x584aebf217af389b9c83a99a834de 416 2, 544949, 2400739, 291581, 1284542⟩), (15,⟨rootShift (F150*15) 0x4ef8aaf06f3ae86dafe165c89efc1 417 2, 627309, 735592, 2426497, 2845347⟩), (2,⟨rootShift (F150*2) 0x6c22cff8760dd46b532d14d167ac4 416 2, 751309, 1371121, 1305622, 2382729⟩), (10,⟨rootShift (F150*10) 0x60b842974131d1d3eb68188366a25 417 2, 381880, 1525643, 838427, 3349587⟩), (6,⟨rootShift (F150*6) 0x7cdd5bbdcb314535e2be1f770952c 417 2, 1885699, 3090848, 530060, 868821⟩), (30,⟨rootShift (F150*30) 0x6faeaf897a8e474ca36f0c630e0b2 418 2, 107049, 1367303, 234884, 3000099⟩)]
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
private noncomputable def F151 : Nat := 0x1d07da7ecb62cbddc2a166afb4cb7ed3175b5eb8e806e18cb2b4f4be3bbe2e3dc8207bf84713210a5db6d998a9ccff80c548cfe68ad9ca5e8e3945a223632785ec7de448c0724a0699433ff5aea1297e14dd8d12a5b851fb7c19284000000000000000000000000000000000000
private noncomputable def T151 : Nat := 151
private noncomputable def S151 : Nat := 12
private noncomputable def exps151 : List (Nat × Nat) := [(151, 1)]
private noncomputable def certs151 : List (Nat × Gap) := [(1,⟨rootShift (F151*1) 0xbe0d310b8670004df70c53f60a5484 437 2, 11, 12, 1, 1⟩), (151,⟨rootShift (F151*151) 0x1eeeae6065482142762653616ea257a 441 2, 0, 1, 1, 12⟩)]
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
private noncomputable def F152 : Nat := 0x51ce3ef111f05dc0958a0cf1c5ecf627fcd81e23c58d8c8f1fa062766992715bdf36ec651b70173c601f8b6bfa9fb8221eca6a63b9cdbb81f518f878fb19deee77a02f4e386bf845a7123a2f7019f7972a301d1324628a3b9be0a0000000000000000000000000000000000
private noncomputable def T152 : Nat := 533794816
private noncomputable def S152 : Nat := 23104
private noncomputable def exps152 : List (Nat × Nat) := [(2, 12), (19, 4)]
private noncomputable def certs152 : List (Nat × Gap) := [(1,⟨rootShift (F152*1) 0x389baa3491d78a2637729ef58b5a9a 430 2, 25, 191, 3011, 23004⟩), (19,⟨rootShift (F152*19) 0x67e4ed6cabcc056bb3303497d063e8 432 2, 2046, 3229, 14533, 22936⟩), (2,⟨rootShift (F152*2) 0x2807278d14c310b8a1daff6aad7fac 430 2, 5906, 15973, 2931, 7927⟩), (38,⟨rootShift (F152*38) 0x4976de24f08b4efdd89b060766c190 432 2, 455, 4318, 2022, 19189⟩)]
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
private noncomputable def F153 : Nat := 0x1c76c40dddab87066bea11b8b0372afefaa740e350a8f2ee47212ac1c258b8e1aa39a3186a84fe2211d926cca5a79bc6d6b6df32d08ed9401716a834f012eaca2707b2dea9d05efa3b862502f3b9cdd92d619351add8e31949324a0000000000000000000000000000000000000
private noncomputable def T153 : Nat := 3581577
private noncomputable def S153 : Nat := 1892
private noncomputable def exps153 : List (Nat × Nat) := [(3, 6), (17, 3)]
private noncomputable def certs153 : List (Nat × Gap) := [(1,⟨rootShift (F153*1) 0xbfef2c87b180be6c4d5fc19cb9ff6e 437 2, 1217, 1824, 405, 607⟩), (17,⟨rootShift (F153*17) 0x174683db1ba45a0105683e1f1bd95f7 439 2, 285, 1526, 206, 1103⟩), (3,⟨rootShift (F153*3) 0xdda0696c43e5385a266b84185c6b07 438 2, 3, 250, 22, 1833⟩), (51,⟨rootShift (F153*51) 0x1ae04cf0da367e384c186ef06fb453f 440 2, 1093, 1463, 836, 1119⟩)]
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
private noncomputable def F154 : Nat := 0x1be9bc50fc7c7e8beaf7d61e40c74e516987c0a9b75d0975a22cb8a6cd7c1e48327ec668440f6f901ba752f8c47a55836f99055d13bf746014fecb10d3c3e88948b1d4b4ba5051017aeb2f08d56641268f4e3b56375a4444fd67664000000000000000000000000000000000000
private noncomputable def T154 : Nat := 562448656
private noncomputable def S154 : Nat := 23716
private noncomputable def exps154 : List (Nat × Nat) := [(2, 4), (7, 4), (11, 4)]
private noncomputable def certs154 : List (Nat × Gap) := [(1,⟨rootShift (F154*1) 0xc1d1ad774e83ec7f5ebfb68fc9421f 437 2, 995, 4244, 5024, 21429⟩), (11,⟨rootShift (F154*11) 0x1d382576d147a657903c949af1990b9 439 2, 7101, 8978, 12719, 16081⟩), (7,⟨rootShift (F154*7) 0x92837050d447dc9498a03f9e8c7a4e 438 2, 815, 18741, 611, 14050⟩), (77,⟨rootShift (F154*77) 0x1616758a55deb1ed9e1a0cfc3eab3a9 440 2, 6362, 8203, 17759, 22898⟩), (2,⟨rootShift (F154*2) 0x890cff0d71fba03932356ff29dd6d7 437 2, 6997, 7649, 16473, 18008⟩), (22,⟨rootShift (F154*22) 0x14a9431fd2172ba74ee918788efbb65 439 2, 14509, 18853, 7171, 9318⟩), (14,⟨rootShift (F154*14) 0x19e670e9da89d65c07972c5dbc8347b 439 2, 17286, 21947, 1973, 2505⟩), (154,⟨rootShift (F154*154) 0x1f3c9ce0e4f51ba5e6e87b86e41eb49 441 2, 5003, 13120, 7723, 20253⟩)]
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
private noncomputable def F155 : Nat := 0x609886712931cf7024d34f9f2588a60681043d6c2b80157b5a9c439e107b3d902cb911676ab59d2cac66013b86aeb92c68c53f1d25902bfcd0c65a2913c6e9725a14a031e5da84f820bcba94c605b60bbaa62e2fe78686b11fae55e4c2c0000000000000000000000000000000000000
private noncomputable def T155 : Nat := 24025
private noncomputable def S155 : Nat := 155
private noncomputable def exps155 : List (Nat × Nat) := [(5, 2), (31, 2)]
private noncomputable def certs155 : List (Nat × Gap) := [(1,⟨rootShift (F155*1) 0x683051fb956ff27c49181f629455e30 448 2, 38, 63, 73, 121⟩), (31,⟨rootShift (F155*31) 0x4ad9f5e5863bfc8b472d787306ce7ff 450 2, 63, 89, 80, 113⟩), (5,⟨rootShift (F155*5) 0x5d3072cf35fae46d5ba47d7a0ba8f1a 449 2, 8, 71, 15, 133⟩), (155,⟨rootShift (F155*155) 0x85e5f50269f7ea950bb34a86227621e 451 2, 9, 49, 25, 136⟩)]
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
private noncomputable def F156 : Nat := 0x1a56c5dd4f80f5814d58925f8db257b81a7a2e678c2f1d0bf9bd1a4dead3cc05aa758bb5d5b5a5b96bc22ea4f5d41966ca8c5849cbfe05b08fe709eebe9c29a201d778bf7433f05e888f3ec1f295da9ec13562cbf046295d3f69149500000000000000000000000000000000000
private noncomputable def T156 : Nat := 14412774445056
private noncomputable def S156 : Nat := 3796416
private noncomputable def exps156 : List (Nat × Nat) := [(2, 12), (3, 6), (13, 6)]
private noncomputable def certs156 : List (Nat × Gap) := [(1,⟨rootShift (F156*1) 0xc786cb5c96ca9a39cc3ee0202bfac6 437 2, 879217, 3745926, 593421, 2528285⟩), (13,⟨rootShift (F156*13) 0x1bab5ab47e18ca44c1b337d2bf6c1c0 439 2, 3464383, 3495604, 2109411, 2128421⟩), (3,⟨rootShift (F156*3) 0xe664b61c7bf633b391ac17fb548d9d 438 2, 165832, 475065, 1272081, 3644177⟩), (39,⟨rootShift (F156*39) 0x1ff3272dd1e721045b936c4ee692492 440 2, 209644, 2260723, 265839, 2866709⟩), (2,⟨rootShift (F156*2) 0x8d16297119b271d2d8b7cb05f77e39 437 2, 1238713, 2032965, 1732929, 2844068⟩), (26,⟨rootShift (F156*26) 0x1390b0184d3799bbe1972d79b426a2b 439 2, 562429, 1791908, 977500, 3114331⟩), (6,⟨rootShift (F156*6) 0xa2e9a9355be46eac3ecdb10242c04e 438 2, 410336, 1470687, 654527, 2345893⟩), (78,⟨rootShift (F156*78) 0x169788da4cf040d6d8f2835fa053408 440 2, 1242445, 1403461, 3262591, 3685410⟩)]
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
private noncomputable def F157 : Nat := 0x1594292c26e6562e89d83cfae3dbc3629adba8b5985d06fe8356b1977f2793ad876b620eaa3aaf0efb9981ce64701b8e8f0df8978d9ef9a1543290328a3c9fe8da3648a5fb14727364fa509a57b74504156cbf30465b977a38d5453ce662e1a500000000000000000000000000000000000000
private noncomputable def T157 : Nat := 157
private noncomputable def S157 : Nat := 12
private noncomputable def exps157 : List (Nat × Nat) := [(157, 1)]
private noncomputable def certs157 : List (Nat × Gap) := [(1,⟨rootShift (F157*1) 0x371c0adac0156f151a91fb35b6699c5e 459 2, 7, 11, 2, 3⟩), (157,⟨rootShift (F157*157) 0x232f8e0ce4012692f749bc1a31ee5a72 462 2, 11, 12, 1, 1⟩)]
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
private noncomputable def F158 : Nat := 0x157132a226a74f27c34d25e919814226080e1deb88d118c5d04790100e8d66ff1048ad96ac6470618559587a7401388c0949d4fe4a4b5606623f348cf44c7187c8a0e07e0b50445bfb05b14ed58a5ce20853c13812107af972cd708be82b2abf80000000000000000000000000000000000000
private noncomputable def T158 : Nat := 24964
private noncomputable def S158 : Nat := 158
private noncomputable def exps158 : List (Nat × Nat) := [(2, 2), (79, 2)]
private noncomputable def certs158 : List (Nat × Gap) := [(1,⟨rootShift (F158*1) 0x3748e6b2067a7c2ea46ce1c13ede7523 459 2, 43, 105, 34, 83⟩), (79,⟨rootShift (F158*79) 0x31c29b353c1f7703087a2fd42b1420df 462 2, 107, 137, 25, 32⟩), (2,⟨rootShift (F158*2) 0x27179cc4e5d394a4bef9448cd06f335a 459 2, 47, 96, 71, 145⟩), (158,⟨rootShift (F158*158) 0x232f8e0ce4012692f749bc1a31ee5a72 462 2, 130, 139, 29, 31⟩)]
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

private noncomputable def F159 : Nat := 0xd268e9365d845a74136a2d92668dc1dd0c3a0634c230ed0de0db37fc8eccf988ecac337b45877bdd29d29352a03aac18eda96fb745b89908b4ca6a50a0e614d43acee4fb7fec9b9515ff1b33134617802be08b0e774d311978a868f5d8f67c70200000000000000000000000000000000000000
private noncomputable def T159 : Nat := 25281
private noncomputable def S159 : Nat := 159
private noncomputable def exps159 : List (Nat × Nat) := [(3, 2), (53, 2)]
private noncomputable def certs159 : List (Nat × Gap) := [(1,⟨rootShift (F159*1) 0x234c03ccd3b18c36a65d39c93485cbab 462 2, 55, 116, 46, 97⟩), (53,⟨rootShift (F159*53) 0x4d9312d20aaf9ce33378b2b36a87ce34 465 2, 15, 16, 136, 145⟩), (3,⟨rootShift (F159*3) 0x5183c84c117fa87d5479c7e7cbc2b589 463 2, 36, 121, 25, 84⟩), (159,⟨rootShift (F159*159) 0x5993486afa4b514ed014df32a0315956 466 2, 91, 127, 43, 60⟩)]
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
private noncomputable def F160 : Nat := 0x35319690c1d8a02cf9fb6f294dfdec8f0c6c16b05fc1d3afbcda321aa2696e622afa69b2814dc394e0f33b29d3af3b778bda57548bd3e9e227023c5391d235dc15a2ccb9bc0ec21c41be754d49e5dc0376536b3e95f6a7ee2716522ddf01047b5d00000000000000000000000000000000
private noncomputable def T160 : Nat := 16777216000000
private noncomputable def S160 : Nat := 4096000
private noncomputable def exps160 : List (Nat × Nat) := [(2, 30), (5, 6)]
private noncomputable def certs160 : List (Nat × Gap) := [(1,⟨rootShift (F160*1) 0x8c66a052bc3ab1e519156302797f17b 451 2, 48371, 3428602, 12078, 856105⟩), (5,⟨rootShift (F160*5) 0xfb281fde961ac894e926d1a53b1e93f 453 2, 757980, 1668349, 1576369, 3469661⟩), (2,⟨rootShift (F160*2) 0xc68e8cadd81567d24ca4808c237461d 452 2, 1306692, 4050401, 36065, 111792⟩), (10,⟨rootShift (F160*10) 0xb19839c2f3fe207866dd1c4e843d5c8 453 2, 2933453, 3827085, 238433, 311068⟩)]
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
private noncomputable def F161 : Nat := 0x50a9bacd593a678fbaf9532c85cb82ab1af61792c219c5334f0bf728702b742188608bdb6e434356815699975a1126ac363c0fce7ddfa1bdeb4d4d9da1c4f31d2a3ff022b1124e0d15ae8cdbaf63577dfed54dd4a4f1fad2d96ef0d719716b31a094000000000000000000000000000000000000000
private noncomputable def T161 : Nat := 25921
private noncomputable def S161 : Nat := 161
private noncomputable def exps161 : List (Nat × Nat) := [(7, 2), (23, 2)]
private noncomputable def certs161 : List (Nat × Gap) := [(1,⟨rootShift (F161*1) 0xe407c84e34700f98a3fc84b1a67ffe89 470 2, 11, 49, 31, 138⟩), (23,⟨rootShift (F161*23) 0x17c61895cac32173f2eab03dbf0749f32 472 2, 45, 143, 17, 54⟩), (7,⟨rootShift (F161*7) 0x158bfe32c0a47cf5cc49b1902c84a20a4 471 2, 5, 94, 4, 75⟩), (161,⟨rootShift (F161*161) 0x11f8a7fa34c3edcf80238168c3c68a339 473 2, 12, 17, 113, 160⟩)]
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
private noncomputable def F162 : Nat := 0xc6f371da0927760ff05164811ea1d4a6586f043d6f87647c316870fd3e0a600e1ba81121465004025186a6778fe5722bba3ecf1e5c3d36e5302eeb7491823286bc90a71e3a7d4f3534c580c8773d1979b4ff8b094ed0caed784215d710e41b89400000000000000000000000000000000000000
private noncomputable def T162 : Nat := 111577100832
private noncomputable def S162 : Nat := 334031
private noncomputable def exps162 : List (Nat × Nat) := [(2, 5), (3, 20)]
private noncomputable def certs162 : List (Nat × Gap) := [(1,⟨rootShift (F162*1) 0x244c97c7ba8570e483fe144d989f5803 462 2, 51472, 295965, 12869, 73997⟩), (3,⟨rootShift (F162*3) 0x53d452f393e26554c0361174f38eb3b5 463 2, 160231, 190401, 143868, 170957⟩), (2,⟨rootShift (F162*2) 0x66ab6bfaa308782eeaed6ccc68fb97bc 463 2, 74179, 146533, 113565, 224336⟩), (6,⟨rootShift (F162*6) 0x768d7b362672e99bfd8850c04b7f34b9 464 2, 54313, 231180, 74462, 316943⟩)]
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
private noncomputable def F163 : Nat := 0x14307602be5b7f13602a4c216accb88a80cb3fbd1f8c56fde2c2ac2d0ade8f27c601b63e0f6d24788eb2bd00bd2612e73379e99cc5e4acc02f6703646f732de17e03fe63fcbc53637ec1fc0c8edc078a2fadf922445afa927751e052624fcf986d10824fa8000000000000000000000000000000000000000
private noncomputable def T163 : Nat := 163
private noncomputable def S163 : Nat := 12
private noncomputable def exps163 : List (Nat × Nat) := [(163, 1)]
private noncomputable def certs163 : List (Nat × Gap) := [(1,⟨rootShift (F163*1) 0x71f2dd1b75e072a852272b57b46810bce 481 2, 5, 6, 6, 7⟩), (163,⟨rootShift (F163*163) 0x8ecd6a04201bc72cb 484 3, 8, 9, 9, 10⟩)]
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
private noncomputable def F164 : Nat := 0x1f52a5ba3e53c721de24affbcd7164f862b29350f8c0257f8989667f727b407a9f7a342c81517558cffd17381f8452530d9dec30e77cab28a4eabf5c9ee62b771f2fc575d0994a65ab88074596375d7a4123d77fa23edf5d5f6bafc91123f3a55ce95647800000000000000000000000000000000000000
private noncomputable def T164 : Nat := 4410944
private noncomputable def S164 : Nat := 2100
private noncomputable def exps164 : List (Nat × Nat) := [(2, 6), (41, 3)]
private noncomputable def certs164 : List (Nat × Gap) := [(1,⟨rootShift (F164*1) 0x2dbdcbf55248e5cc55126fb29cfe9a569 477 2, 1073, 1727, 484, 779⟩), (41,⟨rootShift (F164*41) 0x724c3543212e07e1a0f9f4ab18c2f7338 480 2, 164, 481, 641, 1880⟩), (2,⟨rootShift (F164*2) 0x205813a01511aa85eb4ac545eafdca1e6 477 2, 1038, 1751, 725, 1223⟩), (82,⟨rootShift (F164*82) 0x50d2176ed6cecfee4b88c202c2bddfc34 480 2, 199, 1801, 219, 1982⟩)]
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
private noncomputable def F165 : Nat := 0x1ec1bc5015129c1a35d69576e800383a64398008b610333cbe9ecd8db03ba091b798de55fc3379918638bad2c6ebfd85b3c7be6309c427e5c4163e361cdc2a2d79a2b691b288850e2755c52a3f21fe1a5a87c3c54b398614c113ac9b3edbbf73a6a67860000000000000000000000000000000000000000
private noncomputable def T165 : Nat := 741200625
private noncomputable def S165 : Nat := 27225
private noncomputable def exps165 : List (Nat × Nat) := [(3, 4), (5, 4), (11, 4)]
private noncomputable def certs165 : List (Nat × Gap) := [(1,⟨rootShift (F165*1) 0x2e290fc5b72e70dcc5c8cfde87935cb7e 477 2, 2975, 7506, 8621, 21751⟩), (11,⟨rootShift (F165*11) 0x6f57d3388a405da06a5aaaece2655784f 479 2, 3817, 14118, 3661, 13541⟩), (5,⟨rootShift (F165*5) 0x294980501a90b613c5026ec0fdebbff7f 478 2, 1845, 20983, 952, 10827⟩), (55,⟨rootShift (F165*55) 0x639698a0969cc09e485bd19385e04ef4c 480 2, 18215, 26222, 10833, 15595⟩), (3,⟨rootShift (F165*3) 0x354d2adafb063d44af432b1463e4d9d2a 478 2, 311, 901, 9087, 26326⟩), (33,⟨rootShift (F165*33) 0x4048b0eadcfa88668ef5cf161572eafcb 479 2, 13785, 26882, 12683, 24733⟩), (15,⟨rootShift (F165*15) 0x5f5937ae500510238dddb27799a0fc3e2 479 2, 639, 2177, 7523, 25630⟩), (165,⟨rootShift (F165*165) 0x72fe9fbbbbeb3083c8fb7ad7d8e99e2c0 481 2, 2914, 4187, 16415, 23586⟩)]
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
private noncomputable def F166 : Nat := 0x82f812ddeeed78f7f20146e2414267c27d23fb09d461d9d811d185cd862a50f8f74090e08e131000c144d642e1c3b9f747bcd620fe41808a5c1481be1d7b3c3dc2a30affd48d8a4d4b09e2892223f8d215e3240a5081998e433c5782d0a45c6e414103dd86c10000000000000000000000000000000000000000
private noncomputable def T166 : Nat := 27556
private noncomputable def S166 : Nat := 166
private noncomputable def exps166 : List (Nat × Nat) := [(2, 2), (83, 2)]
private noncomputable def certs166 : List (Nat × Gap) := [(1,⟨rootShift (F166*1) 0xb2f4ab65eea115227 488 3, 10, 81, 11, 89⟩), (83,⟨rootShift (F166*83) 0x13a4980135d0221214 491 3, 39, 44, 125, 141⟩), (2,⟨rootShift (F166*2) 0xfd14e608a6d5ecdc1 489 3, 107, 142, 52, 69⟩), (166,⟨rootShift (F166*166) 0x1bc78168e8a12bea15 492 3, 92, 149, 21, 34⟩)]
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
private noncomputable def F167 : Nat := 0x371196ced90a51b120fd9171fa388fe8c2e634f9ee10f4bcddddfd269ebda2f3eed661eaab3cfbe6914395a73735701d7d65e278f76842b02d1f8f5d941d652067ead60bf9bb537ae7e13404711ee80b35bbf5936641be34d53d4b3bbd025bed4be7fa44113cfea40000000000000000000000000000000000000000
private noncomputable def T167 : Nat := 167
private noncomputable def S167 : Nat := 12
private noncomputable def exps167 : List (Nat × Nat) := [(167, 1)]
private noncomputable def certs167 : List (Nat × Gap) := [(1,⟨rootShift (F167*1) 0x113fadd24e84bb18ea 495 3, 1, 2, 6, 11⟩), (167,⟨rootShift (F167*167) 0x2ab641872329fc348b 499 3, 1, 8, 1, 7⟩)]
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
private noncomputable def F168 : Nat := 0x2ad5309b54180d1051ca12ea4e4a6ab134a12621475358c7c57dcc36bbe606cdde9c8cfb32ca794d4a86eab618c51de71f077a8eb11a6e866dfd3b347cf75f671249253ef2ecb10ea41c7f74c3d53a417bf9fb473f709839c6c3191ea3d8e5575bf26a781600000000000000000000000000000000000
private noncomputable def T168 : Nat := 634562281237118976
private noncomputable def S168 : Nat := 796594176
private noncomputable def exps168 : List (Nat × Nat) := [(2, 24), (3, 8), (7, 8)]
private noncomputable def certs168 : List (Nat × Gap) := [(1,⟨rootShift (F168*1) 0x138ed1829b53c607c88a32943e8d0c6d7 473 2, 409584834, 627886837, 181606825, 278400286⟩), (7,⟨rootShift (F168*7) 0x3b2332215ba9559eb267df0013f72e327 475 2, 154878287, 679023580, 63686408, 279216497⟩), (3,⟨rootShift (F168*3) 0x1695603b0d63783615eb2db8d1826b4ed 474 2, 169902311, 499353254, 215000597, 631899867⟩), (21,⟨rootShift (F168*21) 0x22249e688db0dcb9b899401c468e606c1 475 2, 38088293, 447324237, 57841462, 679313401⟩), (2,⟨rootShift (F168*2) 0x1ba8b5e24e8c8c2f5c764e6764509e2b3 474 2, 97465190, 609969793, 48721437, 304915066⟩), (14,⟨rootShift (F168*14) 0x29d1072cc8a56a55c71c3ace0f1456ef5 475 2, 561501457, 570051739, 478614689, 485902810⟩), (6,⟨rootShift (F168*6) 0x3fe0334e8622b0187803d7ef8e130d055 475 2, 43450317, 294100514, 102867659, 696276425⟩), (42,⟨rootShift (F168*42) 0x30491a042d98aec5c6b2c92b5421f1209 476 2, 77313990, 81103171, 741621151, 777968218⟩)]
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

private noncomputable def F169 : Nat := 0x1d03ebe1fc9679bc366bc1d38dcd1c21e8d84b5fd716db6983353bce76cb126f86cda6214c9bdce0e84ecd59e996cf5789b9a4d3a8d19685ac1534a75827f317309976db4f500c0607059e999237c8ccfbbc3a0bc7749006aef841c15c3dd1e5af086b70b5da19662e00000000000000000000000000000000000000000
private noncomputable def T169 : Nat := 2197
private noncomputable def S169 : Nat := 46
private noncomputable def exps169 : List (Nat × Nat) := [(13, 3)]
private noncomputable def certs169 : List (Nat × Gap) := [(1,⟨rootShift (F169*1) 0x2f86845247f23cae3c 501 3, 17, 23, 20, 27⟩), (13,⟨rootShift (F169*13) 0x34b989e1d1f48a57e6 503 3, 5, 38, 2, 15⟩)]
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
private noncomputable def F170 : Nat := 0x35256032afc6249eea531f2958081d9bedc45cfa559f9aedb3902b8fd89619fde281b756fc84bf1f5221e5dfea1e9d324790fd6c7f7bfb47d141e512113ab04358cd10096ff167f7b1e0b268e9a45112ed3d9be455bb9a8472b780666057bdc0f9a93fabf1639a3c0000000000000000000000000000000000000000
private noncomputable def T170 : Nat := 835210000
private noncomputable def S170 : Nat := 28900
private noncomputable def exps170 : List (Nat × Nat) := [(2, 4), (5, 4), (17, 4)]
private noncomputable def certs170 : List (Nat × Gap) := [(1,⟨rootShift (F170*1) 0x118ed8204c4816f28e 495 3, 386, 2163, 5129, 28741⟩), (17,⟨rootShift (F170*17) 0x1108a3b1c868ce8e0e 497 3, 10446, 17953, 6451, 11087⟩), (5,⟨rootShift (F170*5) 0x1f689f2f9ba228dd48 497 3, 4591, 20475, 4056, 18089⟩), (85,⟨rootShift (F170*85) 0x3cf11910ad5be16857 499 3, 162, 3515, 1253, 27187⟩), (2,⟨rootShift (F170*2) 0x18d4ab70bc5e225a61 496 3, 5414, 7005, 17889, 23146⟩), (34,⟨rootShift (F170*34) 0x1816e01bd467997444 498 3, 5754, 28529, 191, 947⟩), (10,⟨rootShift (F170*10) 0x16359405d56208887a 497 3, 5213, 13401, 8495, 21838⟩), (170,⟨rootShift (F170*170) 0x2b17a4626922f111b0 499 3, 23703, 28840, 586, 713⟩)]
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
private noncomputable def F171 : Nat := 0x1729b7ee6d4e16a638612a54f3c81a8f97aae64dd7e639f8ad11373e42cc31e5bb9d3bd930d9465a89b3e84be144a919904a4f5e63d4b78595f80680cc4536b0b4f0792aa14905e5265d305d82a3716a8e94375e6a359e84b36128d93f2f2f205f404ac84a7c72bbf5c00000000000000000000000000000000000000000
private noncomputable def T171 : Nat := 5000211
private noncomputable def S171 : Nat := 2236
private noncomputable def exps171 : List (Nat × Nat) := [(3, 6), (19, 3)]
private noncomputable def certs171 : List (Nat × Gap) := [(1,⟨rootShift (F171*1) 0x35310b8b1fff901abb 503 3, 1, 457, 4, 1827⟩), (19,⟨rootShift (F171*19) 0x30cfdb89cc3fe3e0d0 505 3, 189, 590, 641, 2001⟩), (3,⟨rootShift (F171*3) 0x3d6b9bfafb82b71476 504 3, 112, 169, 1401, 2114⟩), (57,⟨rootShift (F171*57) 0x385cf935039c2e5ef1 506 3, 888, 935, 1247, 1313⟩)]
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
private noncomputable def F172 : Nat := 0xf4af1a5f8444ace8d887a0e1eb3e5b6e04c3f63154a021f025edc602b01f5837e15291c791cefd5aaf250c93d19a6adec49338c79654e0b32183e74bec2aa2cc4045e3d23ed1cfd88556cad6c26c1dd3e2d1c273fa62f98d8e7600646b024f7c85da1cff2fc17e4872e740000000000000000000000000000000000000000
private noncomputable def T172 : Nat := 5088448
private noncomputable def S172 : Nat := 2255
private noncomputable def exps172 : List (Nat × Nat) := [(2, 6), (43, 3)]
private noncomputable def certs172 : List (Nat × Gap) := [(1,⟨rootShift (F172*1) 0x20bb49dba767397e4d 506 3, 405, 826, 886, 1807⟩), (43,⟨rootShift (F172*43) 0x4fdd45b484e71b6f7c 509 3, 1511, 1999, 1093, 1446⟩), (2,⟨rootShift (F172*2) 0x5c9434f784a1a81d3b 507 3, 40, 41, 2161, 2215⟩), (86,⟨rootShift (F172*86) 0x70f1fb39f1f8a255b6 510 3, 7, 1214, 12, 2081⟩)]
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
private noncomputable def F173 : Nat := 0x4a36229ef3c107344ffa24acbd25e5e16e7c822986b3604312b4ed53fd3445b4d4bc17bc580a5829d2ca5be04e2c964547fd49d2d2a986b57c5c7e34f0250f67b44762809a73090aa2b2ea9da230240ced554ffac6732841adb2ec8ef4cf8fa51ba5bed6ea972ec1cfaf80927000000000000000000000000000000000000000000
private noncomputable def T173 : Nat := 173
private noncomputable def S173 : Nat := 13
private noncomputable def exps173 : List (Nat × Nat) := [(173, 1)]
private noncomputable def certs173 : List (Nat × Gap) := [(1,⟨rootShift (F173*1) 0xedbc586cb54abcd4cc 518 3, 0, 1, 1, 13⟩), (173,⟨rootShift (F173*173) 0x909902d25bae1f730c 521 3, 10, 13, 7, 9⟩)]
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
private noncomputable def F174 : Nat := 0x9fb760d3f47e59a7a737896cba0b8a592415d8a781a30a7edc1a6d2d62bb85836d9483e42a8f514c21aa44efd302da8e7dbc5dae171ed093632dc0408b4527e8903a18e2278a0533370ecf7929142bb1e8b548c9703c22070d9091c3c85597f23255a09020c0529751249a00000000000000000000000000000000000000000
private noncomputable def T174 : Nat := 916636176
private noncomputable def S174 : Nat := 30276
private noncomputable def exps174 : List (Nat × Nat) := [(2, 4), (3, 4), (29, 4)]
private noncomputable def certs174 : List (Nat × Gap) := [(1,⟨rootShift (F174*1) 0x5106b308ecb19625ff 510 3, 535, 1767, 8953, 29570⟩), (29,⟨rootShift (F174*29) 0x785e94a052e30ab832 513 3, 3217, 6310, 14243, 27937⟩), (3,⟨rootShift (F174*3) 0x5d8f9b2a319624e1dd 511 3, 9416, 12097, 17673, 22705⟩), (87,⟨rootShift (F174*87) 0x457ece6f6ed828cef6 513 3, 24171, 27752, 8066, 9261⟩), (2,⟨rootShift (F174*2) 0x72969b53d5b49a4cc1 511 3, 509, 28118, 389, 21489⟩), (58,⟨rootShift (F174*58) 0x551d32e9e4842c966d 513 3, 244, 23319, 79, 7550⟩), (6,⟨rootShift (F174*6) 0x422857d590eeda16bb 511 3, 6830, 8501, 20911, 26027⟩), (174,⟨rootShift (F174*174) 0x6247ffeafa50596032 514 3, 17276, 30129, 3613, 6301⟩)]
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
private noncomputable def F175 : Nat := 0x48f1b190b190ef50ef712715345469ccc57db7ab8791869de536d93dffe07095e8219cde4ad9cb0aec94e1b9d7ba1b72fc1660f8bbf8e4d2c0d28cd1ec1a29860a737d3ba8b4a57cf31c69d2bd35dd2ae42e5b2f9a3e2ed32905eafc0b0dab64c1a3dc0a061b57ade449d999a000000000000000000000000000000000000000000
private noncomputable def T175 : Nat := 5359375
private noncomputable def S175 : Nat := 2315
private noncomputable def exps175 : List (Nat × Nat) := [(5, 6), (7, 3)]
private noncomputable def certs175 : List (Nat × Gap) := [(1,⟨rootShift (F175*1) 0xefcac53c55dd423087 518 3, 151, 1677, 85, 944⟩), (7,⟨rootShift (F175*7) 0xb544096454b59e39fd 519 3, 1374, 2185, 205, 326⟩), (5,⟨rootShift (F175*5) 0xd679ff251980d6afd4 519 3, 1439, 2206, 409, 627⟩), (35,⟨rootShift (F175*35) 0xa221083d498b0ad0a9 520 3, 1814, 2239, 175, 216⟩)]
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
private noncomputable def F176 : Nat := 0x684d60acc596aa728eb0c7f00f302829bc134b16a4a603f8ad26d04720a786cfed06b87d733f27b5acc839005dc37761ca43a5bb27046309d03ede466a425813998755d1243549f9b7e9f2afd898c43f451c6af7dac3547361d4ec3cd1107ad4e4891fdf4bcc400b5287b6994e600000000000000000000000000000000000000
private noncomputable def T176 : Nat := 168874213376
private noncomputable def S176 : Nat := 410943
private noncomputable def exps176 : List (Nat × Nat) := [(2, 20), (11, 5)]
private noncomputable def certs176 : List (Nat × Gap) := [(1,⟨rootShift (F176*1) 0x64440fba46d8e7778e 514 3, 33941, 101637, 106020, 317479⟩), (11,⟨rootShift (F176*11) 0xf1d9b198517f3efef2 516 3, 271974, 288053, 141053, 149392⟩), (2,⟨rootShift (F176*2) 0x46e60f6fe95ab81765 514 3, 183023, 379767, 28772, 59701⟩), (22,⟨rootShift (F176*22) 0xab0397ba36010bb67e 516 3, 63915, 390196, 3841, 23449⟩)]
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
private noncomputable def F177 : Nat := 0x172b7db66421a13cb223ec772251423cff3b807ff5b062d39054d90664c45837b14b2a371d0d7fa8babaaebffdf57015c5e6bd0c3b71cc5dca5e52544a2b97165e37edd795f7d7898658f7f395abadc45a593b031901fd34eafcb2cb0f31db59222ac2546e15236d119fec78ac16e20000000000000000000000000000000000000000000
private noncomputable def T177 : Nat := 31329
private noncomputable def S177 : Nat := 177
private noncomputable def exps177 : List (Nat × Nat) := [(3, 2), (59, 2)]
private noncomputable def certs177 : List (Nat × Gap) := [(1,⟨rootShift (F177*1) 0x1a9781504a00a405dc3 529 3, 65, 146, 61, 137⟩), (59,⟨rootShift (F177*59) 0x37642fd6e4f7dd7f31e 532 3, 55, 82, 108, 161⟩), (3,⟨rootShift (F177*3) 0x1eb4a13d352c89ccf3f 530 3, 21, 122, 26, 151⟩), (177,⟨rootShift (F177*177) 0x3ff5de9211525021929 533 3, 116, 159, 27, 37⟩)]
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
private noncomputable def F178 : Nat := 0xfee07c013e3304c4090b5a5ee03ec609985d8db92145a81d3567832bd0b2605b4a1138ec1c43ae5cc1c5c10d767d402a7a3e11bfd1258778fca40ae8bea40070eec5fb222bdc02e522b9564b8fc716b0668a3dbcf3b934de4ba3245c6bbb5d2d37f06ebad3c184b5d16db05e89b7c390000000000000000000000000000000000000000000
private noncomputable def T178 : Nat := 31684
private noncomputable def S178 : Nat := 178
private noncomputable def exps178 : List (Nat × Nat) := [(2, 2), (89, 2)]
private noncomputable def certs178 : List (Nat × Gap) := [(1,⟨rootShift (F178*1) 0x201207711369c29f099 532 3, 111, 137, 47, 58⟩), (89,⟨rootShift (F178*89) 0x36642e73b33b6ed9957 536 3, 59, 147, 57, 142⟩), (2,⟨rootShift (F178*2) 0x2d5abc0560e695599ae 533 3, 103, 115, 146, 163⟩), (178,⟨rootShift (F178*178) 0x2675e214aaab97e5c39 536 3, 78, 97, 115, 143⟩)]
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

private noncomputable def F179 : Nat := 0x7b38ff7389d62259d66f611cc661d9363b8d9ab874b9f11abf059f467ad17cdda27afb89065a2898101e5f29463ce5b989416a0cc05928d2da043ed62dcac1c6992fef3db13c49d64f1da25c5feebc542052ed810dc4963348894b603e858138107f59488ac81aecf6d40bb8748cbba7ea40000000000000000000000000000000000000000000
private noncomputable def T179 : Nat := 179
private noncomputable def S179 : Nat := 13
private noncomputable def exps179 : List (Nat × Nat) := [(179, 1)]
private noncomputable def certs179 : List (Nat × Gap) := [(1,⟨rootShift (F179*1) 0x5c3f5d50c1e84c92ce0 540 3, 3, 13, 1, 4⟩), (179,⟨rootShift (F179*179) 0x6e518601cabcc6d6c77 544 3, 0, 1, 1, 13⟩)]
private theorem check179 : (certs179.all fun (r,w) => w.check (F179*r) S179) = true := by decide +kernel
private theorem sBound179 : T179 < (S179+1)^2 := by decide +kernel
private theorem matches179 : (certs179.map Prod.fst) = cores (exps179.map Prod.fst) := by decide +kernel
private theorem T_eq_179 : divProd 179 = T179 := by decide +kernel
private theorem fact_179_checked : F179*T179 = factorial 179 := by
  change F179*T179 = factFrom 1 0 (100+79)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_179 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 179) : factorial 179/Q+1 ≠ y^2 := by
  rw [T_eq_179] at hd
  exact exclude exps179 certs179 fact_179_checked (by decide +kernel) (by decide +kernel)
    sBound179 matches179 check179 hQ hd
private noncomputable def F180 : Nat := 0x5a24253992a31a83a3b7feb851ead97cdf093600fea7488a6056c7628b0e2ea7076451a2adf9685d1741bc12d2fa0f2613b17c5e8ad0c8d2a13d8f638c0820708377fe55cb0ae05a56418aeacd53edf80646d3d774802de154dd84a0de643b0ad790ebd2a5583151b1b8e0cb2c000000000000000000000000000000000000000
private noncomputable def T180 : Nat := 198359290368000000000
private noncomputable def S180 : Nat := 14084008320
private noncomputable def exps180 : List (Nat × Nat) := [(2, 18), (3, 18), (5, 9)]
private noncomputable def certs180 : List (Nat × Gap) := [(1,⟨rootShift (F180*1) 0x6bdac1191815d91fd0 514 3, 432976328, 12943382837, 61573093, 1840664405⟩), (5,⟨rootShift (F180*5) 0xc0ef9e69b53fd35707 515 3, 5059472079, 10016841370, 2701072588, 5347636121⟩), (3,⟨rootShift (F180*3) 0xf9144e41677d661399 515 3, 935764229, 11017558022, 907566347, 10685560077⟩), (15,⟨rootShift (F180*15) 0xdec88760c4f1deddb7 516 3, 430740769, 6935036127, 465017178, 7486895045⟩), (2,⟨rootShift (F180*2) 0x4c43c0684d9094957e 514 3, 9541191668, 13260735667, 6561580339, 9119550834⟩), (10,⟨rootShift (F180*10) 0x886d2609d638882811 515 3, 2939073759, 3855302548, 9193724716, 12059782513⟩), (6,⟨rootShift (F180*6) 0xb0202c464fa214eb48 515 3, 103492525, 1068596983, 1317199622, 13600552717⟩), (30,⟨rootShift (F180*30) 0x9d88167f1ca87e9f18 516 3, 1325967663, 3850773290, 4119024206, 11962153253⟩)]
private theorem check180 : (certs180.all fun (r,w) => w.check (F180*r) S180) = true := by decide +kernel
private theorem sBound180 : T180 < (S180+1)^2 := by decide +kernel
private theorem matches180 : (certs180.map Prod.fst) = cores (exps180.map Prod.fst) := by decide +kernel
private theorem T_eq_180 : divProd 180 = T180 := by decide +kernel
private theorem fact_180_checked : F180*T180 = factorial 180 := by
  change F180*T180 = factFrom 1 0 (100+80)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_180 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 180) : factorial 180/Q+1 ≠ y^2 := by
  rw [T_eq_180] at hd
  exact exclude exps180 certs180 fact_180_checked (by decide +kernel) (by decide +kernel)
    sBound180 matches180 check180 hQ hd
private noncomputable def F181 : Nat := 0x3c94b9b6f19802cb62e8aa228198432625af523d07831a854241e79a4a89d5ff86cdae8211db7b4d228cae90eec418810376e4ff5ce0d58e09a76e54946b5adc7f780d02b88ebfdd18cd75bea23a031eec14453c1ea0d2481e7d5fcac53cead36c3c5c09261af91cd829a7f3236ce09241ae8f00000000000000000000000000000000000000000000
private noncomputable def T181 : Nat := 181
private noncomputable def S181 : Nat := 13
private noncomputable def exps181 : List (Nat × Nat) := [(181, 1)]
private noncomputable def certs181 : List (Nat × Gap) := [(1,⟨rootShift (F181*1) 0x838ffb648bb8327dd78 547 3, 5, 13, 2, 5⟩), (181,⟨rootShift (F181*181) 0x9c769d11965f97eda06 551 3, 9, 13, 7, 10⟩)]
private theorem check181 : (certs181.all fun (r,w) => w.check (F181*r) S181) = true := by decide +kernel
private theorem sBound181 : T181 < (S181+1)^2 := by decide +kernel
private theorem matches181 : (certs181.map Prod.fst) = cores (exps181.map Prod.fst) := by decide +kernel
private theorem T_eq_181 : divProd 181 = T181 := by decide +kernel
private theorem fact_181_checked : F181*T181 = factorial 181 := by
  change F181*T181 = factFrom 1 0 (100+81)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_181 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 181) : factorial 181/Q+1 ≠ y^2 := by
  rw [T_eq_181] at hd
  exact exclude exps181 certs181 fact_181_checked (by decide +kernel) (by decide +kernel)
    sBound181 matches181 check181 hQ hd
private noncomputable def F182 : Nat := 0x77337f42cfc495b537b55403d879f691e20db7f7b4c735407690894331079879b61973c82a10707e17428dfa256326e801730055a063aa13af9d78bbb1948ed80ea6638c7f72c87cf838ee515cb0a03db95dd2913104a48c79d06bd3b9f3335444bc0d7213873fadcda2f8b398961157c520000000000000000000000000000000000000000000
private noncomputable def T182 : Nat := 1097199376
private noncomputable def S182 : Nat := 33124
private noncomputable def exps182 : List (Nat × Nat) := [(2, 4), (7, 4), (13, 4)]
private noncomputable def certs182 : List (Nat × Gap) := [(1,⟨rootShift (F182*1) 0x5dca6a6e2ddebf86236 540 3, 2910, 15769, 3619, 19611⟩), (13,⟨rootShift (F182*13) 0x680d2a266f2c423df01 542 3, 10265, 32928, 77, 247⟩), (7,⟨rootShift (F182*7) 0x46e62b13851b070ac0e 541 3, 25072, 31997, 17621, 22488⟩), (91,⟨rootShift (F182*91) 0x4ea7cdc5b4cfd742406 543 3, 20505, 31904, 10874, 16919⟩), (2,⟨rootShift (F182*2) 0x4251ed83be0c5a436d3 540 3, 8458, 32261, 7925, 30228⟩), (26,⟨rootShift (F182*26) 0x499351db74651afadb8 542 3, 12568, 12777, 30969, 31484⟩), (14,⟨rootShift (F182*14) 0x644436d0b2b787f1949 542 3, 12541, 31323, 1913, 4778⟩), (182,⟨rootShift (F182*182) 0x6f3c53aa80e7f602f00 544 3, 23073, 27145, 27691, 32578⟩)]
private theorem check182 : (certs182.all fun (r,w) => w.check (F182*r) S182) = true := by decide +kernel
private theorem sBound182 : T182 < (S182+1)^2 := by decide +kernel
private theorem matches182 : (certs182.map Prod.fst) = cores (exps182.map Prod.fst) := by decide +kernel
private theorem T_eq_182 : divProd 182 = T182 := by decide +kernel
private theorem fact_182_checked : F182*T182 = factorial 182 := by
  change F182*T182 = factFrom 1 0 (100+82)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_182 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 182) : factorial 182/Q+1 ≠ y^2 := by
  rw [T_eq_182] at hd
  exact exclude exps182 certs182 fact_182_checked (by decide +kernel) (by decide +kernel)
    sBound182 matches182 check182 hQ hd
private noncomputable def F183 : Nat := 0x2a993c132a2a442699737e30cf639f91160fc5a43f4843aa2f25c07be4375eaf2a143c3a4237c9344853b0205694c06658b860f5448e0d6bf3eccd9779481f555793d09491aa68db910937493a501d5d24738b0b5b2d159ca83cba35d97209898a3d326be5ccc7e3a8d4492561e1f269fd8d2e5e00000000000000000000000000000000000000000000
private noncomputable def T183 : Nat := 33489
private noncomputable def S183 : Nat := 183
private noncomputable def exps183 : List (Nat × Nat) := [(3, 2), (61, 2)]
private noncomputable def certs183 : List (Nat × Gap) := [(1,⟨rootShift (F183*1) 0x9ce480c1c21cab8feb9 551 3, 79, 174, 5, 11⟩), (61,⟨rootShift (F183*61) 0xa0b44d17914f9109880 554 3, 59, 168, 13, 37⟩), (3,⟨rootShift (F183*3) 0xb529f922d2fb8c22267 552 3, 80, 89, 89, 99⟩), (183,⟨rootShift (F183*183) 0x1732174ac387de001897 555 3, 89, 131, 53, 78⟩)]
private theorem check183 : (certs183.all fun (r,w) => w.check (F183*r) S183) = true := by decide +kernel
private theorem sBound183 : T183 < (S183+1)^2 := by decide +kernel
private theorem matches183 : (certs183.map Prod.fst) = cores (exps183.map Prod.fst) := by decide +kernel
private theorem T_eq_183 : divProd 183 = T183 := by decide +kernel
private theorem fact_183_checked : F183*T183 = factorial 183 := by
  change F183*T183 = factFrom 1 0 (100+83)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_183 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 183) : factorial 183/Q+1 ≠ y^2 := by
  rw [T_eq_183] at hd
  exact exclude exps183 certs183 fact_183_checked (by decide +kernel) (by decide +kernel)
    sBound183 matches183 check183 hQ hd
private noncomputable def F184 : Nat := 0x3aa007b2d03f5298da7be6a79998437743b818b859521ffa6184edeff4fd678db63a60c5f632ffcf05a2533a5eca362093bf46e1e6ee6b1d6cd8c4611567aa19e9b6a60473ed74e9aa1d1031ae4acd6932a8dc2bc531fabdefacae55c94736073625a8707da909498afab3dc9a08b2183b2f0b69000000000000000000000000000000000000000000
private noncomputable def T184 : Nat := 1146228736
private noncomputable def S184 : Nat := 33856
private noncomputable def exps184 : List (Nat × Nat) := [(2, 12), (23, 4)]
private noncomputable def certs184 : List (Nat × Gap) := [(1,⟨rootShift (F184*1) 0x85bd2f8cec4ebd6d3ce 547 3, 24537, 30476, 7226, 8975⟩), (23,⟨rootShift (F184*23) 0xdf1792e43c45a96b3eb 550 3, 10555, 15674, 22009, 32683⟩), (2,⟨rootShift (F184*2) 0xbd22b142394798bab85 548 3, 2479, 7463, 9630, 28991⟩), (46,⟨rootShift (F184*46) 0x9dbffb2a560ed67786c 550 3, 18241, 33053, 2846, 5157⟩)]
private theorem check184 : (certs184.all fun (r,w) => w.check (F184*r) S184) = true := by decide +kernel
private theorem sBound184 : T184 < (S184+1)^2 := by decide +kernel
private theorem matches184 : (certs184.map Prod.fst) = cores (exps184.map Prod.fst) := by decide +kernel
private theorem T_eq_184 : divProd 184 = T184 := by decide +kernel
private theorem fact_184_checked : F184*T184 = factorial 184 := by
  change F184*T184 = factFrom 1 0 (100+84)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_184 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 184) : factorial 184/Q+1 ≠ y^2 := by
  rw [T_eq_184] at hd
  exact exclude exps184 certs184 fact_184_checked (by decide +kernel) (by decide +kernel)
    sBound184 matches184 check184 hQ hd
private noncomputable def F185 : Nat := 0x15a67858838f7fa34f1824d288dacd3450d26613ea4d6b14985b996dae1738b78ee6b9244be82bd3e146617e5a0d7456aa4af5632b13f3e5bf01c66f086180500c78628a116dfdbb4df60e2c8ed6368af388847abf2f4aa322d5cf0359b91465f242243d2546d2fa915f130c4916be92b7820806351000000000000000000000000000000000000000000000
private noncomputable def T185 : Nat := 34225
private noncomputable def S185 : Nat := 185
private noncomputable def exps185 : List (Nat × Nat) := [(5, 2), (37, 2)]
private noncomputable def certs185 : List (Nat × Gap) := [(1,⟨rootShift (F185*1) 0x1b825c3a01bd7c586c8a 559 3, 117, 173, 23, 34⟩), (37,⟨rootShift (F185*37) 0x1217070f7bc2f5fabc37 561 3, 8, 15, 95, 178⟩), (5,⟨rootShift (F185*5) 0x189ae0e5bbe7d81c34e8 560 3, 167, 173, 28, 29⟩), (185,⟨rootShift (F185*185) 0x102e1df30ba6cdd7fbc0 562 3, 56, 173, 45, 139⟩)]
private theorem check185 : (certs185.all fun (r,w) => w.check (F185*r) S185) = true := by decide +kernel
private theorem sBound185 : T185 < (S185+1)^2 := by decide +kernel
private theorem matches185 : (certs185.map Prod.fst) = cores (exps185.map Prod.fst) := by decide +kernel
private theorem T_eq_185 : divProd 185 = T185 := by decide +kernel
private theorem fact_185_checked : F185*T185 = factorial 185 := by
  change F185*T185 = factFrom 1 0 (100+85)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_185 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 185) : factorial 185/Q+1 ≠ y^2 := by
  rw [T_eq_185] at hd
  exact exclude exps185 certs185 fact_185_checked (by decide +kernel) (by decide +kernel)
    sBound185 matches185 check185 hQ hd
private noncomputable def F186 : Nat := 0x1d7a8a8d3d2c57ea44d0415e26a8108ee0171d242cd403a9979250c948ebe837524818635673e8a10d07175f8187f2f9e4c34132cef93801707c8641f7942b634f7a1d08b7c24b0b445bd7bc78151e9efac7b08fd542144722f6d7dafb26e0bbb458148afe5bd7cefb66fd7d353e2e62278468ad9a00000000000000000000000000000000000000000000
private noncomputable def T186 : Nat := 1196883216
private noncomputable def S186 : Nat := 34596
private noncomputable def exps186 : List (Nat × Nat) := [(2, 4), (3, 4), (31, 4)]
private noncomputable def certs186 : List (Nat × Gap) := [(1,⟨rootShift (F186*1) 0x1793426a1b0b8d605f69 555 3, 2475, 19121, 3656, 28245⟩), (31,⟨rootShift (F186*31) 0x10efdbbe4547cda0f42d 557 3, 24270, 26201, 24911, 26893⟩), (3,⟨rootShift (F186*3) 0x1b38ead525940f18c992 556 3, 9597, 29363, 9446, 28901⟩), (93,⟨rootShift (F186*93) 0x138e9e3505772232a038 558 3, 14067, 15392, 25448, 27845⟩), (2,⟨rootShift (F186*2) 0x10ab92a7a02b408135e5 555 3, 943, 3399, 9071, 32696⟩), (62,⟨rootShift (F186*62) 0x17f3d46827b67f2018ef 558 3, 2632, 20711, 2159, 16989⟩), (6,⟨rootShift (F186*6) 0x133fc4c8ecb762940eb7 556 3, 6197, 17269, 9333, 26008⟩), (186,⟨rootShift (F186*186) 0x1ba86d549cbbbe0e2d79 559 3, 11191, 31474, 4068, 11441⟩)]
private theorem check186 : (certs186.all fun (r,w) => w.check (F186*r) S186) = true := by decide +kernel
private theorem sBound186 : T186 < (S186+1)^2 := by decide +kernel
private theorem matches186 : (certs186.map Prod.fst) = cores (exps186.map Prod.fst) := by decide +kernel
private theorem T_eq_186 : divProd 186 = T186 := by decide +kernel
private theorem fact_186_checked : F186*T186 = factorial 186 := by
  change F186*T186 = factFrom 1 0 (100+86)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_186 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 186) : factorial 186/Q+1 ≠ y^2 := by
  rw [T_eq_186] at hd
  exact exclude exps186 certs186 fact_186_checked (by decide +kernel) (by decide +kernel)
    sBound186 matches186 check186 hQ hd
private noncomputable def F187 : Nat := 0xb3efa289c108dc6b6adb71629067a07cd5e5c0d3d5f0d6b99298618b1bb69d2e580714b7b262d51d2a2f8e3793996a4cd600a18fec7c93600d487f9d497c07dfb4507fa477ca4991a14e48cb57b20e9c323209f1d5930b235117da8e8b0ae3fe57265a554f05a0a5c1a190b782cc982da9258935b63b8e000000000000000000000000000000000000000000000
private noncomputable def T187 : Nat := 34969
private noncomputable def S187 : Nat := 187
private noncomputable def exps187 : List (Nat × Nat) := [(11, 2), (17, 2)]
private noncomputable def certs187 : List (Nat × Gap) := [(1,⟨rootShift (F187*1) 0x262b43ec7f35070907cd 566 3, 51, 83, 110, 179⟩), (17,⟨rootShift (F187*17) 0x2507850feded5687b63c 568 3, 103, 106, 172, 177⟩), (11,⟨rootShift (F187*11) 0x2e0896e227fb971ebd36 568 3, 137, 172, 47, 59⟩), (187,⟨rootShift (F187*187) 0x2ca8bb23a1403d54dafc 570 3, 6, 91, 7, 106⟩)]
private theorem check187 : (certs187.all fun (r,w) => w.check (F187*r) S187) = true := by decide +kernel
private theorem sBound187 : T187 < (S187+1)^2 := by decide +kernel
private theorem matches187 : (certs187.map Prod.fst) = cores (exps187.map Prod.fst) := by decide +kernel
private theorem T_eq_187 : divProd 187 = T187 := by decide +kernel
private theorem fact_187_checked : F187*T187 = factorial 187 := by
  change F187*T187 = factFrom 1 0 (100+87)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_187 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 187) : factorial 187/Q+1 ≠ y^2 := by
  rw [T_eq_187] at hd
  exact exclude exps187 certs187 fact_187_checked (by decide +kernel) (by decide +kernel)
    sBound187 matches187 check187 hQ hd
private noncomputable def F188 : Nat := 0xb206e64838548210163056033fd9b8bca41597027e5706a078217f9ff2c3883407cf8d7aac506a3811525a9425c9011c58be7eb42043b6c05801c4a9ceb5980b3742ecf67224f61d97e51a3b2997033a73b0e2912c6070bc0dcab71615a9cc176b4d74fffe1508262443520e912a4761d91ad4aed54e51e00000000000000000000000000000000000000000000
private noncomputable def T188 : Nat := 6644672
private noncomputable def S188 : Nat := 2577
private noncomputable def exps188 : List (Nat × Nat) := [(2, 6), (47, 3)]
private noncomputable def certs188 : List (Nat × Gap) := [(1,⟨rootShift (F188*1) 0x265f84a11936ae16c4c3 566 3, 1879, 2043, 1478, 1607⟩), (47,⟨rootShift (F188*47) 0x2cc74251539cabbde7ca 569 3, 243, 661, 754, 2051⟩), (2,⟨rootShift (F188*2) 0x36448d70dd7145bd34a2 567 3, 1557, 2279, 248, 363⟩), (94,⟨rootShift (F188*94) 0x3f537f15897a64a5d878 570 3, 1775, 2149, 2074, 2511⟩)]
private theorem check188 : (certs188.all fun (r,w) => w.check (F188*r) S188) = true := by decide +kernel
private theorem sBound188 : T188 < (S188+1)^2 := by decide +kernel
private theorem matches188 : (certs188.map Prod.fst) = cores (exps188.map Prod.fst) := by decide +kernel
private theorem T_eq_188 : divProd 188 = T188 := by decide +kernel
private theorem fact_188_checked : F188*T188 = factorial 188 := by
  change F188*T188 = factFrom 1 0 (100+88)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_188 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 188) : factorial 188/Q+1 ≠ y^2 := by
  rw [T_eq_188] at hd
  exact exclude exps188 certs188 fact_188_checked (by decide +kernel) (by decide +kernel)
    sBound188 matches188 check188 hQ hd
theorem band_179_189 {n Q y : Nat} (lo : 179 ≤ n) (hi : n < 189) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn179 : n=179
  · subst n; exact exclude_179 hQ hd
  by_cases hn180 : n=180
  · subst n; exact exclude_180 hQ hd
  by_cases hn181 : n=181
  · subst n; exact exclude_181 hQ hd
  by_cases hn182 : n=182
  · subst n; exact exclude_182 hQ hd
  by_cases hn183 : n=183
  · subst n; exact exclude_183 hQ hd
  by_cases hn184 : n=184
  · subst n; exact exclude_184 hQ hd
  by_cases hn185 : n=185
  · subst n; exact exclude_185 hQ hd
  by_cases hn186 : n=186
  · subst n; exact exclude_186 hQ hd
  by_cases hn187 : n=187
  · subst n; exact exclude_187 hQ hd
  by_cases hn188 : n=188
  · subst n; exact exclude_188 hQ hd
  omega

private noncomputable def F189 : Nat := 0xaf374f2b79259084918e5e76aa20da6368b19555eef358b1ebad0e035ca42b6bf984c8d45eea1b009fbc08d315460d45ad7c284401531b544558cb7aaef4bfb58f3aec99b91283a3a4f8c72d58258a09e88bee0402c3067bda549a544a03f53e687c3096af8150d5cc2a7fd5539b99c6e664ddcc903868000000000000000000000000000000000000000000000
private noncomputable def T189 : Nat := 1275989841
private noncomputable def S189 : Nat := 35721
private noncomputable def exps189 : List (Nat × Nat) := [(3, 12), (7, 4)]
private noncomputable def certs189 : List (Nat × Gap) := [(1,⟨rootShift (F189*1) 0x26ae00589d907c657f45 566 3, 19959, 28766, 6026, 8685⟩), (7,⟨rootShift (F189*7) 0x3a7a6b3c74a8e8e5ade1 568 3, 19277, 22371, 11869, 13774⟩), (3,⟨rootShift (F189*3) 0x2ca9d8a69e021d841be5 567 3, 27363, 33596, 16805, 20633⟩), (21,⟨rootShift (F189*21) 0x21c32ce57d572641e8fa 568 3, 24307, 24689, 14826, 15059⟩)]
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
private noncomputable def F190 : Nat := 0x7f53b30aac623bef7ef98d9b5745454680d016dc9a3cb9ff20af22c9cca19b3fcf40c0f9934f55ad1ec5801962bf52ade5070fe0bad1a1ba0f8d036978f9305af2b1d757fc506ac395751510f006b05230bade1e036a86e6a405a47dc145bd9c8b6918c418236865632b4ad7095e26a39a650733dd4aa943000000000000000000000000000000000000000000000
private noncomputable def T190 : Nat := 1303210000
private noncomputable def S190 : Nat := 36100
private noncomputable def exps190 : List (Nat × Nat) := [(2, 4), (5, 4), (19, 4)]
private noncomputable def certs190 : List (Nat × Gap) := [(1,⟨rootShift (F190*1) 0x2d5fd11f5253c3781077 570 3, 1421, 33648, 1287, 30475⟩), (19,⟨rootShift (F190*19) 0x5346cf2a58f2e0f29f9d 572 3, 16208, 23591, 15927, 23182⟩), (5,⟨rootShift (F190*5) 0x512b014356f64a2a688b 571 3, 1922, 5295, 11785, 32467⟩), (95,⟨rootShift (F190*95) 0x4a7c1f66e72c6d64a272 573 3, 14740, 28669, 10069, 19584⟩), (2,⟨rootShift (F190*2) 0x20159f75939384358df0 570 3, 32795, 34578, 2152, 2269⟩), (38,⟨rootShift (F190*38) 0x75c55962992b989fc0ae 573 3, 13353, 21785, 14783, 24118⟩), (10,⟨rootShift (F190*10) 0x72c9f359dd0e03473621 572 3, 17697, 31066, 8182, 14363⟩), (190,⟨rootShift (F190*190) 0x695665ce6094c8cccd04 574 3, 767, 31293, 254, 10363⟩)]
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
private noncomputable def F191 : Nat := 0x26a26c2c2a07911c3886e8c9bc59c4cf9ddc9c3c63c38b6dbd99090a66000ca68ca128fcbc68dcd36802e2515c3d98dd12f2b57581f3974018379e4449dcc3add3ad783b67f2e6756a8658663c846a1f983f8c0617396cd406a8ab56874af489a21c44e420682c63eff7c0640a3eaf7e27949a6328d98581b2b4cc30000000000000000000000000000000000000000000000
private noncomputable def T191 : Nat := 191
private noncomputable def S191 : Nat := 13
private noncomputable def exps191 : List (Nat × Nat) := [(191, 1)]
private noncomputable def certs191 : List (Nat × Gap) := [(1,⟨rootShift (F191*1) 0xa4bebf1e3e0f896eb7bd 585 3, 6, 11, 5, 9⟩), (191,⟨rootShift (F191*191) 0x17d750ab9972ef8ffa3b1 589 3, 7, 9, 4, 5⟩)]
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
private noncomputable def F192 : Nat := 0xa1f515e185b2dbeb3dbb570e79a812c365a757d08ee679a78426ee103323acc786c3e5c342c548bab3ab2b13bfc792b86318b3273de8c69a350f1479ec3d95eb4d38d109e38441b406e592e19b0367e45094666077d4fc8953bfe8980818dad5dbe5d32fd9ac457fd344504ca257e6587bc87f790d91f77aa6e9450000000000000000000000000000000000000
private noncomputable def T192 : Nat := 9618527719784448
private noncomputable def S192 : Nat := 98074093
private noncomputable def exps192 : List (Nat × Nat) := [(2, 42), (3, 7)]
private noncomputable def certs192 : List (Nat × Gap) := [(1,⟨rootShift (F192*1) 0x283b582192f1f442f643 566 3, 30836556, 35461967, 71746103, 82507850⟩), (3,⟨rootShift (F192*3) 0x2e74a88a9598949a8a16 567 3, 52886371, 54054323, 57751619, 59027016⟩), (2,⟨rootShift (F192*2) 0x38e578eb3a54ed4454b5 567 3, 36409319, 73962757, 32551160, 66125201⟩), (6,⟨rootShift (F192*6) 0x20d9611ec8802a65c26a 567 3, 28903940, 87439269, 20244229, 61242190⟩)]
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
private noncomputable def F193 : Nat := 0x159e6307b684bbf30aa17dc2e2a53b612d15b26ccad32bc52857e24f1193871432312e2f6c6dad914bf39d2406dd77c9b4da500a00f78e629d8d1f4fb654c87f04b2d1873deaab7533dbacf7355d18622df18f1a687ee225a4b9e1e02b34b15603f6518ca7224ad6ec076267fabb93b357a5e763fc9bb7f4d33fab41dc00000000000000000000000000000000000000000000000
private noncomputable def T193 : Nat := 193
private noncomputable def S193 : Nat := 13
private noncomputable def exps193 : List (Nat × Nat) := [(193, 1)]
private noncomputable def certs193 : List (Nat × Gap) := [(1,⟨rootShift (F193*1) 0x1b8780521fc2b6e051d4b 593 3, 1, 3, 4, 11⟩), (193,⟨rootShift (F193*193) 0x3f6949a688140980cd0cd 597 3, 3, 13, 1, 4⟩)]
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
private noncomputable def F194 : Nat := 0x1581dbebf63ccad0cc8e2f41e17a27479a60cd3772afc5efb00d88bade059242470bfa7bb7160515d37a468eba4b2bf4368f4a5920a1d396e3ff32f19c51b4fd0b45b0c7345c43a56c5543d39ff9a57425ca0bb9f131b179e72d0c41fb7a5bf7e1a1ea3383f691b624dfc23a93d500770957316a11bd39a5b520fd822e00000000000000000000000000000000000000000000000
private noncomputable def T194 : Nat := 37636
private noncomputable def S194 : Nat := 194
private noncomputable def exps194 : List (Nat × Nat) := [(2, 2), (97, 2)]
private noncomputable def certs194 : List (Nat × Gap) := [(1,⟨rootShift (F194*1) 0x1b99bc45c31692e621887 593 3, 16, 111, 15, 104⟩), (97,⟨rootShift (F194*97) 0x2cd6aaf5b597893719ffa 596 3, 26, 107, 35, 144⟩), (2,⟨rootShift (F194*2) 0x13843abccc4d3e92bdf42 593 3, 44, 185, 5, 21⟩), (194,⟨rootShift (F194*194) 0x3f6949a688140980cd0cd 597 3, 48, 193, 1, 4⟩)]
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
private noncomputable def F195 : Nat := 0x1bf2426706c581a6cc4c9e7ef7a274e1848aa287b97471843ceb7ec29c4764c4a1aab8bcb06519b31c361ab5666662cf9522d2bcc69f7c973139a00807fa1294abfbd5115f24cc8ce9f1a5b191aa786c2c2aebf5d71ef45dcd3dc9d8e0b41a191c9b4d0985573f1b23baa7d20ef8da1df803d0836680b428b4db75a800000000000000000000000000000000000000000000000
private noncomputable def T195 : Nat := 1445900625
private noncomputable def S195 : Nat := 38025
private noncomputable def exps195 : List (Nat × Nat) := [(3, 4), (5, 4), (13, 4)]
private noncomputable def certs195 : List (Nat × Gap) := [(1,⟨rootShift (F195*1) 0x1836838c609a28393f969 589 3, 5692, 36795, 715, 4622⟩), (13,⟨rootShift (F195*13) 0x1adca23accbb9b8fb8f7c 591 3, 627, 11041, 2119, 37314⟩), (5,⟨rootShift (F195*5) 0x15a81e8d1ef4625522ca4 590 3, 3190, 17027, 5213, 27825⟩), (65,⟨rootShift (F195*65) 0x1806a5eea244b3b57abe3 592 3, 3922, 27755, 3049, 21577⟩), (3,⟨rootShift (F195*3) 0x1bf56d6304a0714109550 590 3, 18279, 20854, 16192, 18473⟩), (39,⟨rootShift (F195*39) 0x1f0473e0a9d8331d17c92 592 3, 27134, 31077, 16385, 18766⟩), (15,⟨rootShift (F195*15) 0x1901cc2eb51ffb99bf9c6 591 3, 3095, 20258, 4637, 30351⟩), (195,⟨rootShift (F195*195) 0x1bbe28212c57599824585 593 3, 1758, 12713, 3827, 27675⟩)]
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
private noncomputable def F196 : Nat := 0x17f5325c64f113907c1d6ee1977ad4fa7893ab70c0a17effe73c3fb6a7b338fdb39781ec72c7ece38aa7cea51707556c71fe05036654a24763e6d318b14b3b36cf5ab586fe843318c59d0e3dc5409252d611777b12e99d26ac0d86e8c230a10245b494f0fa4f6c4208eabaeb0182598d2a16d80dbd260a74c33eaf59a30000000000000000000000000000000000000000000000
private noncomputable def T196 : Nat := 20661046784
private noncomputable def S196 : Nat := 143739
private noncomputable def exps196 : List (Nat × Nat) := [(2, 9), (7, 9)]
private noncomputable def certs196 : List (Nat × Gap) := [(1,⟨rootShift (F196*1) 0x1a26a0d960786c703d12f 591 3, 16221, 79505, 18056, 88499⟩), (7,⟨rootShift (F196*7) 0x13c4a9cfd62c4b7b2db9c 592 3, 67961, 99335, 30441, 44494⟩), (2,⟨rootShift (F196*2) 0x127dd12c2e8152a51b166 591 3, 425, 124434, 439, 128533⟩), (14,⟨rootShift (F196*14) 0x1bf4dbd494ac7878dfd94 593 3, 5289, 45599, 15299, 131900⟩)]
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
private noncomputable def F197 : Nat := 0x733fe52314cc2bb91ec8c383adf1569b5f385cf378dfec069f50784a17a4aa476910a7eff861022ba521602ca39d2c2694e6bc5cb78538c01a89b619abc7b71b6ee7a48dcaffd7f298c7386527ced8ce294d4cdf4ecaee25e3892dd1252c85e0259ce9be3cdcc780df6dbd4a3f9ae59c2e8add811324a3ebb61f4a571a2ef26a000000000000000000000000000000000000000000000000
private noncomputable def T197 : Nat := 197
private noncomputable def S197 : Nat := 14
private noncomputable def exps197 : List (Nat × Nat) := [(197, 1)]
private noncomputable def certs197 : List (Nat × Gap) := [(1,⟨rootShift (F197*1) 0x5f6291eb973ffac98396b 608 3, 11, 13, 6, 7⟩), (197,⟨rootShift (F197*197) 0xd97808d3ae8c6a1180857 612 3, 3, 4, 10, 13⟩)]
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
private noncomputable def F198 : Nat := 0x1406f47ce7b8882394d60579ea8509d3e3cd815ac642459456e494556fcbc50d75913bf3f2bb94a6af8c362558226107bfbdeca57faa3e2d5182749ca02f6c3bd693c6f031535e4e9f07dc73561aa075fd84d4e5d12043b950229f701325a6ea3f299a8f36bdb7ab2a01683c1f816d2d3913aeccb6b924de6d14b48d7300000000000000000000000000000000000000000000000
private noncomputable def T198 : Nat := 60254729561664
private noncomputable def S198 : Nat := 7762392
private noncomputable def exps198 : List (Nat × Nat) := [(2, 6), (3, 12), (11, 6)]
private noncomputable def certs198 : List (Nat × Gap) := [(1,⟨rootShift (F198*1) 0x1c9a2d0e369eda8b0fa73 593 3, 1138350, 2862589, 2645809, 6653370⟩), (11,⟨rootShift (F198*11) 0x113f7031dd23c18ffd32d 594 3, 6504267, 6923410, 2774683, 2953487⟩), (3,⟨rootShift (F198*3) 0x108375d524eeb10efe883 593 3, 760928, 3645375, 955583, 4577908⟩), (33,⟨rootShift (F198*33) 0x27d5049363dddba276922 595 3, 6619273, 7684554, 1929733, 2240297⟩), (2,⟨rootShift (F198*2) 0x14398f6fe83d716e4fe14 593 3, 1481488, 1829889, 5826241, 7196396⟩), (22,⟨rootShift (F198*22) 0x30c8becee8686cad441a3 595 3, 2270741, 2576822, 5316720, 6033379⟩), (6,⟨rootShift (F198*6) 0x175a881b5b32b10f5e519 594 3, 4395772, 5492889, 2237005, 2795327⟩), (66,⟨rootShift (F198*66) 0x3854c2cf23241175d51a3 596 3, 3119136, 4258915, 3941995, 5382459⟩)]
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

private noncomputable def F199 : Nat := 0x44984182f73adcedf84081cdf9a12a0a0d966de2b12b565c990646f8293e7390ec9a77d42596cce8b612735bd18965ed1e93ac9037027c9ce64b82b01b6ba80d85ec42c29c98722955ca62a2c4c76eae04391006d0c76be9f102ff9300de15d63ea2fa66c7fd6f85c5fb32af970753350afb8a81f8c2c8c824af73a103877d2bf2ec000000000000000000000000000000000000000000000000
private noncomputable def T199 : Nat := 199
private noncomputable def S199 : Nat := 14
private noncomputable def exps199 : List (Nat × Nat) := [(199, 1)]
private noncomputable def certs199 : List (Nat × Gap) := [(1,⟨rootShift (F199*1) 0xf7470701cd9c7f2736473 616 3, 2, 3, 9, 13⟩), (199,⟨rootShift (F199*199) 0x11876ec0fe94dfa08e0f29 619 3, 1, 4, 3, 11⟩)]
private theorem check199 : (certs199.all fun (r,w) => w.check (F199*r) S199) = true := by decide +kernel
private theorem sBound199 : T199 < (S199+1)^2 := by decide +kernel
private theorem matches199 : (certs199.map Prod.fst) = cores (exps199.map Prod.fst) := by decide +kernel
private theorem T_eq_199 : divProd 199 = T199 := by decide +kernel
private theorem fact_199_checked : F199*T199 = factorial 199 := by
  change F199*T199 = factFrom 1 0 (100+99)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_199 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 199) : factorial 199/Q+1 ≠ y^2 := by
  rw [T_eq_199] at hd
  exact exclude exps199 certs199 fact_199_checked (by decide +kernel) (by decide +kernel)
    sBound199 matches199 check199 hQ hd
private noncomputable def F200 : Nat := 0xb73643642cbacf0d24dfb9e313c9f173aabb54b8cf31d3ecd3332185b37e87e4d16701667027676310b82dc7bab7a3f01a2061465d64d8aa59482c489575df501dda76a1c0185bd68338a72008cde0e725cf31012e3d0adc58554e9c45dee337dd88444e8ca941b5d5d87be54abe5634ad36155f005f38c778b25cbd317dd42800000000000000000000000000000000000000000000
private noncomputable def T200 : Nat := 64000000000000
private noncomputable def S200 : Nat := 8000000
private noncomputable def exps200 : List (Nat × Nat) := [(2, 18), (5, 12)]
private noncomputable def certs200 : List (Nat × Gap) := [(1,⟨rootShift (F200*1) 0x25d383b8e4646e82ea344 600 3, 195313, 4779182, 305408, 7473135⟩), (5,⟨rootShift (F200*5) 0x21d532de97d7078a69307 601 3, 5832663, 7276721, 893747, 1115022⟩), (2,⟨rootShift (F200*2) 0x357e8ebe78ebd374b987c 601 3, 4219849, 5417855, 4391534, 5638281⟩), (10,⟨rootShift (F200*10) 0x2fd8c8e0d53b2d9f75c11 602 3, 5372463, 5803897, 7266163, 7849670⟩)]
private theorem check200 : (certs200.all fun (r,w) => w.check (F200*r) S200) = true := by decide +kernel
private theorem sBound200 : T200 < (S200+1)^2 := by decide +kernel
private theorem matches200 : (certs200.map Prod.fst) = cores (exps200.map Prod.fst) := by decide +kernel
private theorem T_eq_200 : divProd 200 = T200 := by decide +kernel
private theorem fact_200_checked : F200*T200 = factorial 200 := by
  change F200*T200 = factFrom 1 0 (200+0)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_200 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 200) : factorial 200/Q+1 ≠ y^2 := by
  rw [T_eq_200] at hd
  exact exclude exps200 certs200 fact_200_checked (by decide +kernel) (by decide +kernel)
    sBound200 matches200 check200 hQ hd
private noncomputable def F201 : Nat := 0x350e7165e55b19edb73894cc7db3108e61fe066d3b43de617e296eb1b2aff24d96878e9859699d9dde05c0f2d7205d20482afa8744a87d995bae11392b7f68b614eb661ae7d96a7350a541b49593ba9552f2a9f7e605dea723221ec1586ea4b612475f87c7069d10e7435ece6bf1024f1df28fa1443116c33e71e59358a8ff1b1b9da0000000000000000000000000000000000000000000000000
private noncomputable def T201 : Nat := 40401
private noncomputable def S201 : Nat := 201
private noncomputable def exps201 : List (Nat × Nat) := [(3, 2), (67, 2)]
private noncomputable def certs201 : List (Nat × Gap) := [(1,⟨rootShift (F201*1) 0x1192a321389d78a78e1eee 619 3, 56, 131, 59, 138⟩), (67,⟨rootShift (F201*67) 0x112cc4a10198e40e54bc1c 622 3, 147, 191, 137, 178⟩), (3,⟨rootShift (F201*3) 0x144a942df8576b7500e7b8 620 3, 8, 11, 139, 191⟩), (201,⟨rootShift (F201*201) 0x13d4f3521392528c6e8907 623 3, 65, 103, 77, 122⟩)]
private theorem check201 : (certs201.all fun (r,w) => w.check (F201*r) S201) = true := by decide +kernel
private theorem sBound201 : T201 < (S201+1)^2 := by decide +kernel
private theorem matches201 : (certs201.map Prod.fst) = cores (exps201.map Prod.fst) := by decide +kernel
private theorem T_eq_201 : divProd 201 = T201 := by decide +kernel
private theorem fact_201_checked : F201*T201 = factorial 201 := by
  change F201*T201 = factFrom 1 0 (200+1)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_201 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 201) : factorial 201/Q+1 ≠ y^2 := by
  rw [T_eq_201] at hd
  exact exclude exps201 certs201 fact_201_checked (by decide +kernel) (by decide +kernel)
    sBound201 matches201 check201 hQ hd
private noncomputable def F202 : Nat := 0x29738bd4ffceb96186e47a3b6d096d6cc8aad2cb1267edfde69c6649f2e51d751a2eed248f7aa358131179b344acf689eb3bea1dc51ee764de532311e5d4776d2f809038da2d247a755b7c779fe3c1f1f0833834f7b47506b0280ed99461a674c2fbcfa8e2bc4048fe43528f339bcaff3f501ac21b38bf6998f5a5bdd5c1eecaa3920390000000000000000000000000000000000000000000000000
private noncomputable def T202 : Nat := 40804
private noncomputable def S202 : Nat := 202
private noncomputable def exps202 : List (Nat × Nat) := [(2, 2), (101, 2)]
private noncomputable def certs202 : List (Nat × Gap) := [(1,⟨rootShift (F202*1) 0x13e1906468b969b00748a0 623 3, 99, 151, 40, 61⟩), (101,⟨rootShift (F202*101) 0x3f4dc70f84801dd5f50ea1 627 3, 40, 199, 39, 194⟩), (2,⟨rootShift (F202*2) 0x1c1dbb00ca06f1c6798137 624 3, 57, 125, 83, 182⟩), (202,⟨rootShift (F202*202) 0x2cc33718c328aee192c682 627 3, 13, 14, 183, 197⟩)]
private theorem check202 : (certs202.all fun (r,w) => w.check (F202*r) S202) = true := by decide +kernel
private theorem sBound202 : T202 < (S202+1)^2 := by decide +kernel
private theorem matches202 : (certs202.map Prod.fst) = cores (exps202.map Prod.fst) := by decide +kernel
private theorem T_eq_202 : divProd 202 = T202 := by decide +kernel
private theorem fact_202_checked : F202*T202 = factorial 202 := by
  change F202*T202 = factFrom 1 0 (200+2)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_202 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 202) : factorial 202/Q+1 ≠ y^2 := by
  rw [T_eq_202] at hd
  exact exclude exps202 certs202 fact_202_checked (by decide +kernel) (by decide +kernel)
    sBound202 matches202 check202 hQ hd
private noncomputable def F203 : Nat := 0x208bed10493f75248e5907c6d142241feab8ba33088558cbde7814f7073f48e208d5981c2ca2f3d7069e044e09af9bfae9457c9c4d003ec9d1f3ff102948d04afdac04c95422617830d5f5f711b2f7b5a1473021dd5e6153106c103b315f5a3463438c68af082f3e5b587238fd77b4415c18922c26c0cb19abd301219b02755d7dca8234c0000000000000000000000000000000000000000000000000
private noncomputable def T203 : Nat := 41209
private noncomputable def S203 : Nat := 203
private noncomputable def exps203 : List (Nat × Nat) := [(7, 2), (29, 2)]
private noncomputable def certs203 : List (Nat × Gap) := [(1,⟨rootShift (F203*1) 0x2cdf8b6ac44de59983ae94 627 3, 21, 74, 44, 155⟩), (29,⟨rootShift (F203*29) 0x2154bbe1e668317b1b2383 629 3, 137, 145, 120, 127⟩), (7,⟨rootShift (F203*7) 0x21ebc4799560fa47164a23 628 3, 133, 202, 27, 41⟩), (203,⟨rootShift (F203*203) 0x326447f6e5f45f8668a3cd 631 3, 89, 196, 5, 11⟩)]
private theorem check203 : (certs203.all fun (r,w) => w.check (F203*r) S203) = true := by decide +kernel
private theorem sBound203 : T203 < (S203+1)^2 := by decide +kernel
private theorem matches203 : (certs203.map Prod.fst) = cores (exps203.map Prod.fst) := by decide +kernel
private theorem T_eq_203 : divProd 203 = T203 := by decide +kernel
private theorem fact_203_checked : F203*T203 = factorial 203 := by
  change F203*T203 = factFrom 1 0 (200+3)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_203 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 203) : factorial 203/Q+1 ≠ y^2 := by
  rw [T_eq_203] at hd
  exact exclude exps203 certs203 fact_203_checked (by decide +kernel) (by decide +kernel)
    sBound203 matches203 check203 hQ hd
private noncomputable def F204 : Nat := 0x3fb076eb63e38bed8da6a558b74dd70dbe638b8aaa59d597942926cee0e7abbedfffbe105526e41685c79387a9808ecb6625909b06664b1909401a0b3bdc0cf1a93257e2dfc7de885235eebbb523aef809c30c169b3d1868d5452a8f89e6be828f460a4b9156bd8e7682569db53e2aeeb7ebf6b1dc0baf711192bcff390edb3e3e3c900000000000000000000000000000000000000000000000
private noncomputable def T204 : Nat := 72074394832896
private noncomputable def S204 : Nat := 8489664
private noncomputable def exps204 : List (Nat × Nat) := [(2, 12), (3, 6), (17, 6)]
private noncomputable def certs204 : List (Nat × Gap) := [(1,⟨rootShift (F204*1) 0x804fd38361f315d745070 615 3, 2866509, 7463032, 1075189, 2799283⟩), (17,⟨rootShift (F204*17) 0xf8f624fed7bc205da0a36 618 3, 5319407, 5467326, 7886815, 8106127⟩), (3,⟨rootShift (F204*3) 0x942967126c19fcddd9ae4 616 3, 4099721, 7781329, 398193, 755776⟩), (51,⟨rootShift (F204*51) 0x8fbceced02ac97e339aa7 618 3, 1480568, 7902123, 884691, 4721794⟩), (2,⟨rootShift (F204*2) 0xb575d7620a70b7730e565 616 3, 2023101, 8250493, 60019, 244766⟩), (34,⟨rootShift (F204*34) 0xb00ad884f3aa58901278b 618 3, 6121193, 8114943, 402020, 532963⟩), (6,⟨rootShift (F204*6) 0xd188468e08d6219c2a340 617 3, 1600682, 6402793, 1403675, 5614757⟩), (102,⟨rootShift (F204*102) 0x1968d6c1329af7e3df4e5f 619 3, 3369865, 4043967, 3719913, 4464038⟩)]
private theorem check204 : (certs204.all fun (r,w) => w.check (F204*r) S204) = true := by decide +kernel
private theorem sBound204 : T204 < (S204+1)^2 := by decide +kernel
private theorem matches204 : (certs204.map Prod.fst) = cores (exps204.map Prod.fst) := by decide +kernel
private theorem T_eq_204 : divProd 204 = T204 := by decide +kernel
private theorem fact_204_checked : F204*T204 = factorial 204 := by
  change F204*T204 = factFrom 1 0 (200+4)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_204 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 204) : factorial 204/Q+1 ≠ y^2 := by
  rw [T_eq_204] at hd
  exact exclude exps204 certs204 fact_204_checked (by decide +kernel) (by decide +kernel)
    sBound204 matches204 check204 hQ hd
private noncomputable def F205 : Nat := 0x145d8dc40dd8d2d324f35685bce87aea720c802ae93b5bbaa7e320aeb65736b3615e5f23f3c105615263515c3bf03c0f398119def485c3fdbae177a988f2e79d8ea11ac87bccf6cbdd896a42412767f891dd6e9b018f9e6b58a44baa9cfeefc56a293b61b1cbb233e2d8ac1f45502cb1e97a6eb6d5af9a5e8a221c690f32f0b3ab0c9a47b1c500000000000000000000000000000000000000000000000000
private noncomputable def T205 : Nat := 42025
private noncomputable def S205 : Nat := 205
private noncomputable def exps205 : List (Nat × Nat) := [(5, 2), (41, 2)]
private noncomputable def certs205 : List (Nat × Gap) := [(1,⟨rootShift (F205*1) 0x7174702d6a1f8290894049 635 3, 77, 96, 150, 187⟩), (41,⟨rootShift (F205*41) 0x46dfeaacbadc7918f705e7 637 3, 11, 62, 30, 169⟩), (5,⟨rootShift (F205*5) 0x657a22a0dd843f21c132c9 636 3, 74, 77, 173, 180⟩), (205,⟨rootShift (F205*205) 0x7ec8d32c215a3a1524d1f8 639 3, 17, 27, 114, 181⟩)]
private theorem check205 : (certs205.all fun (r,w) => w.check (F205*r) S205) = true := by decide +kernel
private theorem sBound205 : T205 < (S205+1)^2 := by decide +kernel
private theorem matches205 : (certs205.map Prod.fst) = cores (exps205.map Prod.fst) := by decide +kernel
private theorem T_eq_205 : divProd 205 = T205 := by decide +kernel
private theorem fact_205_checked : F205*T205 = factorial 205 := by
  change F205*T205 = factFrom 1 0 (200+5)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_205 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 205) : factorial 205/Q+1 ≠ y^2 := by
  rw [T_eq_205] at hd
  exact exclude exps205 certs205 fact_205_checked (by decide +kernel) (by decide +kernel)
    sBound205 matches205 check205 hQ hd
private noncomputable def F206 : Nat := 0x103aa64735c5bdde7ba28e2aea2cf88393663e459cf0511cea2fb5d375cd240d447b17b0ccf0b4a44c42e23595565e62a323eee9994ba0493d5635263dfe30d0d049621ff7d22f22f448b6c768d2dd19f65ff536b2bbf7e89020de2e7fe043a51e9a9d624b3e189618661299995dc76c4828cb3a3bde18e00bf8834f5a2cd276dda49ee2f7c17580000000000000000000000000000000000000000000000000
private noncomputable def T206 : Nat := 42436
private noncomputable def S206 : Nat := 206
private noncomputable def exps206 : List (Nat × Nat) := [(2, 2), (103, 2)]
private noncomputable def certs206 : List (Nat × Gap) := [(1,⟨rootShift (F206*1) 0x7f17e43e34b401be17a9d2 639 3, 141, 178, 61, 77⟩), (103,⟨rootShift (F206*103) 0x642eda6e6b975caeabdfc2 642 3, 59, 145, 35, 86⟩), (2,⟨rootShift (F206*2) 0x59de597d07b242164453a1 639 3, 55, 161, 41, 120⟩), (206,⟨rootShift (F206*206) 0x46d710584c40a171f949db 642 3, 3, 7, 88, 205⟩)]
private theorem check206 : (certs206.all fun (r,w) => w.check (F206*r) S206) = true := by decide +kernel
private theorem sBound206 : T206 < (S206+1)^2 := by decide +kernel
private theorem matches206 : (certs206.map Prod.fst) = cores (exps206.map Prod.fst) := by decide +kernel
private theorem T_eq_206 : divProd 206 = T206 := by decide +kernel
private theorem fact_206_checked : F206*T206 = factorial 206 := by
  change F206*T206 = factFrom 1 0 (200+6)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_206 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 206) : factorial 206/Q+1 ≠ y^2 := by
  rw [T_eq_206] at hd
  exact exclude exps206 certs206 fact_206_checked (by decide +kernel) (by decide +kernel)
    sBound206 matches206 check206 hQ hd
private noncomputable def F207 : Nat := 0x10129add8bdaa3ea039c7434d95124937d7af3798c1a00a4c843b4fcd20f0d2cb3e6dccc89e41a8101a0c5e27cdf54d49c86862be77fd6430c92cb533cda0b6f55be82ac062ab9a90971ec8cc71e397afe9330a97a6c3cd61225cbf36e0a5b05b6639af0e39b6c11cec8fe6fa5c75ba9c2d195ee18759a1590383fc06b40d429f0a0619c486b3600000000000000000000000000000000000000000000000000
private noncomputable def T207 : Nat := 8869743
private noncomputable def S207 : Nat := 2978
private noncomputable def exps207 : List (Nat × Nat) := [(3, 6), (23, 3)]
private noncomputable def certs207 : List (Nat × Gap) := [(1,⟨rootShift (F207*1) 0x7fb5d53214a5f7cf2ba966 639 3, 457, 1151, 941, 2370⟩), (23,⟨rootShift (F207*23) 0x6a848aa350495304cd8b6d 641 3, 1807, 2948, 719, 1173⟩), (3,⟨rootShift (F207*3) 0x49bbcb0ce12ab8d44dccba 639 3, 1130, 2527, 893, 1997⟩), (69,⟨rootShift (F207*69) 0x7afeffe6affd40d1f55102 642 3, 899, 990, 2371, 2611⟩)]
private theorem check207 : (certs207.all fun (r,w) => w.check (F207*r) S207) = true := by decide +kernel
private theorem sBound207 : T207 < (S207+1)^2 := by decide +kernel
private theorem matches207 : (certs207.map Prod.fst) = cores (exps207.map Prod.fst) := by decide +kernel
private theorem T_eq_207 : divProd 207 = T207 := by decide +kernel
private theorem fact_207_checked : F207*T207 = factorial 207 := by
  change F207*T207 = factFrom 1 0 (200+7)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_207 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 207) : factorial 207/Q+1 ≠ y^2 := by
  rw [T_eq_207] at hd
  exact exclude exps207 certs207 fact_207_checked (by decide +kernel) (by decide +kernel)
    sBound207 matches207 check207 hQ hd
private noncomputable def F208 : Nat := 0x137f707e6925aac6c3dbb53655bad0361a8b4b64350b7d7f8e28cda9f8d67e0bf479c1946c2888d2e606e18e29bee387dc8b4f6a50a0309cfc505c5ab68fcd699d44ba96033cd7f57c45a1b4e4383c1f033d6abb73809195fd1aa8be418f9ede726154357525d6a398e53811d7d355f3283d39da37dd3adbff0a88c42cecadcf4b79bdf11bcfeeca0000000000000000000000000000000000000000000000
private noncomputable def T208 : Nat := 389328928768
private noncomputable def S208 : Nat := 623962
private noncomputable def exps208 : List (Nat × Nat) := [(2, 20), (13, 5)]
private noncomputable def certs208 : List (Nat × Gap) := [(1,⟨rootShift (F208*1) 0x73f3a138fdf100ea6ecbb7 635 3, 127135, 131696, 574881, 595505⟩), (13,⟨rootShift (F208*13) 0x405183e82b14100fac1e73 636 3, 104, 622579, 3, 17959⟩), (2,⟨rootShift (F208*2) 0x51fd7ef39d2e476d7a6f0e 635 3, 296124, 412885, 385105, 536951⟩), (26,⟨rootShift (F208*26) 0x5af5c1474a9f5a1c84e981 637 3, 210742, 281389, 311631, 416099⟩)]
private theorem check208 : (certs208.all fun (r,w) => w.check (F208*r) S208) = true := by decide +kernel
private theorem sBound208 : T208 < (S208+1)^2 := by decide +kernel
private theorem matches208 : (certs208.map Prod.fst) = cores (exps208.map Prod.fst) := by decide +kernel
private theorem T_eq_208 : divProd 208 = T208 := by decide +kernel
private theorem fact_208_checked : F208*T208 = factorial 208 := by
  change F208*T208 = factFrom 1 0 (200+8)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_208 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 208) : factorial 208/Q+1 ≠ y^2 := by
  rw [T_eq_208] at hd
  exact exclude exps208 certs208 fact_208_checked (by decide +kernel) (by decide +kernel)
    sBound208 matches208 check208 hQ hd
theorem band_199_209 {n Q y : Nat} (lo : 199 ≤ n) (hi : n < 209) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn199 : n=199
  · subst n; exact exclude_199 hQ hd
  by_cases hn200 : n=200
  · subst n; exact exclude_200 hQ hd
  by_cases hn201 : n=201
  · subst n; exact exclude_201 hQ hd
  by_cases hn202 : n=202
  · subst n; exact exclude_202 hQ hd
  by_cases hn203 : n=203
  · subst n; exact exclude_203 hQ hd
  by_cases hn204 : n=204
  · subst n; exact exclude_204 hQ hd
  by_cases hn205 : n=205
  · subst n; exact exclude_205 hQ hd
  by_cases hn206 : n=206
  · subst n; exact exclude_206 hQ hd
  by_cases hn207 : n=207
  · subst n; exact exclude_207 hQ hd
  by_cases hn208 : n=208
  · subst n; exact exclude_208 hQ hd
  omega

private noncomputable def F209 : Nat := 0x874e479dd82b8a609758ea369d2c6c05013a52d51717b410031bdfce53836cd6f8bbf4956ee4e85d650e225e832dc68bdd214b3c0c9b16b64e94005c4d296f1bf66146cd1fa51c8cbcb5f2c9477d7589cc161ac36124f7cf894aa724a7251af83e0fb6e6bdcc6778c5bee7529906a4de4b069f238b4293e80f4c551abebdb70f0855b55de5334235c2000000000000000000000000000000000000000000000000000
private noncomputable def T209 : Nat := 43681
private noncomputable def S209 : Nat := 209
private noncomputable def exps209 : List (Nat × Nat) := [(11, 2), (19, 2)]
private noncomputable def certs209 : List (Nat × Gap) := [(1,⟨rootShift (F209*1) 0xb0108287365e81d09b2802 650 3, 2, 167, 1, 83⟩), (19,⟨rootShift (F209*19) 0x14322be525acd8dc22a3137 652 3, 191, 204, 147, 157⟩), (11,⟨rootShift (F209*11) 0x1a8aefc04d77ea824060912 652 3, 76, 107, 103, 145⟩), (209,⟨rootShift (F209*209) 0x185b761e5c0da82a4a45181 654 3, 139, 153, 149, 164⟩)]
private theorem check209 : (certs209.all fun (r,w) => w.check (F209*r) S209) = true := by decide +kernel
private theorem sBound209 : T209 < (S209+1)^2 := by decide +kernel
private theorem matches209 : (certs209.map Prod.fst) = cores (exps209.map Prod.fst) := by decide +kernel
private theorem T_eq_209 : divProd 209 = T209 := by decide +kernel
private theorem fact_209_checked : F209*T209 = factorial 209 := by
  change F209*T209 = factFrom 1 0 (200+9)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_209 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 209) : factorial 209/Q+1 ≠ y^2 := by
  rw [T_eq_209] at hd
  exact exclude exps209 certs209 fact_209_checked (by decide +kernel) (by decide +kernel)
    sBound209 matches209 check209 hQ hd
private noncomputable def F210 : Nat := 0x168ce5276bd2f21dcb9fc2421bf1d7317db11546e3bf5efcac0d27d316b5f1deee4340732ebadc7c56312d4b927dbba5db2c1ae40b1a3fcaae93be244152d230d9fba9fba82d05e9a2ab9bb3e5f6c97925f1299e58c92f7b9eb4778b95cb4e4b4868fb5bfdcde150c19dc17b417e0905473ea5f9a0e31116b693185cec0660c7a4f975406a40000000000000000000000000000000000000000000000000
private noncomputable def T210 : Nat := 3782285936100000000
private noncomputable def S210 : Nat := 1944810000
private noncomputable def exps210 : List (Nat × Nat) := [(2, 8), (3, 8), (5, 8), (7, 8)]
private noncomputable def certs210 : List (Nat × Gap) := [(1,⟨rootShift (F210*1) 0x35e8c32cee3b27e4ce7b34 631 3, 470854547, 854385187, 861360541, 1562974578⟩), (7,⟨rootShift (F210*7) 0x28c06551be687ca7f070f6 632 3, 678345379, 1144928495, 968835316, 1635224761⟩), (5,⟨rootShift (F210*5) 0x3037c6f35da6f7ab820988 632 3, 898816007, 1919961441, 221728977, 473635408⟩), (35,⟨rootShift (F210*35) 0x247304b93ec709ee54aef1 633 3, 46597482, 1537790605, 17384827, 573726787⟩), (3,⟨rootShift (F210*3) 0x3e3fbf6e6695e669a03d9a 632 3, 420334613, 792787196, 734331158, 1385011659⟩), (21,⟨rootShift (F210*21) 0x2f0e4b037ee5638b272826 633 3, 218202385, 314525846, 1144110016, 1649166991⟩), (15,⟨rootShift (F210*15) 0x37ad5dba297635f70cc067 633 3, 745732761, 1618157381, 352775099, 765482838⟩), (105,⟨rootShift (F210*105) 0x2a168833195c241ead5e24 634 3, 50189481, 381456986, 231979016, 1763118775⟩), (2,⟨rootShift (F210*2) 0x261e9cd8b4644f11c20025 631 3, 686116581, 1289530667, 996363962, 1872629113⟩), (14,⟨rootShift (F210*14) 0x39a1a2b68e5c545ec9c354 633 3, 862504752, 1570001597, 351761669, 640305321⟩), (10,⟨rootShift (F210*10) 0x22185e57e90a4be93b7136 632 3, 258848819, 285708673, 1599405585, 1765370416⟩), (70,⟨rootShift (F210*70) 0x338c0d8740820c8c4c8bd3 634 3, 112552011, 159603146, 1286750024, 1824661773⟩), (6,⟨rootShift (F210*6) 0x2c04467b326c998a7a7281 632 3, 279893773, 488002399, 892692475, 1556433588⟩), (42,⟨rootShift (F210*42) 0x214603f6c3c135f252a02a 633 3, 1931900317, 1934257544, 662014136, 662821899⟩), (30,⟨rootShift (F210*30) 0x275ea6def41299cfd6e20b 633 3, 1261294451, 1872196632, 487720321, 723945421⟩), (210,⟨rootShift (F210*210) 0x770afa88c252a31490d772 635 3, 108465866, 1387642167, 137165385, 1754805259⟩)]
private theorem check210 : (certs210.all fun (r,w) => w.check (F210*r) S210) = true := by decide +kernel
private theorem sBound210 : T210 < (S210+1)^2 := by decide +kernel
private theorem matches210 : (certs210.map Prod.fst) = cores (exps210.map Prod.fst) := by decide +kernel
private theorem T_eq_210 : divProd 210 = T210 := by decide +kernel
private theorem fact_210_checked : F210*T210 = factorial 210 := by
  change F210*T210 = factFrom 1 0 (200+10)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_210 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 210) : factorial 210/Q+1 ≠ y^2 := by
  rw [T_eq_210] at hd
  exact exclude exps210 certs210 fact_210_checked (by decide +kernel) (by decide +kernel)
    sBound210 matches210 check210 hQ hd
private noncomputable def F211 : Nat := 0x49fa9e3b965227838f7aaff2ccb738bc7c1c35900bcb395acbdc45bdccf5c54966f6215f4b2c39b7e8af23759b33945f808521a6d44ea475e4df4d18df56bce4bbad7700cddfbaadaecf805b47e087628191664b90e6eb325a0520ba1203a55786141be59372138b2fa4b6715d5ea8b6e1ace818ee3c8e98f783953b5575ab97d6f5ab17b52978b8ef11b7a4000000000000000000000000000000000000000000000000000
private noncomputable def T211 : Nat := 211
private noncomputable def S211 : Nat := 14
private noncomputable def exps211 : List (Nat × Nat) := [(211, 1)]
private noncomputable def certs211 : List (Nat × Gap) := [(1,⟨rootShift (F211*1) 0x3b86f9ae9c48e8a61336793 662 3, 9, 10, 10, 11⟩), (211,⟨rootShift (F211*211) 0x20c8c12ddee2e39a321e7d5 665 3, 5, 9, 4, 7⟩)]
private theorem check211 : (certs211.all fun (r,w) => w.check (F211*r) S211) = true := by decide +kernel
private theorem sBound211 : T211 < (S211+1)^2 := by decide +kernel
private theorem matches211 : (certs211.map Prod.fst) = cores (exps211.map Prod.fst) := by decide +kernel
private theorem T_eq_211 : divProd 211 = T211 := by decide +kernel
private theorem fact_211_checked : F211*T211 = factorial 211 := by
  change F211*T211 = factFrom 1 0 (200+11)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_211 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 211) : factorial 211/Q+1 ≠ y^2 := by
  rw [T_eq_211] at hd
  exact exclude exps211 certs211 fact_211_checked (by decide +kernel) (by decide +kernel)
    sBound211 matches211 check211 hQ hd
private noncomputable def F212 : Nat := 0x58e966974479b41799935c597ceb26c0722a7854e713c72a23948968139604b6a29170325e89e897c4a08c50777408cf5f7f4958223fb66ffb1a0b8c70c2a70dfb5a18003cc8b84291c127b53f540652d8c844431fb4a71c86cd62a97e8c2c83cd57df2e58710b00c6b3ea4e77b08efc0ef471cf0a17bfe2f3572600c57da7dc7e054360064b8afbf923c8c00000000000000000000000000000000000000000000000000
private noncomputable def T212 : Nat := 9528128
private noncomputable def S212 : Nat := 3086
private noncomputable def exps212 : List (Nat × Nat) := [(2, 6), (53, 3)]
private noncomputable def certs212 : List (Nat × Gap) := [(1,⟨rootShift (F212*1) 0x1b263ff9fc93e47bb1813fc 658 3, 2933, 2939, 489, 490⟩), (53,⟨rootShift (F212*53) 0x3bab0b406afee4d0f3ec8c2 661 3, 195, 788, 707, 2857⟩), (2,⟨rootShift (F212*2) 0x1332919f91555677557037d 658 3, 450, 733, 1447, 2357⟩), (106,⟨rootShift (F212*106) 0x2a31165031a67adba715621 661 3, 169, 2019, 244, 2915⟩)]
private theorem check212 : (certs212.all fun (r,w) => w.check (F212*r) S212) = true := by decide +kernel
private theorem sBound212 : T212 < (S212+1)^2 := by decide +kernel
private theorem matches212 : (certs212.map Prod.fst) = cores (exps212.map Prod.fst) := by decide +kernel
private theorem T_eq_212 : divProd 212 = T212 := by decide +kernel
private theorem fact_212_checked : F212*T212 = factorial 212 := by
  change F212*T212 = factFrom 1 0 (200+12)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_212 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 212) : factorial 212/Q+1 ≠ y^2 := by
  rw [T_eq_212] at hd
  exact exclude exps212 certs212 fact_212_checked (by decide +kernel) (by decide +kernel)
    sBound212 matches212 check212 hQ hd
private noncomputable def F213 : Nat := 0x3cb047a0b1cb652f6652a314b86d376d1a2ba6017df4ee3e4c01b6e2381eb9c9a4854b09f2deaa50fdd970a36d328514477f3e10f3c324b2f7c1536596507d19766e3ed37535304be397eeb97472a6f33b61534c4ce5ff541105856b927f0c16bac7ab8ad9504e313934cfe1fe74786a0208b790b229007904498f1924d939be2865f73a9a7e78ccbe42d5bab0000000000000000000000000000000000000000000000000000
private noncomputable def T213 : Nat := 45369
private noncomputable def S213 : Nat := 213
private noncomputable def exps213 : List (Nat × Nat) := [(3, 2), (71, 2)]
private noncomputable def certs213 : List (Nat × Gap) := [(1,⟨rootShift (F213*1) 0x20dc868a88fb6564c1b204a 665 3, 72, 205, 13, 37⟩), (71,⟨rootShift (F213*71) 0x7ccc425fda003bb64591b0e 669 3, 86, 171, 85, 169⟩), (3,⟨rootShift (F213*3) 0x25f1f2a1ed3a9e5ad264af3 666 3, 39, 83, 86, 183⟩), (213,⟨rootShift (F213*213) 0x480d560a2a4249703eb360c 669 3, 158, 171, 73, 79⟩)]
private theorem check213 : (certs213.all fun (r,w) => w.check (F213*r) S213) = true := by decide +kernel
private theorem sBound213 : T213 < (S213+1)^2 := by decide +kernel
private theorem matches213 : (certs213.map Prod.fst) = cores (exps213.map Prod.fst) := by decide +kernel
private theorem T_eq_213 : divProd 213 = T213 := by decide +kernel
private theorem fact_213_checked : F213*T213 = factorial 213 := by
  change F213*T213 = factFrom 1 0 (200+13)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_213 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 213) : factorial 213/Q+1 ≠ y^2 := by
  rw [T_eq_213] at hd
  exact exclude exps213 certs213 fact_213_checked (by decide +kernel) (by decide +kernel)
    sBound213 matches213 check213 hQ hd
private noncomputable def F214 : Nat := 0x324243ea88063d4e1e4416ea0886abd4aa54f10ac24bd53e59074ebf8e8f3d5d0cbcc27721a8b5097979da12083d4cdf48e9256058e5eb73ee3b9c5be18d4d0ee78a47c20620255d937282410ced19125b2badc5be64a85e79679ae36393b09f96f8648fc92c27689aee5b80a562505fd3bff9d99e621d418711b89a9ccd08b89f6d739afea4e54d1bacf26da7c8000000000000000000000000000000000000000000000000000
private noncomputable def T214 : Nat := 45796
private noncomputable def S214 : Nat := 214
private noncomputable def exps214 : List (Nat × Nat) := [(2, 2), (107, 2)]
private noncomputable def certs214 : List (Nat × Gap) := [(1,⟨rootShift (F214*1) 0x48389594d516432cc9b6c35 669 3, 25, 201, 26, 209⟩), (107,⟨rootShift (F214*107) 0x6fb5be15df75b1d88b4acfc 673 3, 76, 97, 105, 134⟩), (2,⟨rootShift (F214*2) 0x6622ce81e177d75a6f641ef 670 3, 96, 163, 43, 73⟩), (214,⟨rootShift (F214*214) 0x4efda85ca1022767fa75d3f 673 3, 141, 173, 119, 146⟩)]
private theorem check214 : (certs214.all fun (r,w) => w.check (F214*r) S214) = true := by decide +kernel
private theorem sBound214 : T214 < (S214+1)^2 := by decide +kernel
private theorem matches214 : (certs214.map Prod.fst) = cores (exps214.map Prod.fst) := by decide +kernel
private theorem T_eq_214 : divProd 214 = T214 := by decide +kernel
private theorem fact_214_checked : F214*T214 = factorial 214 := by
  change F214*T214 = factFrom 1 0 (200+14)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_214 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 214) : factorial 214/Q+1 ≠ y^2 := by
  rw [T_eq_214] at hd
  exact exclude exps214 certs214 fact_214_checked (by decide +kernel) (by decide +kernel)
    sBound214 matches214 check214 hQ hd
private noncomputable def F215 : Nat := 0x29d15e59f83628b3b226755f6a67ddf78d8050133d88a8da3879e4ed56991486f7579ff1bf1ce988b87103c09a8a131b0c92828a743cc63be6df675d0b80c03592c616aed07213c7415346e8782b4e1b7f187de3bb8867411023ea87cdb30d821b832d6bcdea69a54e745a62c2c2dccf6f6c70c3142c63b0f59cb788d4cf6f891826369ba9328a794163e6832a0ee0000000000000000000000000000000000000000000000000000
private noncomputable def T215 : Nat := 46225
private noncomputable def S215 : Nat := 215
private noncomputable def exps215 : List (Nat × Nat) := [(5, 2), (43, 2)]
private noncomputable def certs215 : List (Nat × Gap) := [(1,⟨rootShift (F215*1) 0x4f2cd9764294040cdeb2252 673 3, 85, 88, 142, 147⟩), (43,⟨rootShift (F215*43) 0xc12f876f384f614e1ffb9bd 676 3, 127, 188, 25, 37⟩), (5,⟨rootShift (F215*5) 0x46d102952047ff951734944 674 3, 75, 169, 79, 178⟩), (215,⟨rootShift (F215*215) 0xacca5eb309c7350dd90900d 677 3, 123, 199, 34, 55⟩)]
private theorem check215 : (certs215.all fun (r,w) => w.check (F215*r) S215) = true := by decide +kernel
private theorem sBound215 : T215 < (S215+1)^2 := by decide +kernel
private theorem matches215 : (certs215.map Prod.fst) = cores (exps215.map Prod.fst) := by decide +kernel
private theorem T_eq_215 : divProd 215 = T215 := by decide +kernel
private theorem fact_215_checked : F215*T215 = factorial 215 := by
  change F215*T215 = factFrom 1 0 (200+15)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_215 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 215) : factorial 215/Q+1 ≠ y^2 := by
  rw [T_eq_215] at hd
  exact exclude exps215 certs215 fact_215_checked (by decide +kernel) (by decide +kernel)
    sBound215 matches215 check215 hQ hd
private noncomputable def F216 : Nat := 0x60e2e1471e40448b6a64dc4790b2e62e8e4c7e027a8f84f104daa11b7cd2350b767be4c7cc1de7c8ce845476a17ab880ac31e885abcbca455f0147f9da55f9f55325ace5c4426cacb3be4833811c982fd8cb5ecc8c2e27b1da63b62ff6980f42ca79cb8ae76562a7dba7ff66b88156e3fe5ac31aa56b41e214e0b7391d0253d11fc14bbb7928cb83f809aa7d00000000000000000000000000000000000000000000000
private noncomputable def T216 : Nat := 4738381338321616896
private noncomputable def S216 : Nat := 2176782336
private noncomputable def exps216 : List (Nat × Nat) := [(2, 24), (3, 24)]
private noncomputable def certs216 : List (Nat × Gap) := [(1,⟨rootShift (F216*1) 0x1a0213e25d0efa946582bdd 654 3, 1874362030, 2028310139, 972100979, 1051943136⟩), (3,⟨rootShift (F216*3) 0x1e0815fbcb76ce4146e117a 655 3, 974622233, 1336693201, 1213957952, 1664941847⟩), (2,⟨rootShift (F216*2) 0x1263f8cc9c017d2f44ac39d 654 3, 670291771, 1116499466, 1281859498, 2135182777⟩), (6,⟨rootShift (F216*6) 0x153c4c332494852a5717893 655 3, 1222773, 313728974, 8067866, 2069986271⟩)]
private theorem check216 : (certs216.all fun (r,w) => w.check (F216*r) S216) = true := by decide +kernel
private theorem sBound216 : T216 < (S216+1)^2 := by decide +kernel
private theorem matches216 : (certs216.map Prod.fst) = cores (exps216.map Prod.fst) := by decide +kernel
private theorem T_eq_216 : divProd 216 = T216 := by decide +kernel
private theorem fact_216_checked : F216*T216 = factorial 216 := by
  change F216*T216 = factFrom 1 0 (200+16)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_216 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 216) : factorial 216/Q+1 ≠ y^2 := by
  rw [T_eq_216] at hd
  exact exclude exps216 certs216 fact_216_checked (by decide +kernel) (by decide +kernel)
    sBound216 matches216 check216 hQ hd
private noncomputable def F217 : Nat := 0x1d5c19f4dd2042b082e19b1309852a55cb529d4082be64cf85a7ceadc6d7cbd323d26fd565faa36a6eb9262d73545f9163bc6964d2a8295193cc916e29601de59f53533e5d38c0e311445006965bddae363e24a051075113d7d4c7e0a81b8035bc6cde6dcbd3eaac166e4af5de4ba4a4e60819385423fd530644b18bf6084724795d8eef32ad6b87ba75f4c099bec4a500000000000000000000000000000000000000000000000000000
private noncomputable def T217 : Nat := 47089
private noncomputable def S217 : Nat := 217
private noncomputable def exps217 : List (Nat × Nat) := [(7, 2), (31, 2)]
private noncomputable def certs217 : List (Nat × Gap) := [(1,⟨rootShift (F217*1) 0xbcfbbf22de735dc71839631 681 3, 32, 163, 11, 56⟩), (31,⟨rootShift (F217*31) 0x10f8a12710f5330e2a96caa4 683 3, 25, 38, 127, 193⟩), (7,⟨rootShift (F217*7) 0x8edba69fc6a1d41d463762b 682 3, 69, 149, 44, 95⟩), (217,⟨rootShift (F217*217) 0x19a8765feb4b4c36d481c60e 685 3, 21, 52, 82, 203⟩)]
private theorem check217 : (certs217.all fun (r,w) => w.check (F217*r) S217) = true := by decide +kernel
private theorem sBound217 : T217 < (S217+1)^2 := by decide +kernel
private theorem matches217 : (certs217.map Prod.fst) = cores (exps217.map Prod.fst) := by decide +kernel
private theorem T_eq_217 : divProd 217 = T217 := by decide +kernel
private theorem fact_217_checked : F217*T217 = factorial 217 := by
  change F217*T217 = factFrom 1 0 (200+17)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_217 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 217) : factorial 217/Q+1 ≠ y^2 := by
  rw [T_eq_217] at hd
  exact exclude exps217 certs217 fact_217_checked (by decide +kernel) (by decide +kernel)
    sBound217 matches217 check217 hQ hd
private noncomputable def F218 : Nat := 0x18c5d860d9efd499c9a9abbb6a8ac025cb495aa368bd47fcc52c5d9d1d0c4649c360790351f5a1c8b79959f13d559730073dbde681c38cbc23c23321a715e985097741b39b6b3fc784d24e1c3cb193e79abffc1b1ad3f9f2824f04ecedfd8d8d0c1308cc31669a21fb5932fbaf67be20bb81938e1a0a7ec9c862a64456786819e3ed5e3db552fef940aa1b03a1235a9c4480000000000000000000000000000000000000000000000000000
private noncomputable def T218 : Nat := 47524
private noncomputable def S218 : Nat := 218
private noncomputable def exps218 : List (Nat × Nat) := [(2, 2), (109, 2)]
private noncomputable def certs218 : List (Nat × Gap) := [(1,⟨rootShift (F218*1) 0x19b79467ee6b45a5dc3b0acd 685 3, 29, 49, 103, 174⟩), (109,⟨rootShift (F218*109) 0x13b4bd953b1d16a7c7defbd6 688 3, 47, 161, 40, 137⟩), (2,⟨rootShift (F218*2) 0x122f4b3a47bcb094786e2534 685 3, 17, 207, 6, 73⟩), (218,⟨rootShift (F218*218) 0x1bde572c12a5a85f6c914f7e 689 3, 109, 175, 38, 61⟩)]
private theorem check218 : (certs218.all fun (r,w) => w.check (F218*r) S218) = true := by decide +kernel
private theorem sBound218 : T218 < (S218+1)^2 := by decide +kernel
private theorem matches218 : (certs218.map Prod.fst) = cores (exps218.map Prod.fst) := by decide +kernel
private theorem T_eq_218 : divProd 218 = T218 := by decide +kernel
private theorem fact_218_checked : F218*T218 = factorial 218 := by
  change F218*T218 = factFrom 1 0 (200+18)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_218 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 218) : factorial 218/Q+1 ≠ y^2 := by
  rw [T_eq_218] at hd
  exact exclude exps218 certs218 fact_218_checked (by decide +kernel) (by decide +kernel)
    sBound218 matches218 check218 hQ hd
theorem band_209_219 {n Q y : Nat} (lo : 209 ≤ n) (hi : n < 219) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn209 : n=209
  · subst n; exact exclude_209 hQ hd
  by_cases hn210 : n=210
  · subst n; exact exclude_210 hQ hd
  by_cases hn211 : n=211
  · subst n; exact exclude_211 hQ hd
  by_cases hn212 : n=212
  · subst n; exact exclude_212 hQ hd
  by_cases hn213 : n=213
  · subst n; exact exclude_213 hQ hd
  by_cases hn214 : n=214
  · subst n; exact exclude_214 hQ hd
  by_cases hn215 : n=215
  · subst n; exact exclude_215 hQ hd
  by_cases hn216 : n=216
  · subst n; exact exclude_216 hQ hd
  by_cases hn217 : n=217
  · subst n; exact exclude_217 hQ hd
  by_cases hn218 : n=218
  · subst n; exact exclude_218 hQ hd
  omega

private noncomputable def F219 : Nat := 0x14ffd15f6528d51317acc67c704915e918af9f8d9f6a3d1cf84ec22153bf19510c35a19c8cb086bf5925eb3cbae09b92c6b8fe94ba618b1402c4ac418ca12b020842ead11b5313a28888d8756a50e7097e7bc36ba6de894310fad6212afaf77ef593dc68446575075cd2f8f873b7ebf602e3aa3f60d9bc9b85599d0cbdaea66ad76fb1e0665c8240d664f1621bc9f7f7c9c600000000000000000000000000000000000000000000000000000
private noncomputable def T219 : Nat := 47961
private noncomputable def S219 : Nat := 219
private noncomputable def exps219 : List (Nat × Nat) := [(3, 2), (73, 2)]
private noncomputable def certs219 : List (Nat × Gap) := [(1,⟨rootShift (F219*1) 0x1beeaf59905d85db2b00e819 689 3, 9, 62, 26, 179⟩), (73,⟨rootShift (F219*73) 0x344eca393f630369ee120429 692 3, 19, 60, 51, 161⟩), (3,⟨rootShift (F219*3) 0x1020732bc782b1a376962d0f 689 3, 32, 175, 15, 82⟩), (219,⟨rootShift (F219*219) 0x3c665a33822890c9a74b414c 693 3, 4, 111, 7, 194⟩)]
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
private noncomputable def F220 : Nat := 0x20c96d105f040f860ebf70a225040e5abf7d255004011d2afe65b8bb7a90f7407b666bbdf058bd89163a71ca2801322f827e9bf00d16e6316d1b5a6f59a544bc60497b88432cc87e5a3e2d522aaeb5766c40d21f88aa6f8e86e11fc3870f81505231f4bc2f4a92e92e2e9545f51372a5f87688b6ad5f970711a96654c80ccae032a6dcd6f50f9ae4a4dba78468726be6800000000000000000000000000000000000000000000000000
private noncomputable def T220 : Nat := 113379904000000
private noncomputable def S220 : Nat := 10648000
private noncomputable def exps220 : List (Nat × Nat) := [(2, 12), (5, 6), (11, 6)]
private noncomputable def certs220 : List (Nat × Gap) := [(1,⟨rootShift (F220*1) 0xb2d586d36d98be293f27bee 677 3, 1218197, 2943630, 3579792, 8650147⟩), (11,⟨rootShift (F220*11) 0xd7ae9940c7802d36bda15ab 679 3, 3718400, 5711271, 4087831, 6278698⟩), (5,⟨rootShift (F220*5) 0x9ff43e06f17469b729bbffe 678 3, 660997, 3914731, 1498854, 8876909⟩), (55,⟨rootShift (F220*55) 0xc0e97038e21f09c280160ad 680 3, 3043333, 9573525, 550190, 1730753⟩), (2,⟨rootShift (F220*2) 0xfce8db1d2bb89b06c4eb8aa 678 3, 8151873, 10157593, 511384, 637207⟩), (22,⟨rootShift (F220*22) 0x98829dfbb7d5f4676fe47b9 679 3, 788481, 3022595, 2513186, 9634149⟩), (10,⟨rootShift (F220*10) 0xe2358f4262f71828cdba510 679 3, 3482597, 3533085, 8659518, 8785057⟩), (110,⟨rootShift (F220*110) 0x8868c742b91578b0bef4462 680 3, 930618, 6453991, 692191, 4800460⟩)]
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
private noncomputable def F221 : Nat := 0xf4c5da6b26de9fe97dbfbb5cde91bfed675689a383a658850d0006bda95cec0e8c3bfc56c9c33ffd20d5ba774621544768a5ac63f2a25ee6e2b4d3ba459526f9a1867e1caa079259957cb05f09aef8c5890241a3ceebcfda5d692fcf0a6b09e02b1cb5f362eb2136e1e67b8b1a9234546c9f3cd2fed0b0995afb6484e081ebdba9c6066339670f076113f4f757476a09fdcb90800000000000000000000000000000000000000000000000000000
private noncomputable def T221 : Nat := 48841
private noncomputable def S221 : Nat := 221
private noncomputable def exps221 : List (Nat × Nat) := [(13, 2), (17, 2)]
private noncomputable def certs221 : List (Nat × Gap) := [(1,⟨rootShift (F221*1) 0x20b9c46b94524b38e33505e1 696 3, 16, 109, 21, 143⟩), (17,⟨rootShift (F221*17) 0x7efe8327d1e1dbea50254983 699 3, 63, 68, 164, 177⟩), (13,⟨rootShift (F221*13) 0x244e4c5cf3ef0c86d5038aa3 698 3, 110, 221, 1, 2⟩), (221,⟨rootShift (F221*221) 0x4671966ac74bb30631ec8d63 700 3, 167, 169, 84, 85⟩)]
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
private noncomputable def F222 : Nat := 0x117b9334b21caed33a9127e3f440ab74c7b2e5ee127c051894a327aa42e2590fc1a8ff36ef1f7a6f58131a7a3bfba4b2adaf85a63bbff4dcfa4ab813d9123e2d12dfd17baf1e581e136c1ab445de9dae03e00ce21bd2e01ebc5663a73b3b09d9629ec2ab07c6717e59f97064c548ee5a60cc7ca81f537dfdc04a5c4057511b20d461cf21c1961c37ad992289a3de6e1ed4d14700000000000000000000000000000000000000000000000000000
private noncomputable def T222 : Nat := 2428912656
private noncomputable def S222 : Nat := 49284
private noncomputable def exps222 : List (Nat × Nat) := [(2, 4), (3, 4), (37, 4)]
private noncomputable def certs222 : List (Nat × Gap) := [(1,⟨rootShift (F222*1) 0x3d39d7cf80a02957973bfc9a 693 3, 17699, 41478, 4253, 9967⟩), (37,⟨rootShift (F222*37) 0x28430e4086d64eba502f7d73 695 3, 36899, 46406, 5360, 6741⟩), (3,⟨rootShift (F222*3) 0x23594c27b7dac90aaf20a9c0 693 3, 1678, 2561, 30757, 46942⟩), (111,⟨rootShift (F222*111) 0x2e7d900f5077e020e86f7a68 696 3, 6570, 22721, 14231, 49215⟩), (2,⟨rootShift (F222*2) 0x2b4b14a76b51a8467406f215 693 3, 31881, 40859, 10685, 13694⟩), (74,⟨rootShift (F222*74) 0x38f060bf570dd55ac0b4b4c6 696 3, 35538, 38495, 19085, 20673⟩), (6,⟨rootShift (F222*6) 0x31fda3a46c61fec3a7a6d91b 694 3, 1090, 46173, 147, 6227⟩), (222,⟨rootShift (F222*222) 0x20dfacfbb444c4087e4c6e29 696 3, 46189, 47374, 33755, 34621⟩)]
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
private noncomputable def F223 : Nat := 0x9e30d0769c51720c88bfb774b5e5596be3cd20bc0c9aa93ddb99585140ac1920cec98b14959322aa2261805d08210d87b5ed23c5aa6b27668bd9da10704edfbdb225ac639cc7548137d53abfc94d0b356911a70e7f500b0626c6ed1dc87ab6347e9f0131a493c140ce28df17e5b672ee438cba3598ba446511bd457500803347321b2a0722213811d96f575a960941bd6b56441cdf07000000000000000000000000000000000000000000000000000000
private noncomputable def T223 : Nat := 223
private noncomputable def S223 : Nat := 14
private noncomputable def exps223 : List (Nat × Nat) := [(223, 1)]
private noncomputable def certs223 : List (Nat × Gap) := [(1,⟨rootShift (F223*1) 0xa2d4f7bf03ade6b04f695e80 708 3, 7, 8, 8, 9⟩), (223,⟨rootShift (F223*223) 0xae76e917d8e1602f36094bfd 712 3, 5, 13, 2, 5⟩)]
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
private noncomputable def F224 : Nat := 0x10ca95bd3b8fb47e2b7c7581335ed2660523fc1a3c77b01d98ac4006accca4ac114220f3171ca419accc47b04ff23486013ef6225addd8a65edf4cbf49edf5d7e8bf883ce630c9dd5ed58c59ff386ab71e8321601cde0b9e7fe3a47e6aab581c9a3e1db4efe9e8ad1672578ffe6da12e63048101ed4513a4ace7b09cd0f8c94328b3b18a1a130830cef5236cd9a7b1ae2512fb3649f800000000000000000000000000000000000000000000000
private noncomputable def T224 : Nat := 126324651851776
private noncomputable def S224 : Nat := 11239424
private noncomputable def exps224 : List (Nat × Nat) := [(2, 30), (7, 6)]
private noncomputable def certs224 : List (Nat × Gap) := [(1,⟨rootShift (F224*1) 0x3e79441270957e2237e9ef0a 693 3, 2246897, 4495045, 3514930, 7031817⟩), (7,⟨rootShift (F224*7) 0x2f39c5cbbc12a6dd77aa47db 694 3, 658307, 2594318, 2504189, 9868743⟩), (2,⟨rootShift (F224*2) 0x2c2cf25fe4a3bdf5210803d8 693 3, 7775521, 9121093, 6854499, 8040686⟩), (14,⟨rootShift (F224*14) 0x2164c29d908323690957c78b 694 3, 6170302, 8762477, 2826405, 4013792⟩)]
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
private noncomputable def F225 : Nat := 0xbd6ec4574604075f61d8f41e1910b8e4fee61e16d161b8e44276a1ffa4ebec76ce3128e7321468aa905762424ffc42415de10b13eb51ed85a5b3bc1a308a34560433d18ecd3c6c6de77ac773ef088d6b1b5ef3ab3fb86e81db0204f65bcac721508dd03e8c251ebee4c5871625c1fb763c848601930799a23a95eaf84052c832987e030ea273ef6aa85f2315303e513b418cdb820000000000000000000000000000000000000000000000000000000
private noncomputable def T225 : Nat := 38443359375
private noncomputable def S225 : Nat := 196069
private noncomputable def exps225 : List (Nat × Nat) := [(3, 9), (5, 9)]
private noncomputable def certs225 : List (Nat × Gap) := [(1,⟨rootShift (F225*1) 0x4a6661855cb82604bb920774 702 3, 8339, 54824, 22477, 147773⟩), (5,⟨rootShift (F225*5) 0x428b99db650c79d1747a1d44 703 3, 6796, 156881, 3653, 84327⟩), (3,⟨rootShift (F225*3) 0x55e8ddc79ac7f9e7acc23047 703 3, 37133, 146476, 45748, 180459⟩), (15,⟨rootShift (F225*15) 0x4cd70484c480a3a0f1bd4d79 704 3, 134612, 173403, 87879, 113203⟩)]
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
private noncomputable def F226 : Nat := 0x780a608d4e844781484a287da927ac74c857ce46c967280ae3257f73d4717f254250c70fca342c0043a03a3c0c09e6753b82f7410bbe1aef815ff60ce79181d5990049c04dce9571725d341c3650c3d1684db26248a0365b47bd08f883c5438fa02a93d488bb859e29ed8256ef374be3a74b188322fb576d9077e9ebea8be6fb7df5b1a0dc6b9ff126a1624839dbaebc5f05275165bbf3f0000000000000000000000000000000000000000000000000000000
private noncomputable def T226 : Nat := 51076
private noncomputable def S226 : Nat := 226
private noncomputable def exps226 : List (Nat × Nat) := [(2, 2), (113, 2)]
private noncomputable def certs226 : List (Nat × Gap) := [(1,⟨rootShift (F226*1) 0x175d94aa4d0f801170e7329eb 716 3, 99, 175, 43, 76⟩), (113,⟨rootShift (F226*113) 0x11959926eacf2f66ccb683cb9 719 3, 2, 11, 41, 225⟩), (2,⟨rootShift (F226*2) 0x10859dc54db5c0ca98e15eea0 716 3, 33, 76, 76, 175⟩), (226,⟨rootShift (F226*226) 0x18de38a6f5eec7fa1db86c49a 720 3, 31, 32, 218, 225⟩)]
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
private noncomputable def F227 : Nat := 0x5d8df667a0e54fca5ddaebb68f490f83b3f38e9f630f09511c2f4568c1ddc45b85c2fc63ea52d11ae4b46be2b451e73ff5b57dbb0daad4f611104dbee6a982f3fc121d7a83a3b4b03e656b90ccc4c9dcc00e2dba6121fcdcfbd4ef71ce92493b7b8faede6fe0458ed8253ec8c8c75481186da2c693cf6a8f3fcbb4ab00f7b0b09896efc3a24950d2ed5f5e9cd2379a1a86fe00388c0d8f8957c0000000000000000000000000000000000000000000000000000000
private noncomputable def T227 : Nat := 227
private noncomputable def S227 : Nat := 15
private noncomputable def exps227 : List (Nat × Nat) := [(227, 1)]
private noncomputable def certs227 : List (Nat × Gap) := [(1,⟨rootShift (F227*1) 0x34ef31151242d51c2f5b11435 724 3, 13, 15, 7, 8⟩), (227,⟨rootShift (F227*227) 0x3836c9762d695395d9fdd95d4 728 3, 2, 7, 3, 10⟩)]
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
private noncomputable def F228 : Nat := 0x940a00ac02d0cdb76b6e842f53f68eb63801abcc13085ae3c6f8278129106f3c49729ff0816d34be48977b983d8023b21029add975333a70ff083120e9685113ec407e0106cebb559d8627ef0227ab9e8f1bb05d986cdcd77b9c7d0ba637fc640f89e85499670120f39bed8d65bbdc9604206538c4115a545f94af09a4f1a2a43aae640b11f4c66bd383ccc72840595abb545ca125f4500000000000000000000000000000000000000000000000000000
private noncomputable def T228 : Nat := 140478247931904
private noncomputable def S228 : Nat := 11852352
private noncomputable def exps228 : List (Nat × Nat) := [(2, 12), (3, 6), (19, 6)]
private noncomputable def certs228 : List (Nat × Gap) := [(1,⟨rootShift (F228*1) 0xa852853be6d7b343db313254 708 3, 9891520, 10627089, 1547249, 1662308⟩), (19,⟨rootShift (F228*19) 0x9a7692cfccb7af1a5da9ee70 710 3, 2312486, 8121407, 1282651, 4504646⟩), (3,⟨rootShift (F228*3) 0xc25ca5ac183494868ce95d1e 709 3, 3300119, 11413788, 1333383, 4611637⟩), (57,⟨rootShift (F228*57) 0xb25bd4b535956f7434e7acea 711 3, 5429953, 7056300, 6620308, 8603183⟩), (2,⟨rootShift (F228*2) 0xee0b32cbe0b202d324294b1f 709 3, 37597, 1550567, 285336, 11767763⟩), (38,⟨rootShift (F228*38) 0xda71a4ca417629543e7d1a47 711 3, 4033967, 6152675, 7225724, 11020797⟩), (6,⟨rootShift (F228*6) 0x896f433aab39dfe4ea66ceae 709 3, 804823, 1974686, 4337880, 10643273⟩), (114,⟨rootShift (F228*114) 0xfc3cc089a60247506fab9caa 712 3, 2582532, 5225819, 3358163, 6795328⟩)]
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

private noncomputable def F229 : Nat := 0x49e218d41ec4985f64d6df9e907046cc96a11c66478ee3ef9a2e24e496fa4f0df746d8aa38119f3b2915ac236d3f9e8c36df706734ef2566c3c1cc25fed1667706d59e5fbcedccb61f86c04ebe76791ae17c3284ecad835dd4b14d88f48eeeed85b89cad9282316eab1a89f138efcaf06376b548aac311bb58f5b391fc279bfdb6c1532193adbe60538e0d0c00d401276b139fd4a83ac5970ad89500000000000000000000000000000000000000000000000000000000
private noncomputable def T229 : Nat := 229
private noncomputable def S229 : Nat := 15
private noncomputable def exps229 : List (Nat × Nat) := [(229, 1)]
private noncomputable def certs229 : List (Nat × Gap) := [(1,⟨rootShift (F229*1) 0x7721b364a360181e631d4c009 732 3, 2, 3, 9, 13⟩), (229,⟨rootShift (F229*229) 0x7df584459f6968db81110a32c 736 3, 5, 14, 4, 11⟩)]
private theorem check229 : (certs229.all fun (r,w) => w.check (F229*r) S229) = true := by decide +kernel
private theorem sBound229 : T229 < (S229+1)^2 := by decide +kernel
private theorem matches229 : (certs229.map Prod.fst) = cores (exps229.map Prod.fst) := by decide +kernel
private theorem T_eq_229 : divProd 229 = T229 := by decide +kernel
private theorem fact_229_checked : F229*T229 = factorial 229 := by
  change F229*T229 = factFrom 1 0 (200+29)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_229 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 229) : factorial 229/Q+1 ≠ y^2 := by
  rw [T_eq_229] at hd
  exact exclude exps229 certs229 fact_229_checked (by decide +kernel) (by decide +kernel)
    sBound229 matches229 check229 hQ hd
private noncomputable def F230 : Nat := 0x5b22263352e747dbf4f34822cf273556d0a3863dde1b35afae29e40e444b5a1061a098e4c4ff77197a09b63d88e9171ebf12e67388aba9812a522082d5ae48aa6d42bcfdcd737a00dfbf58f5cd6b370b760b484eadb6728c71d69306b24f3442a228c17c973493fc619f8cce4c0b0b5594691b192dae69b21219f85815c46e95da3cf71b825f5d170d6dd9cca7f1cc331c052134502f706b3360000000000000000000000000000000000000000000000000000000
private noncomputable def T230 : Nat := 2798410000
private noncomputable def S230 : Nat := 52900
private noncomputable def exps230 : List (Nat × Nat) := [(2, 4), (5, 4), (23, 4)]
private noncomputable def certs230 : List (Nat × Gap) := [(1,⟨rootShift (F230*1) 0x35a204f6f16f6e8fc441b4300 724 3, 2318, 26985, 2265, 26368⟩), (23,⟨rootShift (F230*23) 0x2cbba0b72b4a43dfed932be7b 726 3, 10147, 14822, 33191, 48483⟩), (5,⟨rootShift (F230*5) 0x2ff880af831aeb7539741cddf 725 3, 1671, 3722, 22730, 50629⟩), (115,⟨rootShift (F230*115) 0x2802a5b43535aa9c253415235 727 3, 19159, 36926, 19916, 38385⟩), (2,⟨rootShift (F230*2) 0x25ec96fe5ae621abc25c6ada9 724 3, 3677, 7588, 22172, 45755⟩), (46,⟨rootShift (F230*46) 0x3f430c1e6620daa6e79c6994e 727 3, 1325, 4371, 15281, 50410⟩), (10,⟨rootShift (F230*10) 0x21eba070b9eab2cf6935e111d 725 3, 9278, 46909, 1305, 6598⟩), (230,⟨rootShift (F230*230) 0x38954a6b469c5a1a9afaa794c 728 3, 244, 1185, 10729, 52106⟩)]
private theorem check230 : (certs230.all fun (r,w) => w.check (F230*r) S230) = true := by decide +kernel
private theorem sBound230 : T230 < (S230+1)^2 := by decide +kernel
private theorem matches230 : (certs230.map Prod.fst) = cores (exps230.map Prod.fst) := by decide +kernel
private theorem T_eq_230 : divProd 230 = T230 := by decide +kernel
private theorem fact_230_checked : F230*T230 = factorial 230 := by
  change F230*T230 = factFrom 1 0 (200+30)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_230 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 230) : factorial 230/Q+1 ≠ y^2 := by
  rw [T_eq_230] at hd
  exact exclude exps230 certs230 fact_230_checked (by decide +kernel) (by decide +kernel)
    sBound230 matches230 check230 hQ hd
private noncomputable def F231 : Nat := 0x50d1a41aa16ebec1554cc403cedbde815761d5c2cae09bca4756480319a13ab9d7cb3ad4b3c678fd757cd0cbac695b7cff4b0a09526fb4c09b01439cd5fe8b0cbf76a4a25b7b39419daba893845f5fd10eddcb05d6e6981eded99017ce4db7cf9df0c1d48a79f5ec346cfe2422a9a0d8dcb479e6f3e6451fc825b665e4a9ef50d1dcf1a01f3350758b11a1058d48c41084bb0b17e1e28485af9a00000000000000000000000000000000000000000000000000000000
private noncomputable def T231 : Nat := 2847396321
private noncomputable def S231 : Nat := 53361
private noncomputable def exps231 : List (Nat × Nat) := [(3, 4), (7, 4), (11, 4)]
private noncomputable def certs231 : List (Nat × Gap) := [(1,⟨rootShift (F231*1) 0x38f3dcd31c443254b8f36d311 728 3, 45485, 53277, 718, 841⟩), (11,⟨rootShift (F231*11) 0x2257fcea501ffe5694132a0ce 729 3, 3188, 39393, 2173, 26851⟩), (7,⟨rootShift (F231*7) 0x2b0d5715162f2e856266ce54c 729 3, 30656, 49671, 7479, 12118⟩), (77,⟨rootShift (F231*77) 0x67d879056913f1a582742d66c 731 3, 3439, 6027, 29379, 51488⟩), (3,⟨rootShift (F231*3) 0x20e1b006350f79a36981da556 728 3, 4388, 8885, 23349, 47278⟩), (33,⟨rootShift (F231*33) 0x27a81cfbf6e7e04ed409ecda9 730 3, 10517, 12196, 35848, 41571⟩), (21,⟨rootShift (F231*21) 0x31b658f0b2e2120c3e39a19be 730 3, 24657, 47624, 17114, 33055⟩), (231,⟨rootShift (F231*231) 0x77e91ae03bbb71a4d8f310bce 732 3, 181, 38447, 251, 53316⟩)]
private theorem check231 : (certs231.all fun (r,w) => w.check (F231*r) S231) = true := by decide +kernel
private theorem sBound231 : T231 < (S231+1)^2 := by decide +kernel
private theorem matches231 : (certs231.map Prod.fst) = cores (exps231.map Prod.fst) := by decide +kernel
private theorem T_eq_231 : divProd 231 = T231 := by decide +kernel
private theorem fact_231_checked : F231*T231 = factorial 231 := by
  change F231*T231 = factFrom 1 0 (200+31)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_231 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 231) : factorial 231/Q+1 ≠ y^2 := by
  rw [T_eq_231] at hd
  exact exclude exps231 certs231 fact_231_checked (by decide +kernel) (by decide +kernel)
    sBound231 matches231 check231 hQ hd
private noncomputable def F232 : Nat := 0x47fccbb236ee4f441ecd88243a460e2df595519f16ccb05f001ae60d0102be3cfec1414891dd5266fb3633e8f287e2aa24ff638b321dc2de44a2b1671461abfea3ae956c68afe8579552c468bc775cb6e1fc1d08b89fb4360c01d484e85057801438942fa3ba19b0b775e9cd8b08ff8734df6e4156457517c1d5216eed34e9555d041d1a5eb786d48ad76ca01d7ae040589cd5610de8c52b556f7fc9000000000000000000000000000000000000000000000000000000
private noncomputable def T232 : Nat := 2897022976
private noncomputable def S232 : Nat := 53824
private noncomputable def exps232 : List (Nat × Nat) := [(2, 12), (29, 4)]
private noncomputable def certs232 : List (Nat × Gap) := [(1,⟨rootShift (F232*1) 0x78b0a7041941a0b7759f5cc08 732 3, 27204, 47981, 11729, 20687⟩), (29,⟨rootShift (F232*29) 0x59a5750f8c641624709443415 734 3, 4668, 24305, 8117, 42263⟩), (2,⟨rootShift (F232*2) 0x55573b80b172a079c54bb9b7e 732 3, 27218, 41141, 21367, 32297⟩), (58,⟨rootShift (F232*58) 0x7ec76f082829b23d651331c4f 735 3, 29881, 35126, 27568, 32407⟩)]
private theorem check232 : (certs232.all fun (r,w) => w.check (F232*r) S232) = true := by decide +kernel
private theorem sBound232 : T232 < (S232+1)^2 := by decide +kernel
private theorem matches232 : (certs232.map Prod.fst) = cores (exps232.map Prod.fst) := by decide +kernel
private theorem T_eq_232 : divProd 232 = T232 := by decide +kernel
private theorem fact_232_checked : F232*T232 = factorial 232 := by
  change F232*T232 = factFrom 1 0 (200+32)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_232 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 232) : factorial 232/Q+1 ≠ y^2 := by
  rw [T_eq_232] at hd
  exact exclude exps232 certs232 fact_232_checked (by decide +kernel) (by decide +kernel)
    sBound232 matches232 check232 hQ hd
private noncomputable def F233 : Nat := 0x308e833131125fbc3aaf2a4a3024b682d6f2281860ede03fcf4b14bfe1d856bbb645d061f41fcf0bb5869e34fa9dc146fc0139c7c0f5902be27f956d4f70d6d66bcdd39ab9efb585da08fe3a45ae1abbfd3789013cc09c8b13dab8c6072f479a349baf0faf75a841b94a3f3c77edd97415dd4c5f5f020d006e9aab9b716cc85a57c3f525a446f6886357d93d72cc7c8c750946e33544dba4e8025b8b5ed19000000000000000000000000000000000000000000000000000000000
private noncomputable def T233 : Nat := 233
private noncomputable def S233 : Nat := 15
private noncomputable def exps233 : List (Nat × Nat) := [(233, 1)]
private noncomputable def certs233 : List (Nat × Gap) := [(1,⟨rootShift (F233*1) 0x125e7690e8c0a0d4ff5570701a 747 3, 9, 11, 5, 6⟩), (233,⟨rootShift (F233*233) 0x134119004f1ed2cbe922f3222e 751 3, 3, 8, 5, 13⟩)]
private theorem check233 : (certs233.all fun (r,w) => w.check (F233*r) S233) = true := by decide +kernel
private theorem sBound233 : T233 < (S233+1)^2 := by decide +kernel
private theorem matches233 : (certs233.map Prod.fst) = cores (exps233.map Prod.fst) := by decide +kernel
private theorem T_eq_233 : divProd 233 = T233 := by decide +kernel
private theorem fact_233_checked : F233*T233 = factorial 233 := by
  change F233*T233 = factFrom 1 0 (200+33)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_233 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 233) : factorial 233/Q+1 ≠ y^2 := by
  rw [T_eq_233] at hd
  exact exclude exps233 certs233 fact_233_checked (by decide +kernel) (by decide +kernel)
    sBound233 matches233 check233 hQ hd
private noncomputable def F234 : Nat := 0x4542af82f0d99a5b1544289301fcd5590381134989b7cec8be259e644604a53835ba9d542b6786318632571ff65330dc1cfc4d7ab79a450a275ead8f338e1fbfd8870f078c006e18588d4329e968c42656cf86f87a49fb5408dae3ba9018614e524aa2936cc4b7ecb1dde4251060d4d8b04884b87cd512961ee94bd5239c840eb130b7cece2863fd6dacc66dbf1bec4bc4c69e743b111c2491329680000000000000000000000000000000000000000000000000000000
private noncomputable def T234 : Nat := 164170508913216
private noncomputable def S234 : Nat := 12812904
private noncomputable def exps234 : List (Nat × Nat) := [(2, 6), (3, 12), (13, 6)]
private noncomputable def certs234 : List (Nat × Gap) := [(1,⟨rootShift (F234*1) 0x7b0b06f0a8f9a897e21842b4b 732 3, 877694, 7417457, 1029035, 8696451⟩), (13,⟨rootShift (F234*13) 0x4440843a90db5cbce494508b5 733 3, 4986727, 11367333, 4184474, 9538583⟩), (3,⟨rootShift (F234*3) 0x4709f8c6a3806d3e713ff4143 732 3, 1613102, 11326633, 960821, 6746546⟩), (39,⟨rootShift (F234*39) 0x4ecf8633ff5a74329f0b0d469 734 3, 1073300, 4638041, 1946261, 8410359⟩), (2,⟨rootShift (F234*2) 0x57012cf8b61c9810ae7590f9b 732 3, 2624507, 4927173, 4515371, 8477026⟩), (26,⟨rootShift (F234*26) 0x6085dead24a2ad0c67824c87e 734 3, 1061006, 1097959, 11862089, 12275225⟩), (6,⟨rootShift (F234*6) 0x6476d9127057c30fcb89c9fdf 733 3, 6155147, 9767927, 4657338, 7390975⟩), (78,⟨rootShift (F234*78) 0x6f747fffb204b38233fe72047 735 3, 4194825, 7903207, 3672493, 6919114⟩)]
private theorem check234 : (certs234.all fun (r,w) => w.check (F234*r) S234) = true := by decide +kernel
private theorem sBound234 : T234 < (S234+1)^2 := by decide +kernel
private theorem matches234 : (certs234.map Prod.fst) = cores (exps234.map Prod.fst) := by decide +kernel
private theorem T_eq_234 : divProd 234 = T234 := by decide +kernel
private theorem fact_234_checked : F234*T234 = factorial 234 := by
  change F234*T234 = factFrom 1 0 (200+34)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_234 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 234) : factorial 234/Q+1 ≠ y^2 := by
  rw [T_eq_234] at hd
  exact exclude exps234 certs234 fact_234_checked (by decide +kernel) (by decide +kernel)
    sBound234 matches234 check234 hQ hd
private noncomputable def F235 : Nat := 0x2c0190af3a7911ac855ad13ee51cc758e029e12797814047b8144644cf6db4efd286e1383aa20948ddf81aaa588ac435f51ea02fc3f0863586746496d1bd932e27f2a17bf1ec7ca387615bd95b14f2041fe51000e43de9ec7193a0cd4615f8e22decb81c443751f5e9ce5c7577240b4757a9854ab0463dd7c0d59f37e58fa27a85e3a94313646e86c151720c058791cba6c40efe3d000c21d5b450bc420b0be000000000000000000000000000000000000000000000000000000000
private noncomputable def T235 : Nat := 55225
private noncomputable def S235 : Nat := 235
private noncomputable def exps235 : List (Nat × Nat) := [(5, 2), (47, 2)]
private noncomputable def certs235 : List (Nat × Gap) := [(1,⟨rootShift (F235*1) 0x134b9e62a18c75970cdfca6ba9 751 3, 142, 179, 119, 150⟩), (47,⟨rootShift (F235*47) 0x168423b6d6fbad46f5ee7a7da1 754 3, 39, 148, 34, 129⟩), (5,⟨rootShift (F235*5) 0x11422117f3d1772c1d7bea21bd 752 3, 46, 51, 175, 194⟩), (235,⟨rootShift (F235*235) 0x284734cabcd781f60e25f7a958 755 3, 61, 212, 40, 139⟩)]
private theorem check235 : (certs235.all fun (r,w) => w.check (F235*r) S235) = true := by decide +kernel
private theorem sBound235 : T235 < (S235+1)^2 := by decide +kernel
private theorem matches235 : (certs235.map Prod.fst) = cores (exps235.map Prod.fst) := by decide +kernel
private theorem T_eq_235 : divProd 235 = T235 := by decide +kernel
private theorem fact_235_checked : F235*T235 = factorial 235 := by
  change F235*T235 = factFrom 1 0 (200+35)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_235 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 235) : factorial 235/Q+1 ≠ y^2 := by
  rw [T_eq_235] at hd
  exact exclude exps235 certs235 fact_235_checked (by decide +kernel) (by decide +kernel)
    sBound235 matches235 check235 hQ hd
private noncomputable def F236 : Nat := 0x2ba24beac95819b13513cd8958062a2ccd9c5315804db41f1b0cc91cd65ee968d93c6d4762c4e50858ee034f98ff5edfd7d287f37f89dc96d66bb6dc03fd190e31749518af9dad47e4330220b4b30b6b474859fc1a9246b0caafd680866157790ce4901293c81dc88f0cbfd503b02061be2b5ae97b7f4df7c7f35d6f6bf65239e1d570cc54bb38bbbbbd58a2656fd4f3be145aa21046be7152cc7162b5a9aa7e00000000000000000000000000000000000000000000000000000000
private noncomputable def T236 : Nat := 13144256
private noncomputable def S236 : Nat := 3625
private noncomputable def exps236 : List (Nat × Nat) := [(2, 6), (59, 3)]
private noncomputable def certs236 : List (Nat × Gap) := [(1,⟨rootShift (F236*1) 0x1360a36aad2135d16de1d5160f 751 3, 343, 720, 1483, 3113⟩), (59,⟨rootShift (F236*59) 0x142e8f92bd1dc890760a98c466 754 3, 1285, 2808, 1312, 2867⟩), (2,⟨rootShift (F236*2) 0x1b6766eb48b7a90a5602bed3f4 752 3, 2141, 3548, 1088, 1803⟩), (118,⟨rootShift (F236*118) 0x39153da5250ae3dc497b47ce5e 755 3, 754, 3527, 543, 2540⟩)]
private theorem check236 : (certs236.all fun (r,w) => w.check (F236*r) S236) = true := by decide +kernel
private theorem sBound236 : T236 < (S236+1)^2 := by decide +kernel
private theorem matches236 : (certs236.map Prod.fst) = cores (exps236.map Prod.fst) := by decide +kernel
private theorem T_eq_236 : divProd 236 = T236 := by decide +kernel
private theorem fact_236_checked : F236*T236 = factorial 236 := by
  change F236*T236 = factFrom 1 0 (200+36)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_236 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 236) : factorial 236/Q+1 ≠ y^2 := by
  rw [T_eq_236] at hd
  exact exclude exps236 certs236 fact_236_checked (by decide +kernel) (by decide +kernel)
    sBound236 matches236 check236 hQ hd
private noncomputable def F237 : Nat := 0x24ed0f79e667e27162be5c60f6784370b70d6144e3881aa1ea18570f62dee7b6f82b400b67fed59dbacfa45d7f3a9e42b971288245bf438cc4611920fa9ec59963d223cef2f051db28b3730ace7d5ae7b731c62b079f1c8e237164fff10bea43d038d268c039aea183aed1e81cb4db6ba968efd70566a794f882179a9a9188edde2603d835b7d1c043dba18c23b8f36b06d34fbbcbfdcf28bd503e4e04d8dd4e688000000000000000000000000000000000000000000000000000000000
private noncomputable def T237 : Nat := 56169
private noncomputable def S237 : Nat := 237
private noncomputable def exps237 : List (Nat × Nat) := [(3, 2), (79, 2)]
private noncomputable def certs237 : List (Nat × Gap) := [(1,⟨rootShift (F237*1) 0x2a20d6f8a4d3629137af915035 759 3, 40, 203, 27, 137⟩), (79,⟨rootShift (F237*79) 0x25eb1d39587400d9205a940104 762 3, 49, 51, 221, 230⟩), (3,⟨rootShift (F237*3) 0x30a5429f5edcb8117fd6878320 760 3, 95, 129, 109, 148⟩), (237,⟨rootShift (F237*237) 0x57919eb0c3c2508cd920f64fd7 763 3, 236, 237, 1, 1⟩)]
private theorem check237 : (certs237.all fun (r,w) => w.check (F237*r) S237) = true := by decide +kernel
private theorem sBound237 : T237 < (S237+1)^2 := by decide +kernel
private theorem matches237 : (certs237.map Prod.fst) = cores (exps237.map Prod.fst) := by decide +kernel
private theorem T_eq_237 : divProd 237 = T237 := by decide +kernel
private theorem fact_237_checked : F237*T237 = factorial 237 := by
  change F237*T237 = factFrom 1 0 (200+37)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_237 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 237) : factorial 237/Q+1 ≠ y^2 := by
  rw [T_eq_237] at hd
  exact exclude exps237 certs237 fact_237_checked (by decide +kernel) (by decide +kernel)
    sBound237 matches237 check237 hQ hd
private noncomputable def F238 : Nat := 0x2762bb60d7980c105725a91a45fe6c6c5bc7b81675140fffab9697aab3da35bb1e56abd8bed234532211755bea2f03b2b1261e6ce79431b349cd1079264afab85159c105c490d84542b8ac25dc9932b680296fe6e8cf743e1d10bd76550295b0f260146bf6c42ea8739fcccb6f4c8c62c5fa9803c52cb4bad59dbcef94813d26e43071483cea0a07c4566baef5bc62d5ed1925c1c3287e20339454fbf54725d9f000000000000000000000000000000000000000000000000000000000
private noncomputable def T238 : Nat := 3208542736
private noncomputable def S238 : Nat := 56644
private noncomputable def exps238 : List (Nat × Nat) := [(2, 4), (7, 4), (17, 4)]
private noncomputable def certs238 : List (Nat × Gap) := [(1,⟨rootShift (F238*1) 0x28caa6e4ee209d5e4d2f34bc2f 755 3, 1289, 8090, 8918, 55971⟩), (17,⟨rootShift (F238*17) 0x2792dc4698521c0f9e86e4f5b6 757 3, 13798, 25499, 20141, 37221⟩), (7,⟨rootShift (F238*7) 0x3dabce44a9d048ef91f5114b41 757 3, 2161, 11265, 9297, 48464⟩), (119,⟨rootShift (F238*119) 0x3bd46bdc23145c1bc065c1e3b9 759 3, 6931, 28445, 9142, 37519⟩), (2,⟨rootShift (F238*2) 0x39b023d63917c3005c0336cbcf 756 3, 28281, 38350, 15139, 20529⟩), (34,⟨rootShift (F238*34) 0x37f73343958b19d68e99af1b02 758 3, 23441, 28624, 43291, 52863⟩), (14,⟨rootShift (F238*14) 0x2b9baa1c5f59de85b7197c6721 757 3, 106, 3583, 1595, 53914⟩), (238,⟨rootShift (F238*238) 0x2a4e586b1c56fa34ef8ca9b0ae 759 3, 8285, 39674, 9184, 43979⟩)]
private theorem check238 : (certs238.all fun (r,w) => w.check (F238*r) S238) = true := by decide +kernel
private theorem sBound238 : T238 < (S238+1)^2 := by decide +kernel
private theorem matches238 : (certs238.map Prod.fst) = cores (exps238.map Prod.fst) := by decide +kernel
private theorem T_eq_238 : divProd 238 = T238 := by decide +kernel
private theorem fact_238_checked : F238*T238 = factorial 238 := by
  change F238*T238 = factFrom 1 0 (200+38)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_238 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 238) : factorial 238/Q+1 ≠ y^2 := by
  rw [T_eq_238] at hd
  exact exclude exps238 certs238 fact_238_checked (by decide +kernel) (by decide +kernel)
    sBound238 matches238 check238 hQ hd
theorem band_229_239 {n Q y : Nat} (lo : 229 ≤ n) (hi : n < 239) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn229 : n=229
  · subst n; exact exclude_229 hQ hd
  by_cases hn230 : n=230
  · subst n; exact exclude_230 hQ hd
  by_cases hn231 : n=231
  · subst n; exact exclude_231 hQ hd
  by_cases hn232 : n=232
  · subst n; exact exclude_232 hQ hd
  by_cases hn233 : n=233
  · subst n; exact exclude_233 hQ hd
  by_cases hn234 : n=234
  · subst n; exact exclude_234 hQ hd
  by_cases hn235 : n=235
  · subst n; exact exclude_235 hQ hd
  by_cases hn236 : n=236
  · subst n; exact exclude_236 hQ hd
  by_cases hn237 : n=237
  · subst n; exact exclude_237 hQ hd
  by_cases hn238 : n=238
  · subst n; exact exclude_238 hQ hd
  omega

private noncomputable def F239 : Nat := 0x1d6c467e25c6849f0c3abed6f386dd82ba4aa73a410087fe81d1c16195383150da328b5b882d146ecca02a387300ee7e4225bb85dc097423e66e6b54b793fb0a5d812d09e8a67c795dac774a1e56876f3d901902238a3359e9176524f76bc037d13011126efedcabe58f6c20c2e4d1092151c2a16d2167decb8cc1a507b85fabb2e3c36dadf4dfb590c65b53126f2d68ae954f9f83192d0610eb63ec7acadf1c015459ff0000000000000000000000000000000000000000000000000000000000
private noncomputable def T239 : Nat := 239
private noncomputable def S239 : Nat := 15
private noncomputable def exps239 : List (Nat × Nat) := [(239, 1)]
private noncomputable def certs239 : List (Nat × Gap) := [(1,⟨rootShift (F239*1) 0xbcc7c6ac89798fd9c4cc8273f2 771 3, 3, 13, 1, 4⟩), (239,⟨rootShift (F239*239) 0xc36105fdcac1b3b94c14502989 775 3, 7, 8, 8, 9⟩)]
private theorem check239 : (certs239.all fun (r,w) => w.check (F239*r) S239) = true := by decide +kernel
private theorem sBound239 : T239 < (S239+1)^2 := by decide +kernel
private theorem matches239 : (certs239.map Prod.fst) = cores (exps239.map Prod.fst) := by decide +kernel
private theorem T_eq_239 : divProd 239 = T239 := by decide +kernel
private theorem fact_239_checked : F239*T239 = factorial 239 := by
  change F239*T239 = factFrom 1 0 (200+39)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_239 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 239) : factorial 239/Q+1 ≠ y^2 := by
  rw [T_eq_239] at hd
  exact exclude exps239 certs239 fact_239_checked (by decide +kernel) (by decide +kernel)
    sBound239 matches239 check239 hQ hd
private noncomputable def F240 : Nat := 0x311a36868c2ee862a66c9b81aaf239928f61e9fd1e9972872dc37106488271f244c77ac0b68e80884d1ccca7e8678dc1d987f54fb8b408582b08940a621cf55adc9865308a9d4090117980cb831c39105b1201ec98206dc10478ee8e13c8706be4be399171a1f01251583962218b14ace082e7eb781ca5a462ebcd46575d7adfa085417e932878132133e566bb45f2d8a2b34acd81a657c9e17e4d24622cad45f0000000000000000000000000000000000000000000000000
private noncomputable def T240 : Nat := 634033809653760000000000
private noncomputable def S240 : Nat := 796262400000
private noncomputable def exps240 : List (Nat × Nat) := [(2, 40), (3, 10), (5, 10)]
private noncomputable def certs240 : List (Nat × Gap) := [(1,⟨rootShift (F240*1) 0x9222135d8a362502c4e6a7be3 739 3, 228467856369, 391056681926, 451840583153, 773392292533⟩), (5,⟨rootShift (F240*5) 0x82b496c0865b0cf471a07617b 740 3, 370785018810, 789553802741, 256172688191, 545497012713⟩), (3,⟨rootShift (F240*3) 0xa8bd6f3ab0fb7677dcb6c8b35 740 3, 532780567325, 688310116266, 85025378336, 109846025995⟩), (15,⟨rootShift (F240*15) 0x96ecf5c1d15ceb56163dfd006 741 3, 175378326069, 685328673071, 35326289294, 138045102317⟩), (2,⟨rootShift (F240*2) 0xcea9d61ae7f85d3633e36b9c4 740 3, 36657553337, 92275679219, 279908055568, 704594376743⟩), (10,⟨rootShift (F240*10) 0xb8d86b28dd4ce80ca9d973867 741 3, 318220929470, 326748799369, 757162380499, 777453259179⟩), (6,⟨rootShift (F240*6) 0xeea265d09e228a30a74003873 741 3, 579909441573, 631512352502, 195188994467, 212557775821⟩), (30,⟨rootShift (F240*30) 0xd570e9aee3b2fdf15b3f0f451 742 3, 474154119088, 770017318991, 381575015295, 619670605913⟩)]
private theorem check240 : (certs240.all fun (r,w) => w.check (F240*r) S240) = true := by decide +kernel
private theorem sBound240 : T240 < (S240+1)^2 := by decide +kernel
private theorem matches240 : (certs240.map Prod.fst) = cores (exps240.map Prod.fst) := by decide +kernel
private theorem T_eq_240 : divProd 240 = T240 := by decide +kernel
private theorem fact_240_checked : F240*T240 = factorial 240 := by
  change F240*T240 = factFrom 1 0 (200+40)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_240 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 240) : factorial 240/Q+1 ≠ y^2 := by
  rw [T_eq_240] at hd
  exact exclude exps240 certs240 fact_240_checked (by decide +kernel) (by decide +kernel)
    sBound240 matches240 check240 hQ hd
private noncomputable def F241 : Nat := 0x19c09472c8f0107374a42aa802853a403b2cf6fd6c848707317fa65178aa7ea9d3f9dd18ccdff4b239f8eef4082800bd61c52670d8e60636abdf04d0d5ecf4e8c276df7b7c303751f98cc3284f2d9be9ccd1eee36f3b2591e19309f6aacdbeecda8721f13245f104339bd7936c9465350db99f6969940cf97007e23c8111cf3c3742793c2f11230cda069c4e65526eae6f4d8f008cae38f81f2f06252a392fe672e9e404bff00000000000000000000000000000000000000000000000000000000000
private noncomputable def T241 : Nat := 241
private noncomputable def S241 : Nat := 15
private noncomputable def exps241 : List (Nat × Nat) := [(241, 1)]
private noncomputable def certs241 : List (Nat × Gap) := [(1,⟨rootShift (F241*1) 0x19392b8236d4196cb9d9ac90548 779 3, 2, 15, 1, 7⟩), (241,⟨rootShift (F241*241) 0x19ff160ae24bf7d129d925d0901 783 3, 9, 14, 2, 3⟩)]
private theorem check241 : (certs241.all fun (r,w) => w.check (F241*r) S241) = true := by decide +kernel
private theorem sBound241 : T241 < (S241+1)^2 := by decide +kernel
private theorem matches241 : (certs241.map Prod.fst) = cores (exps241.map Prod.fst) := by decide +kernel
private theorem T_eq_241 : divProd 241 = T241 := by decide +kernel
private theorem fact_241_checked : F241*T241 = factorial 241 := by
  change F241*T241 = factFrom 1 0 (200+41)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_241 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 241) : factorial 241/Q+1 ≠ y^2 := by
  rw [T_eq_241] at hd
  exact exclude exps241 certs241 fact_241_checked (by decide +kernel) (by decide +kernel)
    sBound241 matches241 check241 hQ hd
private noncomputable def F242 : Nat := 0x1b21269708743d2efc71b4e27167f749239b068abdaea3443be8c2a80b2860eda917500c6b12ecc3f0e84fd18a627ab881fef4c21185c2bd0c6b2a16e06c11c2d538e180ac3c18c6f6908c68ec05dfc0e2f6dd10adf8af1fb9570aeefb50086130a1a9befdddba892377a450d258507647255c97f711157bed9170fc051d06972d3936437e775cc137605d9b196ad38b82364137acb369d83137ad16fa8fb834acbecbe0fc0000000000000000000000000000000000000000000000000000000000
private noncomputable def T242 : Nat := 14172488
private noncomputable def S242 : Nat := 3764
private noncomputable def exps242 : List (Nat × Nat) := [(2, 3), (11, 6)]
private noncomputable def certs242 : List (Nat × Gap) := [(1,⟨rootShift (F242*1) 0xc49916b24f5e821dcc7a2df941 775 3, 89, 394, 794, 3515⟩), (11,⟨rootShift (F242*11) 0xed1b2a2e6db8f3f7c70bb7fbfa 777 3, 645, 902, 2063, 2885⟩), (2,⟨rootShift (F242*2) 0x8b040a35a7d5875c2dba864b23 775 3, 1333, 2777, 1321, 2752⟩), (22,⟨rootShift (F242*22) 0xa7a8ca80692e5b775961d784b0 777 3, 950, 3671, 81, 313⟩)]
private theorem check242 : (certs242.all fun (r,w) => w.check (F242*r) S242) = true := by decide +kernel
private theorem sBound242 : T242 < (S242+1)^2 := by decide +kernel
private theorem matches242 : (certs242.map Prod.fst) = cores (exps242.map Prod.fst) := by decide +kernel
private theorem T_eq_242 : divProd 242 = T242 := by decide +kernel
private theorem fact_242_checked : F242*T242 = factorial 242 := by
  change F242*T242 = factFrom 1 0 (200+42)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_242 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 242) : factorial 242/Q+1 ≠ y^2 := by
  rw [T_eq_242] at hd
  exact exclude exps242 certs242 fact_242_checked (by decide +kernel) (by decide +kernel)
    sBound242 matches242 check242 hQ hd
private noncomputable def F243 : Nat := 0x196f69cd96f197676cec598f690d313b41b7af744f644f4705763128517d127bdf2a6e32c47299a3fe28a1af7d49f6b2d6cd0a852d9cb1d175f39e7c1be7b611eb744dcd5000e785d175260bed8638d440e019b50cff02c44878dae6d50d3fce7d7f26f7169d4e2e8cc6c6faaa00797fd725a5962d93cf7165653c60244c793167451e7fa5a9aca95d90a1fea81d31855100ab63c8b4bf9102bca0d58117832fe5a3afda57e00000000000000000000000000000000000000000000000000000000000
private noncomputable def T243 : Nat := 14348907
private noncomputable def S243 : Nat := 3787
private noncomputable def exps243 : List (Nat × Nat) := [(3, 15)]
private noncomputable def certs243 : List (Nat × Gap) := [(1,⟨rootShift (F243*1) 0x19614a5ff6716b085dbf001755b 779 3, 167, 849, 680, 3457⟩), (3,⟨rootShift (F243*3) 0x1d4e6cc43b8e5c9ac67931fb8bb 780 3, 1043, 3474, 130, 433⟩)]
private theorem check243 : (certs243.all fun (r,w) => w.check (F243*r) S243) = true := by decide +kernel
private theorem sBound243 : T243 < (S243+1)^2 := by decide +kernel
private theorem matches243 : (certs243.map Prod.fst) = cores (exps243.map Prod.fst) := by decide +kernel
private theorem T_eq_243 : divProd 243 = T243 := by decide +kernel
private theorem fact_243_checked : F243*T243 = factorial 243 := by
  change F243*T243 = factFrom 1 0 (200+43)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_243 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 243) : factorial 243/Q+1 ≠ y^2 := by
  rw [T_eq_243] at hd
  exact exclude exps243 certs243 fact_243_checked (by decide +kernel) (by decide +kernel)
    sBound243 matches243 check243 hQ hd
private noncomputable def F244 : Nat := 0x17f2328d7c296370d0ef60a03e2618233d7fb036af9784bb3d5a7727ebb172ff80289567d4e4268e7475f3d630337c086fd3515319cf1dea12dfe0b07cbf56339124ed102988a977075f7ff74a4f781cb235aaaa177c95d1bd2d4ca6819f2c8cd6a2be1d3038cf3394777ede183bdbea2b2baf63db628f6f2f1ed7551cdc0335d72f8bd6e863022e7eab33497be097f1bc63325c9fc08baba68a17fce884f749693be9ac4befda0000000000000000000000000000000000000000000000000000000000
private noncomputable def T244 : Nat := 14526784
private noncomputable def S244 : Nat := 3811
private noncomputable def exps244 : List (Nat × Nat) := [(2, 6), (61, 3)]
private noncomputable def certs244 : List (Nat × Gap) := [(1,⟨rootShift (F244*1) 0x1a28440cac8d94526d0547e2bd9 783 3, 1162, 3029, 745, 1942⟩), (61,⟨rootShift (F244*61) 0x1acaf3ad24a268a4a9124687054 786 3, 375, 3532, 43, 405⟩), (2,⟨rootShift (F244*2) 0x127ef9978e5845c5f3ad6f2ec20 783 3, 2959, 3314, 1467, 1643⟩), (122,⟨rootShift (F244*122) 0x12f202e94f7df9525dc66bdf662 786 3, 1218, 2101, 1807, 3117⟩)]
private theorem check244 : (certs244.all fun (r,w) => w.check (F244*r) S244) = true := by decide +kernel
private theorem sBound244 : T244 < (S244+1)^2 := by decide +kernel
private theorem matches244 : (certs244.map Prod.fst) = cores (exps244.map Prod.fst) := by decide +kernel
private theorem T_eq_244 : divProd 244 = T244 := by decide +kernel
private theorem fact_244_checked : F244*T244 = factorial 244 := by
  change F244*T244 = factFrom 1 0 (200+44)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_244 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 244) : factorial 244/Q+1 ≠ y^2 := by
  rw [T_eq_244] at hd
  exact exclude exps244 certs244 fact_244_checked (by decide +kernel) (by decide +kernel)
    sBound244 matches244 check244 hQ hd
private noncomputable def F245 : Nat := 0x16a33ebfe539ade3c4fa2e6a26c02c8433504920b4d1f8a1818d52311ce17d8dae0c4ec2f02ef841c85835606ba51fcc9655a9c3d8827e2bb87cc57ae0989c34fa5e5b964f95af347e5b2e3c263fe53a9fd82d00b57d97135f4214ef575d563d4ade185535c5c081ab774516a5cc658a2d6db5cfd658242f459235869bb0dfdddb13b5289742dcb486da09bdcd3260ecab09666ac636ddbf23bb4601c064302bdd6d470a4923c4800000000000000000000000000000000000000000000000000000000000
private noncomputable def T245 : Nat := 14706125
private noncomputable def S245 : Nat := 3834
private noncomputable def exps245 : List (Nat × Nat) := [(5, 3), (7, 6)]
private noncomputable def certs245 : List (Nat × Gap) := [(1,⟨rootShift (F245*1) 0x35ce1fe84baadebbfb65bffe5c7 787 3, 1982, 2911, 975, 1432⟩), (7,⟨rootShift (F245*7) 0x28ac426fe9b81d030af2ea232d8 788 3, 369, 1037, 1049, 2948⟩), (5,⟨rootShift (F245*5) 0x301ff39ca0fcbbbcfb67198edea 788 3, 1, 2848, 1, 2847⟩), (35,⟨rootShift (F245*35) 0x2461020e8dcf47d28ff81630a37 789 3, 2113, 3724, 644, 1135⟩)]
private theorem check245 : (certs245.all fun (r,w) => w.check (F245*r) S245) = true := by decide +kernel
private theorem sBound245 : T245 < (S245+1)^2 := by decide +kernel
private theorem matches245 : (certs245.map Prod.fst) = cores (exps245.map Prod.fst) := by decide +kernel
private theorem T_eq_245 : divProd 245 = T245 := by decide +kernel
private theorem fact_245_checked : F245*T245 = factorial 245 := by
  change F245*T245 = factFrom 1 0 (200+45)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_245 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 245) : factorial 245/Q+1 ≠ y^2 := by
  rw [T_eq_245] at hd
  exact exclude exps245 certs245 fact_245_checked (by decide +kernel) (by decide +kernel)
    sBound245 matches245 check245 hQ hd
private noncomputable def F246 : Nat := 0x165cdbb9590efa1ce0fdeae4f727e0df9483096c44a875c5c23d2291f8932cb7059273ddca921019d5b7ebe2a2e695d84147c029f05003a40afb599a40ffea312d9606ece7e1e2bdd1600a1feae57705673fbe9eb3d2fce5de8ec3a9e3856fb84f7b36512a27cb64a8a819a4722b0331bf28a40fc9124bf9f2d4fcd376ed79e4ae0c118074f9a5627d3ffea33959f43cfa9c061ad18d7ba821230db9b9d6dcc0d2ab8ac096f10e700000000000000000000000000000000000000000000000000000000000
private noncomputable def T246 : Nat := 3662186256
private noncomputable def S246 : Nat := 60516
private noncomputable def exps246 : List (Nat × Nat) := [(2, 4), (3, 4), (41, 4)]
private noncomputable def certs246 : List (Nat × Gap) := [(1,⟨rootShift (F246*1) 0x36228ac102bea65a618a0d9378d 787 3, 9489, 20561, 20033, 43408⟩), (41,⟨rootShift (F246*41) 0x21d15cd0a1e986c9cb2a7ffb335 789 3, 36409, 55459, 10055, 15316⟩), (3,⟨rootShift (F246*3) 0x3e8277465bd3f89642409c0f1ae 788 3, 14813, 17500, 36925, 43623⟩), (123,⟨rootShift (F246*123) 0x270ca944e05955dcfbb47e2b09a 790 3, 10609, 41064, 8730, 33791⟩), (2,⟨rootShift (F246*2) 0x26477812696250d28e3e604c4c1 787 3, 11281, 29458, 18294, 47771⟩), (82,⟨rootShift (F246*82) 0x2fd35c0b1d1c5ea0c567caa5c91 790 3, 26704, 42753, 24897, 39860⟩), (6,⟨rootShift (F246*6) 0x2c3373c1243f0df2c56dabb8db5 788 3, 23628, 57623, 13055, 31838⟩), (246,⟨rootShift (F246*246) 0x373969f294040377fbeb3049307 791 3, 44560, 57211, 2691, 3455⟩)]
private theorem check246 : (certs246.all fun (r,w) => w.check (F246*r) S246) = true := by decide +kernel
private theorem sBound246 : T246 < (S246+1)^2 := by decide +kernel
private theorem matches246 : (certs246.map Prod.fst) = cores (exps246.map Prod.fst) := by decide +kernel
private theorem T_eq_246 : divProd 246 = T246 := by decide +kernel
private theorem fact_246_checked : F246*T246 = factorial 246 := by
  change F246*T246 = factFrom 1 0 (200+46)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_246 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 246) : factorial 246/Q+1 ≠ y^2 := by
  rw [T_eq_246] at hd
  exact exclude exps246 certs246 fact_246_checked (by decide +kernel) (by decide +kernel)
    sBound246 matches246 check246 hQ hd
private noncomputable def F247 : Nat := 0x13c34680844ae8efd509b544694ea94ee36c1d31fcf82c326d82f0e46fb5c496e1f110d3785ddb2edca317c0736817582d70d541ff3aec4242c1ac1695f7de21f4bfe5440b86abbdb19d7a349bd35d0702a46389aa422d07a58b154027017daf1dd2de26b256ffafb826bcfd579445c0dbe0b46588856677a30673f443c4e9bd56b2b8df6864de96a3f07316fefda379ed52ad22b7689edc68388c77c8fbe40a94b31b844e59178dfb01000000000000000000000000000000000000000000000000000000000000
private noncomputable def T247 : Nat := 61009
private noncomputable def S247 : Nat := 247
private noncomputable def exps247 : List (Nat × Nat) := [(13, 2), (19, 2)]
private noncomputable def certs247 : List (Nat × Gap) := [(1,⟨rootShift (F247*1) 0x732bf4a2bc5d272c5dc5fc325b9 799 3, 50, 227, 13, 59⟩), (19,⟨rootShift (F247*19) 0x69b0555011a2af847d6444105e0 801 3, 5, 8, 152, 243⟩), (13,⟨rootShift (F247*13) 0x7fc5830d5d4a6e72c8185b46413 801 3, 9, 148, 7, 115⟩), (247,⟨rootShift (F247*247) 0xea809d0b9a84999dd97d05ee2dd 803 3, 39, 92, 92, 217⟩)]
private theorem check247 : (certs247.all fun (r,w) => w.check (F247*r) S247) = true := by decide +kernel
private theorem sBound247 : T247 < (S247+1)^2 := by decide +kernel
private theorem matches247 : (certs247.map Prod.fst) = cores (exps247.map Prod.fst) := by decide +kernel
private theorem T_eq_247 : divProd 247 = T247 := by decide +kernel
private theorem fact_247_checked : F247*T247 = factorial 247 := by
  change F247*T247 = factFrom 1 0 (200+47)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_247 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 247) : factorial 247/Q+1 ≠ y^2 := by
  rw [T_eq_247] at hd
  exact exclude exps247 certs247 fact_247_checked (by decide +kernel) (by decide +kernel)
    sBound247 matches247 check247 hQ hd
private noncomputable def F248 : Nat := 0x143c722c317ea39bdac7c92cd9aaec9e1ef00272a45171d67c3995adcc4bd090339beb405ba3ac21491994a256d6fddfef62e0a36e3394f925a4ad4ad9661cdc1080a82352ca6015639c5451a686dac9752302d561a1080a5c490970f276ec330d82b421bcb1f1d6ec74bad6cb36e1239cb2f3db04f58e96f8ae5c110bbd918f64823287627e92a984b3c755e74323c1b3421ba61bd25e858a80d4d17f30f6797228a59c76b46e8948278000000000000000000000000000000000000000000000000000000000
private noncomputable def T248 : Nat := 3782742016
private noncomputable def S248 : Nat := 61504
private noncomputable def exps248 : List (Nat × Nat) := [(2, 12), (31, 4)]
private noncomputable def certs248 : List (Nat × Gap) := [(1,⟨rootShift (F248*1) 0x71d119c34755357b923a684382b 795 3, 23661, 38782, 22888, 37515⟩), (31,⟨rootShift (F248*31) 0x51c4b606b16ee103f59cd6576f0 797 3, 159, 229, 42637, 61408⟩), (2,⟨rootShift (F248*2) 0x507b0a9c0fb01cd6197457cbba9 795 3, 2512, 13255, 9495, 50102⟩), (62,⟨rootShift (F248*62) 0x73a352e7ccac4ca4c5cbf8091aa 798 3, 15555, 20497, 34588, 45577⟩)]
private theorem check248 : (certs248.all fun (r,w) => w.check (F248*r) S248) = true := by decide +kernel
private theorem sBound248 : T248 < (S248+1)^2 := by decide +kernel
private theorem matches248 : (certs248.map Prod.fst) = cores (exps248.map Prod.fst) := by decide +kernel
private theorem T_eq_248 : divProd 248 = T248 := by decide +kernel
private theorem fact_248_checked : F248*T248 = factorial 248 := by
  change F248*T248 = factFrom 1 0 (200+48)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_248 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 248) : factorial 248/Q+1 ≠ y^2 := by
  rw [T_eq_248] at hd
  exact exclude exps248 certs248 fact_248_checked (by decide +kernel) (by decide +kernel)
    sBound248 matches248 check248 hQ hd
theorem band_239_249 {n Q y : Nat} (lo : 239 ≤ n) (hi : n < 249) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn239 : n=239
  · subst n; exact exclude_239 hQ hd
  by_cases hn240 : n=240
  · subst n; exact exclude_240 hQ hd
  by_cases hn241 : n=241
  · subst n; exact exclude_241 hQ hd
  by_cases hn242 : n=242
  · subst n; exact exclude_242 hQ hd
  by_cases hn243 : n=243
  · subst n; exact exclude_243 hQ hd
  by_cases hn244 : n=244
  · subst n; exact exclude_244 hQ hd
  by_cases hn245 : n=245
  · subst n; exact exclude_245 hQ hd
  by_cases hn246 : n=246
  · subst n; exact exclude_246 hQ hd
  by_cases hn247 : n=247
  · subst n; exact exclude_247 hQ hd
  by_cases hn248 : n=248
  · subst n; exact exclude_248 hQ hd
  omega

theorem band_129_249 {n Q y : Nat} (lo : 129 ≤ n) (hi : n < 249) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop139 : n<139
  · exact band_129_139 (by omega) stop139 hQ hd
  by_cases stop149 : n<149
  · exact band_139_149 (by omega) stop149 hQ hd
  by_cases stop159 : n<159
  · exact band_149_159 (by omega) stop159 hQ hd
  by_cases stop169 : n<169
  · exact band_159_169 (by omega) stop169 hQ hd
  by_cases stop179 : n<179
  · exact band_169_179 (by omega) stop179 hQ hd
  by_cases stop189 : n<189
  · exact band_179_189 (by omega) stop189 hQ hd
  by_cases stop199 : n<199
  · exact band_189_199 (by omega) stop199 hQ hd
  by_cases stop209 : n<209
  · exact band_199_209 (by omega) stop209 hQ hd
  by_cases stop219 : n<219
  · exact band_209_219 (by omega) stop219 hQ hd
  by_cases stop229 : n<229
  · exact band_219_229 (by omega) stop229 hQ hd
  by_cases stop239 : n<239
  · exact band_229_239 (by omega) stop239 hQ hd
  exact band_239_249 (by omega) hi hQ hd
end KihelFarey
