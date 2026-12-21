module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F89 : Nat := 0x4154312cc1d0f84dac4adeacd5ef4a0d2b021cd22002aee7b2c75b22cf58be3dddcb956a015ea8116fec01154e2000000000000000000000
private def T89 : Nat := 89
private def S89 : Nat := 9
private def exps89 : List (Nat × Nat) := [(89, 1)]
private def certs89 : List (Nat × Gap) := [(1,⟨rootFrom (F89*1) (2169663933 <<< 192) 16, 1, 5, 2, 9⟩), (89,⟨rootFrom (F89*89) (2558571075 <<< 195) 16, 8, 9, 1, 1⟩)]
private theorem check89 : (certs89.all fun (r,w) => w.check (F89*r) S89) = true := by decide +kernel
private theorem sBound89 : T89 < (S89+1)^2 := by decide +kernel
private theorem matches89 : (certs89.map Prod.fst) = cores (exps89.map Prod.fst) := by decide +kernel
private theorem T_eq_89 : divProd 89 = T89 := by decide +kernel
private theorem fact_89_checked : F89*T89 = factorial 89 := by
  change F89*T89 = factFrom 1 0 (0+89)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_89 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 89) : factorial 89/Q+1 ≠ y^2 := by
  rw [T_eq_89] at hd
  exact exclude exps89 certs89 fact_89_checked (by decide +kernel) (by decide +kernel)
    sBound89 matches89 check89 hQ hd
#print axioms exclude_89
private def F90 : Nat := 0x10850c0244441f96d30aacbffc1daedde0f6c3cccc6dec0b626d0bb9b7baf5cea1cb76956c6c1b28f5fd3d00000000000000000000
private def T90 : Nat := 531441000000
private def S90 : Nat := 729000
private def exps90 : List (Nat × Nat) := [(2, 6), (3, 12), (5, 6)]
private def certs90 : List (Nat × Gap) := [(1,⟨rootFrom (F90*1) (2182082382 <<< 179) 16, 140083, 696170, 70025, 348003⟩), (5,⟨rootFrom (F90*5) (2439642270 <<< 180) 16, 239718, 327293, 479759, 655027⟩), (3,⟨rootFrom (F90*3) (3779477552 <<< 179) 16, 18381, 605995, 12307, 405744⟩), (15,⟨rootFrom (F90*15) (4225584363 <<< 180) 16, 36867, 94381, 280987, 719338⟩), (2,⟨rootFrom (F90*2) (3085930499 <<< 179) 16, 581055, 676318, 142612, 165993⟩), (10,⟨rootFrom (F90*10) (3450175185 <<< 180) 16, 607148, 697281, 152789, 175471⟩), (6,⟨rootFrom (F90*6) (2672494207 <<< 180) 16, 627318, 722267, 58841, 67747⟩), (30,⟨rootFrom (F90*30) (2987939358 <<< 181) 16, 579626, 696863, 113115, 135994⟩)]
private theorem check90 : (certs90.all fun (r,w) => w.check (F90*r) S90) = true := by decide +kernel
private theorem sBound90 : T90 < (S90+1)^2 := by decide +kernel
private theorem matches90 : (certs90.map Prod.fst) = cores (exps90.map Prod.fst) := by decide +kernel
private theorem T_eq_90 : divProd 90 = T90 := by decide +kernel
private theorem fact_90_checked : F90*T90 = factorial 90 := by
  change F90*T90 = factFrom 1 0 (0+90)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_90 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 90) : factorial 90/Q+1 ≠ y^2 := by
  rw [T_eq_90] at hd
  exact exclude exps90 certs90 fact_90_checked (by decide +kernel) (by decide +kernel)
    sBound90 matches90 check90 hQ hd
#print axioms exclude_90
private def F91 : Nat := 0x16766077f04471dbf002723be91e6e19519f7940129c59e599ab185e68916466a26fde13c4621012d4a898e66163c000000000000000000000
private def T91 : Nat := 8281
private def S91 : Nat := 91
private def exps91 : List (Nat × Nat) := [(7, 2), (13, 2)]
private def certs91 : List (Nat × Gap) := [(1,⟨rootFrom (F91*1) (2544474158 <<< 195) 16, 23, 72, 8, 25⟩), (13,⟨rootFrom (F91*13) (2293558011 <<< 197) 16, 15, 91, 1, 6⟩), (7,⟨rootFrom (F91*7) (3366022919 <<< 196) 16, 8, 25, 25, 78⟩), (91,⟨rootFrom (F91*91) (3034092058 <<< 198) 16, 1, 27, 3, 80⟩)]
private theorem check91 : (certs91.all fun (r,w) => w.check (F91*r) S91) = true := by decide +kernel
private theorem sBound91 : T91 < (S91+1)^2 := by decide +kernel
private theorem matches91 : (certs91.map Prod.fst) = cores (exps91.map Prod.fst) := by decide +kernel
private theorem T_eq_91 : divProd 91 = T91 := by decide +kernel
private theorem fact_91_checked : F91*T91 = factorial 91 := by
  change F91*T91 = factFrom 1 0 (0+91)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_91 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 91) : factorial 91/Q+1 ≠ y^2 := by
  rw [T_eq_91] at hd
  exact exclude exps91 certs91 fact_91_checked (by decide +kernel) (by decide +kernel)
    sBound91 matches91 check91 hQ hd
#print axioms exclude_91
private def F92 : Nat := 0x15fa0c4bba2a48cdc69dbc493199347d5e680881042ca163cfd7d1c333eaebf0648cf701db91e8968977955a23f11c00000000000000000000
private def T92 : Nat := 778688
private def S92 : Nat := 882
private def exps92 : List (Nat × Nat) := [(2, 6), (23, 3)]
private def certs92 : List (Nat × Gap) := [(1,⟨rootFrom (F92*1) (2516816830 <<< 195) 16, 589, 820, 51, 71⟩), (23,⟨rootFrom (F92*23) (3017557373 <<< 197) 16, 117, 383, 245, 802⟩), (2,⟨rootFrom (F92*2) (3559316495 <<< 195) 16, 269, 559, 205, 426⟩), (46,⟨rootFrom (F92*46) (4267470562 <<< 197) 16, 271, 440, 449, 729⟩)]
private theorem check92 : (certs92.all fun (r,w) => w.check (F92*r) S92) = true := by decide +kernel
private theorem sBound92 : T92 < (S92+1)^2 := by decide +kernel
private theorem matches92 : (certs92.map Prod.fst) = cores (exps92.map Prod.fst) := by decide +kernel
private theorem T_eq_92 : divProd 92 = T92 := by decide +kernel
private theorem fact_92_checked : F92*T92 = factorial 92 := by
  change F92*T92 = factFrom 1 0 (0+92)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_92 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 92) : factorial 92/Q+1 ≠ y^2 := by
  rw [T_eq_92] at hd
  exact exclude exps92 certs92 fact_92_checked (by decide +kernel) (by decide +kernel)
    sBound92 matches92 check92 hQ hd
#print axioms exclude_92
private def F93 : Nat := 0x2cecb17aa0e685f1601db5aa705b33838bc7ac910614de0a454cd4c03139e6b0c8ba23145b4b2ae4ee1570a8909c9250000000000000000000000
private def T93 : Nat := 8649
private def S93 : Nat := 93
private def exps93 : List (Nat × Nat) := [(3, 2), (31, 2)]
private def certs93 : List (Nat × Gap) := [(1,⟨rootFrom (F93*1) (3598420416 <<< 201) 16, 19, 36, 47, 89⟩), (31,⟨rootFrom (F93*31) (2504394620 <<< 204) 16, 1, 19, 4, 75⟩), (3,⟨rootFrom (F93*3) (3116323494 <<< 202) 16, 28, 47, 31, 52⟩), (93,⟨rootFrom (F93*93) (2168869362 <<< 205) 16, 14, 67, 9, 43⟩)]
private theorem check93 : (certs93.all fun (r,w) => w.check (F93*r) S93) = true := by decide +kernel
private theorem sBound93 : T93 < (S93+1)^2 := by decide +kernel
private theorem matches93 : (certs93.map Prod.fst) = cores (exps93.map Prod.fst) := by decide +kernel
private theorem T_eq_93 : divProd 93 = T93 := by decide +kernel
private theorem fact_93_checked : F93*T93 = factorial 93 := by
  change F93*T93 = factFrom 1 0 (0+93)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_93 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 93) : factorial 93/Q+1 ≠ y^2 := by
  rw [T_eq_93] at hd
  exact exclude exps93 certs93 fact_93_checked (by decide +kernel) (by decide +kernel)
    sBound93 matches93 check93 hQ hd
#print axioms exclude_93
private def F94 : Nat := 0x10258a211b4c62c2206dbdf14fcee829f335131e76e095ce0d9c17d3ed9b8b6f6ec86ec1d10673dfd59d21a6a0a81aac18000000000000000000000
private def T94 : Nat := 8836
private def S94 : Nat := 94
private def exps94 : List (Nat × Nat) := [(2, 2), (47, 2)]
private def certs94 : List (Nat × Gap) := [(1,⟨rootFrom (F94*1) (2157301976 <<< 205) 16, 30, 43, 37, 53⟩), (47,⟨rootFrom (F94*47) (3697429304 <<< 207) 16, 25, 38, 52, 79⟩), (2,⟨rootFrom (F94*2) (3050885713 <<< 205) 16, 29, 35, 63, 76⟩), (94,⟨rootFrom (F94*94) (2614477334 <<< 208) 16, 10, 91, 1, 9⟩)]
private theorem check94 : (certs94.all fun (r,w) => w.check (F94*r) S94) = true := by decide +kernel
private theorem sBound94 : T94 < (S94+1)^2 := by decide +kernel
private theorem matches94 : (certs94.map Prod.fst) = cores (exps94.map Prod.fst) := by decide +kernel
private theorem T_eq_94 : divProd 94 = T94 := by decide +kernel
private theorem fact_94_checked : F94*T94 = factorial 94 := by
  change F94*T94 = factFrom 1 0 (0+94)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_94 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 94) : factorial 94/Q+1 ≠ y^2 := by
  rw [T_eq_94] at hd
  exact exclude exps94 certs94 fact_94_checked (by decide +kernel) (by decide +kernel)
    sBound94 matches94 check94 hQ hd
#print axioms exclude_94
private def F95 : Nat := 0x5ddceb0d410c36036fb6896dfbba31650a84b32f12b730f1dc96d8a992632730def23301a220cb5d44e2f21a25ec29defa0000000000000000000000
private def T95 : Nat := 9025
private def S95 : Nat := 95
private def exps95 : List (Nat × Nat) := [(5, 2), (19, 2)]
private def certs95 : List (Nat × Gap) := [(1,⟨rootFrom (F95*1) (2600680523 <<< 208) 16, 13, 27, 40, 83⟩), (19,⟨rootFrom (F95*19) (2834025897 <<< 210) 16, 2, 95, 1, 47⟩), (5,⟨rootFrom (F95*5) (2907649219 <<< 209) 16, 47, 64, 36, 49⟩), (95,⟨rootFrom (F95*95) (3168537277 <<< 211) 16, 7, 12, 52, 89⟩)]
private theorem check95 : (certs95.all fun (r,w) => w.check (F95*r) S95) = true := by decide +kernel
private theorem sBound95 : T95 < (S95+1)^2 := by decide +kernel
private theorem matches95 : (certs95.map Prod.fst) = cores (exps95.map Prod.fst) := by decide +kernel
private theorem T_eq_95 : divProd 95 = T95 := by decide +kernel
private theorem fact_95_checked : F95*T95 = factorial 95 := by
  change F95*T95 = factFrom 1 0 (0+95)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_95 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 95) : factorial 95/Q+1 ≠ y^2 := by
  rw [T_eq_95] at hd
  exact exclude exps95 certs95 fact_95_checked (by decide +kernel) (by decide +kernel)
    sBound95 matches95 check95 hQ hd
#print axioms exclude_95
private def F96 : Nat := 0x6cf080586fbe23b17c7ce8eb66f56edc04ff7ac35ff5dde8c6a35b009849882f7838a41689a270c51b2d74b59745e1faa8f0000000000000000
private def T96 : Nat := 782757789696
private def S96 : Nat := 884736
private def exps96 : List (Nat × Nat) := [(2, 30), (3, 6)]
private def certs96 : List (Nat × Gap) := [(1,⟨rootFrom (F96*1) (2801770025 <<< 198) 16, 44745, 876686, 11696, 229159⟩), (3,⟨rootFrom (F96*3) (2426404017 <<< 199) 16, 278579, 411889, 423168, 625669⟩), (2,⟨rootFrom (F96*2) (3962301167 <<< 198) 16, 791267, 813754, 330413, 339803⟩), (6,⟨rootFrom (F96*6) (3431453468 <<< 199) 16, 63937, 865025, 23318, 315477⟩)]
private theorem check96 : (certs96.all fun (r,w) => w.check (F96*r) S96) = true := by decide +kernel
private theorem sBound96 : T96 < (S96+1)^2 := by decide +kernel
private theorem matches96 : (certs96.map Prod.fst) = cores (exps96.map Prod.fst) := by decide +kernel
private theorem T_eq_96 : divProd 96 = T96 := by decide +kernel
private theorem fact_96_checked : F96*T96 = factorial 96 := by
  change F96*T96 = factFrom 1 0 (0+96)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_96 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 96) : factorial 96/Q+1 ≠ y^2 := by
  rw [T_eq_96] at hd
  exact exclude exps96 certs96 fact_96_checked (by decide +kernel) (by decide +kernel)
    sBound96 matches96 check96 hQ hd
#print axioms exclude_96
private def F97 : Nat := 0x4d8e375ef58d1ce91adfecd1960c3a2c228ee1259710c93af769cb892c6a5933cb5652d10b7be4c852991c5646f18020b2c4dc00000000000000000000000
private def T97 : Nat := 97
private def S97 : Nat := 9
private def exps97 : List (Nat × Nat) := [(97, 1)]
private def certs97 : List (Nat × Gap) := [(1,⟨rootFrom (F97*1) (2363993458 <<< 218) 16, 6, 7, 7, 8⟩), (97,⟨rootFrom (F97*97) (2910329427 <<< 221) 16, 1, 3, 3, 8⟩)]
private theorem check97 : (certs97.all fun (r,w) => w.check (F97*r) S97) = true := by decide +kernel
private theorem sBound97 : T97 < (S97+1)^2 := by decide +kernel
private theorem matches97 : (certs97.map Prod.fst) = cores (exps97.map Prod.fst) := by decide +kernel
private theorem T_eq_97 : divProd 97 = T97 := by decide +kernel
private theorem fact_97_checked : F97*T97 = factorial 97 := by
  change F97*T97 = factFrom 1 0 (0+97)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_97 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 97) : factorial 97/Q+1 ≠ y^2 := by
  rw [T_eq_97] at hd
  exact exclude exps97 certs97 fact_97_checked (by decide +kernel) (by decide +kernel)
    sBound97 matches97 check97 hQ hd
#print axioms exclude_97
private def F98 : Nat := 0xc886d996bd001afbed342864e9ffd757c77e6f81b65c3c1e0f8ae0f214cc9a4c8e553a5ac5842661a5b0fc64acc4a716623700000000000000000000000
private def T98 : Nat := 941192
private def S98 : Nat := 970
private def exps98 : List (Nat × Nat) := [(2, 3), (7, 6)]
private def certs98 : List (Nat × Gap) := [(1,⟨rootFrom (F98*1) (3801246598 <<< 214) 16, 262, 531, 337, 683⟩), (7,⟨rootFrom (F98*7) (2514288293 <<< 216) 16, 699, 959, 164, 225⟩), (2,⟨rootFrom (F98*2) (2687887247 <<< 215) 16, 53, 296, 171, 955⟩), (14,⟨rootFrom (F98*14) (3555740603 <<< 216) 16, 59, 143, 380, 921⟩)]
private theorem check98 : (certs98.all fun (r,w) => w.check (F98*r) S98) = true := by decide +kernel
private theorem sBound98 : T98 < (S98+1)^2 := by decide +kernel
private theorem matches98 : (certs98.map Prod.fst) = cores (exps98.map Prod.fst) := by decide +kernel
private theorem T_eq_98 : divProd 98 = T98 := by decide +kernel
private theorem fact_98_checked : F98*T98 = factorial 98 := by
  change F98*T98 = factFrom 1 0 (0+98)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_98 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 98) : factorial 98/Q+1 ≠ y^2 := by
  rw [T_eq_98] at hd
  exact exclude exps98 certs98 fact_98_checked (by decide +kernel) (by decide +kernel)
    sBound98 matches98 check98 hQ hd
#print axioms exclude_98
theorem band_89_99 {n Q y : Nat} (lo : 89 ≤ n) (hi : n < 99) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn89 : n=89
  · subst n; exact exclude_89 hQ hd
  by_cases hn90 : n=90
  · subst n; exact exclude_90 hQ hd
  by_cases hn91 : n=91
  · subst n; exact exclude_91 hQ hd
  by_cases hn92 : n=92
  · subst n; exact exclude_92 hQ hd
  by_cases hn93 : n=93
  · subst n; exact exclude_93 hQ hd
  by_cases hn94 : n=94
  · subst n; exact exclude_94 hQ hd
  by_cases hn95 : n=95
  · subst n; exact exclude_95 hQ hd
  by_cases hn96 : n=96
  · subst n; exact exclude_96 hQ hd
  by_cases hn97 : n=97
  · subst n; exact exclude_97 hQ hd
  by_cases hn98 : n=98
  · subst n; exact exclude_98 hQ hd
  omega
end KihelFarey
