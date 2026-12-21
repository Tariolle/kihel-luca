module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F69 : Nat := 0x44ec87e4b3815d285249082139aae23320aee1542c16bf2e43f72edf4d756740000000000000000
private def T69 : Nat := 4761
private def S69 : Nat := 69
private def exps69 : List (Nat × Nat) := [(3, 2), (23, 2)]
private def certs69 : List (Nat × Gap) := [(1,⟨rootFrom (F69*1) (2228563194 <<< 126) 16, 11, 54, 10, 49⟩), (23,⟨rootFrom (F69*23) (2671953404 <<< 128) 16, 6, 41, 5, 34⟩), (3,⟨rootFrom (F69*3) (3859984679 <<< 126) 16, 23, 24, 47, 49⟩), (69,⟨rootFrom (F69*69) (2313979525 <<< 129) 16, 3, 38, 5, 63⟩)]
private theorem check69 : (certs69.all fun (r,w) => w.check (F69*r) S69) = true := by decide +kernel
private theorem sBound69 : T69 < (S69+1)^2 := by decide +kernel
private theorem matches69 : (certs69.map Prod.fst) = cores (exps69.map Prod.fst) := by decide +kernel
private theorem T_eq_69 : divProd 69 = T69 := by decide +kernel
private theorem fact_69_checked : F69*T69 = factorial 69 := by
  change F69*T69 = factFrom 1 0 (0+69)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_69 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 69) : factorial 69/Q+1 ≠ y^2 := by
  rw [T_eq_69] at hd
  exact exclude exps69 certs69 fact_69_checked (by decide +kernel) (by decide +kernel)
    sBound69 matches69 check69 hQ hd
#print axioms exclude_69
private def F70 : Nat := 0xf4ea10c989e8c584895d8d257034d62b3cac4acbabe59dafc633c5b1a1df78000000000000000
private def T70 : Nat := 24010000
private def S70 : Nat := 4900
private def exps70 : List (Nat × Nat) := [(2, 4), (5, 4), (7, 4)]
private def certs70 : List (Nat × Gap) := [(1,⟨rootFrom (F70*1) (4200944721 <<< 122) 16, 368, 979, 1787, 4754⟩), (7,⟨rootFrom (F70*7) (2778663751 <<< 124) 16, 3222, 4331, 491, 660⟩), (5,⟨rootFrom (F70*5) (2348399492 <<< 124) 16, 1271, 2310, 2668, 4849⟩), (35,⟨rootFrom (F70*35) (3106640517 <<< 125) 16, 4463, 4529, 2502, 2539⟩), (2,⟨rootFrom (F70*2) (2970516500 <<< 123) 16, 1152, 4007, 1175, 4087⟩), (14,⟨rootFrom (F70*14) (3929623962 <<< 124) 16, 2681, 4161, 1230, 1909⟩), (10,⟨rootFrom (F70*10) (3321138411 <<< 124) 16, 1830, 2663, 2957, 4303⟩), (70,⟨rootFrom (F70*70) (2196726577 <<< 126) 16, 1783, 4789, 277, 744⟩)]
private theorem check70 : (certs70.all fun (r,w) => w.check (F70*r) S70) = true := by decide +kernel
private theorem sBound70 : T70 < (S70+1)^2 := by decide +kernel
private theorem matches70 : (certs70.map Prod.fst) = cores (exps70.map Prod.fst) := by decide +kernel
private theorem T_eq_70 : divProd 70 = T70 := by decide +kernel
private theorem fact_70_checked : F70*T70 = factorial 70 := by
  change F70*T70 = factFrom 1 0 (0+70)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_70 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 70) : factorial 70/Q+1 ≠ y^2 := by
  rw [T_eq_70] at hd
  exact exclude exps70 certs70 fact_70_checked (by decide +kernel) (by decide +kernel)
    sBound70 matches70 check70 hQ hd
#print axioms exclude_70
private def F71 : Nat := 0x15e7fac56dd6e7c91c9e1ef5da5d7a466ebd61151206c7499f01401d6035065dc8f80000000000000000
private def T71 : Nat := 71
private def S71 : Nat := 8
private def exps71 : List (Nat × Nat) := [(71, 1)]
private def certs71 : List (Nat × Gap) := [(1,⟨rootFrom (F71*1) (2512772111 <<< 135) 16, 7, 8, 1, 1⟩), (71,⟨rootFrom (F71*71) (2646624269 <<< 138) 16, 0, 1, 1, 8⟩)]
private theorem check71 : (certs71.all fun (r,w) => w.check (F71*r) S71) = true := by decide +kernel
private theorem sBound71 : T71 < (S71+1)^2 := by decide +kernel
private theorem matches71 : (certs71.map Prod.fst) = cores (exps71.map Prod.fst) := by decide +kernel
private theorem T_eq_71 : divProd 71 = T71 := by decide +kernel
private theorem fact_71_checked : F71*T71 = factorial 71 := by
  change F71*T71 = factFrom 1 0 (0+71)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_71 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 71) : factorial 71/Q+1 ≠ y^2 := by
  rw [T_eq_71] at hd
  exact exclude exps71 certs71 fact_71_checked (by decide +kernel) (by decide +kernel)
    sBound71 matches71 check71 hQ hd
#print axioms exclude_71
private def F72 : Nat := 0xd7c6897e3ca61e8894f1870ae748458b5468a54ffdf8c349facd638a0425af710000000000000
private def T72 : Nat := 139314069504
private def S72 : Nat := 373248
private def exps72 : List (Nat × Nat) := [(2, 18), (3, 12)]
private def certs72 : List (Nat × Gap) := [(1,⟨rootFrom (F72*1) (3943128953 <<< 122) 16, 120218, 349683, 57123, 166156⟩), (3,⟨rootFrom (F72*3) (3414849844 <<< 123) 16, 286190, 359857, 70923, 89179⟩), (2,⟨rootFrom (F72*2) (2788213222 <<< 123) 16, 48376, 229861, 35637, 169331⟩), (6,⟨rootFrom (F72*6) (2414663482 <<< 124) 16, 16072, 37423, 149367, 347795⟩)]
private theorem check72 : (certs72.all fun (r,w) => w.check (F72*r) S72) = true := by decide +kernel
private theorem sBound72 : T72 < (S72+1)^2 := by decide +kernel
private theorem matches72 : (certs72.map Prod.fst) = cores (exps72.map Prod.fst) := by decide +kernel
private theorem T_eq_72 : divProd 72 = T72 := by decide +kernel
private theorem fact_72_checked : F72*T72 = factorial 72 := by
  change F72*T72 = factFrom 1 0 (0+72)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_72 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 72) : factorial 72/Q+1 ≠ y^2 := by
  rw [T_eq_72] at hd
  exact exclude exps72 certs72 fact_72_checked (by decide +kernel) (by decide +kernel)
    sBound72 matches72 check72 hQ hd
#print axioms exclude_72
private def F73 : Nat := 0x1b5705796695b6477f3757a3d607aa1ae7355aa9cbff75b861f20f84a9922d720c518400000000000000000
private def T73 : Nat := 73
private def S73 : Nat := 8
private def exps73 : List (Nat × Nat) := [(73, 1)]
private def certs73 : List (Nat × Gap) := [(1,⟨rootFrom (F73*1) (2807168952 <<< 141) 16, 3, 7, 1, 2⟩), (73,⟨rootFrom (F73*73) (2998057755 <<< 144) 16, 2, 7, 1, 3⟩)]
private theorem check73 : (certs73.all fun (r,w) => w.check (F73*r) S73) = true := by decide +kernel
private theorem sBound73 : T73 < (S73+1)^2 := by decide +kernel
private theorem matches73 : (certs73.map Prod.fst) = cores (exps73.map Prod.fst) := by decide +kernel
private theorem T_eq_73 : divProd 73 = T73 := by decide +kernel
private theorem fact_73_checked : F73*T73 = factorial 73 := by
  change F73*T73 = factFrom 1 0 (0+73)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_73 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 73) : factorial 73/Q+1 ≠ y^2 := by
  rw [T_eq_73] at hd
  exact exclude exps73 certs73 fact_73_checked (by decide +kernel) (by decide +kernel)
    sBound73 matches73 check73 hQ hd
#print axioms exclude_73
private def F74 : Nat := 0x1af870a4bbaf5d545e5ca605f245d4c7833817b557143951910decb6c2f486c6fe506a00000000000000000
private def T74 : Nat := 5476
private def S74 : Nat := 74
private def exps74 : List (Nat × Nat) := [(2, 2), (37, 2)]
private def certs74 : List (Nat × Gap) := [(1,⟨rootFrom (F74*1) (2788137079 <<< 141) 16, 3, 19, 10, 63⟩), (37,⟨rootFrom (F74*37) (4239893938 <<< 143) 16, 43, 70, 8, 13⟩), (2,⟨rootFrom (F74*2) (3943021271 <<< 141) 16, 1, 4, 18, 71⟩), (74,⟨rootFrom (F74*74) (2998057755 <<< 144) 16, 23, 74, 14, 45⟩)]
private theorem check74 : (certs74.all fun (r,w) => w.check (F74*r) S74) = true := by decide +kernel
private theorem sBound74 : T74 < (S74+1)^2 := by decide +kernel
private theorem matches74 : (certs74.map Prod.fst) = cores (exps74.map Prod.fst) := by decide +kernel
private theorem T_eq_74 : divProd 74 = T74 := by decide +kernel
private theorem fact_74_checked : F74*T74 = factorial 74 := by
  change F74*T74 = factFrom 1 0 (0+74)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_74 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 74) : factorial 74/Q+1 ≠ y^2 := by
  rw [T_eq_74] at hd
  exact exclude exps74 certs74 fact_74_checked (by decide +kernel) (by decide +kernel)
    sBound74 matches74 check74 hQ hd
#print axioms exclude_74
private def F75 : Nat := 0x1a418c8fcdb251d89e7d9a1dba4b2c13a5a76dc76dc20a8ff0d5fc9b8767bef69b30a800000000000000000
private def T75 : Nat := 421875
private def S75 : Nat := 649
private def exps75 : List (Nat × Nat) := [(3, 3), (5, 6)]
private def certs75 : List (Nat × Gap) := [(1,⟨rootFrom (F75*1) (2750961918 <<< 141) 16, 23, 364, 40, 633⟩), (5,⟨rootFrom (F75*5) (3075668926 <<< 142) 16, 99, 241, 175, 426⟩), (3,⟨rootFrom (F75*3) (2382402906 <<< 142) 16, 404, 625, 117, 181⟩), (15,⟨rootFrom (F75*15) (2663607424 <<< 143) 16, 128, 467, 91, 332⟩)]
private theorem check75 : (certs75.all fun (r,w) => w.check (F75*r) S75) = true := by decide +kernel
private theorem sBound75 : T75 < (S75+1)^2 := by decide +kernel
private theorem matches75 : (certs75.map Prod.fst) = cores (exps75.map Prod.fst) := by decide +kernel
private theorem T_eq_75 : divProd 75 = T75 := by decide +kernel
private theorem fact_75_checked : F75*T75 = factorial 75 := by
  change F75*T75 = factFrom 1 0 (0+75)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_75 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 75) : factorial 75/Q+1 ≠ y^2 := by
  rw [T_eq_75] at hd
  exact exclude exps75 certs75 fact_75_checked (by decide +kernel) (by decide +kernel)
    sBound75 matches75 check75 hQ hd
#print axioms exclude_75
private def F76 : Nat := 0x77db93e1ee2dbb17a2981f0559e3407ad9fd7470eddfc813ea113d31ea90a81b893a64b80000000000000000
private def T76 : Nat := 438976
private def S76 : Nat := 662
private def exps76 : List (Nat × Nat) := [(2, 6), (19, 3)]
private def certs76 : List (Nat × Gap) := [(1,⟨rootFrom (F76*1) (2938819374 <<< 144) 16, 226, 547, 69, 167⟩), (19,⟨rootFrom (F76*19) (3202504166 <<< 146) 16, 276, 539, 191, 373⟩), (2,⟨rootFrom (F76*2) (4156118216 <<< 144) 16, 176, 365, 149, 309⟩), (38,⟨rootFrom (F76*38) (2264512413 <<< 147) 16, 57, 124, 268, 583⟩)]
private theorem check76 : (certs76.all fun (r,w) => w.check (F76*r) S76) = true := by decide +kernel
private theorem sBound76 : T76 < (S76+1)^2 := by decide +kernel
private theorem matches76 : (certs76.map Prod.fst) = cores (exps76.map Prod.fst) := by decide +kernel
private theorem T_eq_76 : divProd 76 = T76 := by decide +kernel
private theorem fact_76_checked : F76*T76 = factorial 76 := by
  change F76*T76 = factFrom 1 0 (0+76)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_76 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 76) : factorial 76/Q+1 ≠ y^2 := by
  rw [T_eq_76] at hd
  exact exclude exps76 certs76 fact_76_checked (by decide +kernel) (by decide +kernel)
    sBound76 matches76 check76 hQ hd
#print axioms exclude_76
private def F77 : Nat := 0xa6d2b55c96e23f5d35443f8a337fc7831807fd71c047357d6143f12c7d13359d993bd1e62000000000000000000
private def T77 : Nat := 5929
private def S77 : Nat := 77
private def exps77 : List (Nat × Nat) := [(7, 2), (11, 2)]
private def certs77 : List (Nat × Gap) := [(1,⟨rootFrom (F77*1) (3467112598 <<< 150) 16, 7, 52, 5, 37⟩), (11,⟨rootFrom (F77*11) (2874777899 <<< 152) 16, 34, 73, 7, 15⟩), (7,⟨rootFrom (F77*7) (2293279426 <<< 152) 16, 10, 73, 7, 51⟩), (77,⟨rootFrom (F77*77) (3802973697 <<< 153) 16, 5, 6, 61, 73⟩)]
private theorem check77 : (certs77.all fun (r,w) => w.check (F77*r) S77) = true := by decide +kernel
private theorem sBound77 : T77 < (S77+1)^2 := by decide +kernel
private theorem matches77 : (certs77.map Prod.fst) = cores (exps77.map Prod.fst) := by decide +kernel
private theorem T_eq_77 : divProd 77 = T77 := by decide +kernel
private theorem fact_77_checked : F77*T77 = factorial 77 := by
  change F77*T77 = factFrom 1 0 (0+77)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_77 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 77) : factorial 77/Q+1 ≠ y^2 := by
  rw [T_eq_77] at hd
  exact exclude exps77 certs77 fact_77_checked (by decide +kernel) (by decide +kernel)
    sBound77 matches77 check77 hQ hd
#print axioms exclude_77
private def F78 : Nat := 0x21592a7d9f8caaffc93b4381957cc81f7acc4da30b90335ad23f3f0b47a8c56be77c83bbc00000000000000000
private def T78 : Nat := 37015056
private def S78 : Nat := 6084
private def exps78 : List (Nat × Nat) := [(2, 4), (3, 4), (13, 4)]
private def certs78 : List (Nat × Gap) := [(1,⟨rootFrom (F78*1) (3100321658 <<< 147) 16, 908, 3489, 781, 3001⟩), (13,⟨rootFrom (F78*13) (2794592177 <<< 149) 16, 2845, 4906, 831, 1433⟩), (3,⟨rootFrom (F78*3) (2684957316 <<< 148) 16, 1604, 1627, 5091, 5164⟩), (39,⟨rootFrom (F78*39) (2420187819 <<< 150) 16, 4527, 5537, 2138, 2615⟩), (2,⟨rootFrom (F78*2) (2192258468 <<< 148) 16, 1323, 5120, 1223, 4733⟩), (26,⟨rootFrom (F78*26) (3952150158 <<< 149) 16, 1, 63, 96, 6047⟩), (6,⟨rootFrom (F78*6) (3797103050 <<< 148) 16, 1524, 4631, 1679, 5102⟩), (78,⟨rootFrom (F78*78) (3422662437 <<< 150) 16, 2836, 3099, 3483, 3806⟩)]
private theorem check78 : (certs78.all fun (r,w) => w.check (F78*r) S78) = true := by decide +kernel
private theorem sBound78 : T78 < (S78+1)^2 := by decide +kernel
private theorem matches78 : (certs78.map Prod.fst) = cores (exps78.map Prod.fst) := by decide +kernel
private theorem T_eq_78 : divProd 78 = T78 := by decide +kernel
private theorem fact_78_checked : F78*T78 = factorial 78 := by
  change F78*T78 = factFrom 1 0 (0+78)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_78 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 78) : factorial 78/Q+1 ≠ y^2 := by
  rw [T_eq_78] at hd
  exact exclude exps78 certs78 fact_78_checked (by decide +kernel) (by decide +kernel)
    sBound78 matches78 check78 hQ hd
#print axioms exclude_78
theorem band_69_79 {n Q y : Nat} (lo : 69 ≤ n) (hi : n < 79) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn69 : n=69
  · subst n; exact exclude_69 hQ hd
  by_cases hn70 : n=70
  · subst n; exact exclude_70 hQ hd
  by_cases hn71 : n=71
  · subst n; exact exclude_71 hQ hd
  by_cases hn72 : n=72
  · subst n; exact exclude_72 hQ hd
  by_cases hn73 : n=73
  · subst n; exact exclude_73 hQ hd
  by_cases hn74 : n=74
  · subst n; exact exclude_74 hQ hd
  by_cases hn75 : n=75
  · subst n; exact exclude_75 hQ hd
  by_cases hn76 : n=76
  · subst n; exact exclude_76 hQ hd
  by_cases hn77 : n=77
  · subst n; exact exclude_77 hQ hd
  by_cases hn78 : n=78
  · subst n; exact exclude_78 hQ hd
  omega
end KihelFarey
