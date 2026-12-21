module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F39 : Nat := 0x99f2e7e9ab234131f46b714b3b0800000000
private def T39 : Nat := 1521
private def S39 : Nat := 39
private def exps39 : List (Nat × Nat) := [(3, 2), (13, 2)]
private def certs39 : List (Nat × Gap) := [(1,⟨rootFrom (F39*1) (3330643155 <<< 40) 16, 4, 37, 1, 9⟩), (13,⟨rootFrom (F39*13) (3002201169 <<< 42) 16, 38, 39, 1, 1⟩), (3,⟨rootFrom (F39*3) (2884421583 <<< 41) 16, 24, 37, 13, 20⟩), (39,⟨rootFrom (F39*39) (2599982480 <<< 43) 16, 7, 39, 2, 11⟩)]
private theorem check39 : (certs39.all fun (r,w) => w.check (F39*r) S39) = true := by decide +kernel
private theorem sBound39 : T39 < (S39+1)^2 := by decide +kernel
private theorem matches39 : (certs39.map Prod.fst) = cores (exps39.map Prod.fst) := by decide +kernel
private theorem T_eq_39 : divProd 39 = T39 := by decide +kernel
private theorem fact_39_checked : F39*T39 = factorial 39 := by
  change F39*T39 = factFrom 1 0 (0+39)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_39 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 39) : factorial 39/Q+1 ≠ y^2 := by
  rw [T_eq_39] at hd
  exact exclude exps39 certs39 fact_39_checked (by decide +kernel) (by decide +kernel)
    sBound39 matches39 check39 hQ hd
#print axioms exclude_39
private def F40 : Nat := 0x3a89ff398e737c4f79ad34ffff994000000
private def T40 : Nat := 2560000
private def S40 : Nat := 1600
private def exps40 : List (Nat × Nat) := [(2, 12), (5, 4)]
private def certs40 : List (Nat × Gap) := [(1,⟨rootFrom (F40*1) (4107643193 <<< 37) 16, 383, 1494, 131, 511⟩), (5,⟨rootFrom (F40*5) (2296242352 <<< 39) 16, 36, 1529, 17, 722⟩), (2,⟨rootFrom (F40*2) (2904542356 <<< 38) 16, 925, 1066, 761, 877⟩), (10,⟨rootFrom (F40*10) (3247377076 <<< 39) 16, 523, 1259, 248, 597⟩)]
private theorem check40 : (certs40.all fun (r,w) => w.check (F40*r) S40) = true := by decide +kernel
private theorem sBound40 : T40 < (S40+1)^2 := by decide +kernel
private theorem matches40 : (certs40.map Prod.fst) = cores (exps40.map Prod.fst) := by decide +kernel
private theorem T_eq_40 : divProd 40 = T40 := by decide +kernel
private theorem fact_40_checked : F40*T40 = factorial 40 := by
  change F40*T40 = factFrom 1 0 (0+40)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_40 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 40) : factorial 40/Q+1 ≠ y^2 := by
  rw [T_eq_40] at hd
  exact exclude exps40 certs40 fact_40_checked (by decide +kernel) (by decide +kernel)
    sBound40 matches40 check40 hQ hd
#print axioms exclude_40
private def F41 : Nat := 0x8eeae81b84c7f27e080fde64ff05254000000000
private def T41 : Nat := 41
private def S41 : Nat := 6
private def exps41 : List (Nat × Nat) := [(41, 1)]
private def certs41 : List (Nat × Gap) := [(1,⟨rootFrom (F41*1) (3209096244 <<< 48) 16, 1, 6, 1, 5⟩), (41,⟨rootFrom (F41*41) (2568530243 <<< 51) 16, 1, 3, 2, 5⟩)]
private theorem check41 : (certs41.all fun (r,w) => w.check (F41*r) S41) = true := by decide +kernel
private theorem sBound41 : T41 < (S41+1)^2 := by decide +kernel
private theorem matches41 : (certs41.map Prod.fst) = cores (exps41.map Prod.fst) := by decide +kernel
private theorem T_eq_41 : divProd 41 = T41 := by decide +kernel
private theorem fact_41_checked : F41*T41 = factorial 41 := by
  change F41*T41 = factFrom 1 0 (0+41)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_41 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 41) : factorial 41/Q+1 ≠ y^2 := by
  rw [T_eq_41] at hd
  exact exclude exps41 certs41 fact_41_checked (by decide +kernel) (by decide +kernel)
    sBound41 matches41 check41 hQ hd
#print axioms exclude_41
private def F42 : Nat := 0x143f3e6ec4005a14e54023ede9238800000000
private def T42 : Nat := 3111696
private def S42 : Nat := 1764
private def exps42 : List (Nat × Nat) := [(2, 4), (3, 4), (7, 4)]
private def certs42 : List (Nat × Gap) := [(1,⟨rootFrom (F42*1) (2415742909 <<< 43) 16, 218, 929, 371, 1581⟩), (7,⟨rootFrom (F42*7) (3195727484 <<< 44) 16, 267, 1760, 218, 1437⟩), (3,⟨rootFrom (F42*3) (4184189456 <<< 43) 16, 1076, 1469, 397, 542⟩), (21,⟨rootFrom (F42*21) (2767581185 <<< 45) 16, 74, 1735, 9, 211⟩), (2,⟨rootFrom (F42*2) (3416376385 <<< 43) 16, 610, 1103, 537, 971⟩), (14,⟨rootFrom (F42*14) (2259720575 <<< 45) 16, 217, 249, 1458, 1673⟩), (6,⟨rootFrom (F42*6) (2958668738 <<< 44) 16, 27, 617, 74, 1691⟩), (42,⟨rootFrom (F42*42) (3913950846 <<< 45) 16, 751, 844, 1179, 1325⟩)]
private theorem check42 : (certs42.all fun (r,w) => w.check (F42*r) S42) = true := by decide +kernel
private theorem sBound42 : T42 < (S42+1)^2 := by decide +kernel
private theorem matches42 : (certs42.map Prod.fst) = cores (exps42.map Prod.fst) := by decide +kernel
private theorem T_eq_42 : divProd 42 = T42 := by decide +kernel
private theorem fact_42_checked : F42*T42 = factorial 42 := by
  change F42*T42 = factFrom 1 0 (0+42)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_42 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 42) : factorial 42/Q+1 ≠ y^2 := by
  rw [T_eq_42] at hd
  exact exclude exps42 certs42 fact_42_checked (by decide +kernel) (by decide +kernel)
    sBound42 matches42 check42 hQ hd
#print axioms exclude_42
private def F43 : Nat := 0x3c1581d491b28f523c23abdf35b689c908000000000
private def T43 : Nat := 43
private def S43 : Nat := 6
private def exps43 : List (Nat × Nat) := [(43, 1)]
private def certs43 : List (Nat × Gap) := [(1,⟨rootFrom (F43*1) (4161494620 <<< 53) 16, 5, 6, 1, 1⟩), (43,⟨rootFrom (F43*43) (3411093142 <<< 56) 16, 2, 3, 3, 4⟩)]
private theorem check43 : (certs43.all fun (r,w) => w.check (F43*r) S43) = true := by decide +kernel
private theorem sBound43 : T43 < (S43+1)^2 := by decide +kernel
private theorem matches43 : (certs43.map Prod.fst) = cores (exps43.map Prod.fst) := by decide +kernel
private theorem T_eq_43 : divProd 43 = T43 := by decide +kernel
private theorem fact_43_checked : F43*T43 = factorial 43 := by
  change F43*T43 = factFrom 1 0 (0+43)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_43 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 43) : factorial 43/Q+1 ≠ y^2 := by
  rw [T_eq_43] at hd
  exact exclude exps43 certs43 fact_43_checked (by decide +kernel) (by decide +kernel)
    sBound43 matches43 check43 hQ hd
#print axioms exclude_43
private def F44 : Nat := 0x155a27ca7bb5ef3ad80436bb392bb6411800000000
private def T44 : Nat := 85184
private def S44 : Nat := 291
private def exps44 : List (Nat × Nat) := [(2, 6), (11, 3)]
private def certs44 : List (Nat × Gap) := [(1,⟨rootFrom (F44*1) (2480795013 <<< 51) 16, 100, 103, 267, 275⟩), (11,⟨rootFrom (F44*11) (4113933119 <<< 52) 16, 10, 267, 3, 80⟩), (2,⟨rootFrom (F44*2) (3508373952 <<< 51) 16, 144, 215, 71, 106⟩), (22,⟨rootFrom (F44*22) (2908990006 <<< 53) 16, 85, 274, 9, 29⟩)]
private theorem check44 : (certs44.all fun (r,w) => w.check (F44*r) S44) = true := by decide +kernel
private theorem sBound44 : T44 < (S44+1)^2 := by decide +kernel
private theorem matches44 : (certs44.map Prod.fst) = cores (exps44.map Prod.fst) := by decide +kernel
private theorem T_eq_44 : divProd 44 = T44 := by decide +kernel
private theorem fact_44_checked : F44*T44 = factorial 44 := by
  change F44*T44 = factFrom 1 0 (0+44)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_44 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 44) : factorial 44/Q+1 ≠ y^2 := by
  rw [T_eq_44] at hd
  exact exclude exps44 certs44 fact_44_checked (by decide +kernel) (by decide +kernel)
    sBound44 matches44 check44 hQ hd
#print axioms exclude_44
private def F45 : Nat := 0x382343d3e1c284a4d26bea8a01e4937220000000000
private def T45 : Nat := 91125
private def S45 : Nat := 301
private def exps45 : List (Nat × Nat) := [(3, 6), (5, 3)]
private def certs45 : List (Nat × Gap) := [(1,⟨rootFrom (F45*1) (4022512383 <<< 53) 16, 20, 273, 17, 232⟩), (5,⟨rootFrom (F45*5) (2248652783 <<< 55) 16, 2, 107, 5, 267⟩), (3,⟨rootFrom (F45*3) (3483597911 <<< 54) 16, 29, 236, 22, 179⟩), (15,⟨rootFrom (F45*15) (3894780868 <<< 55) 16, 5, 8, 187, 299⟩)]
private theorem check45 : (certs45.all fun (r,w) => w.check (F45*r) S45) = true := by decide +kernel
private theorem sBound45 : T45 < (S45+1)^2 := by decide +kernel
private theorem matches45 : (certs45.map Prod.fst) = cores (exps45.map Prod.fst) := by decide +kernel
private theorem T_eq_45 : divProd 45 = T45 := by decide +kernel
private theorem fact_45_checked : F45*T45 = factorial 45 := by
  change F45*T45 = factFrom 1 0 (0+45)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_45 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 45) : factorial 45/Q+1 ≠ y^2 := by
  rw [T_eq_45] at hd
  exact exclude exps45 certs45 fact_45_checked (by decide +kernel) (by decide +kernel)
    sBound45 matches45 check45 hQ hd
#print axioms exclude_45
private def F46 : Nat := 0x1b267ab73634cce77af8029d8254cb34ff830000000000
private def T46 : Nat := 2116
private def S46 : Nat := 46
private def exps46 : List (Nat × Nat) := [(2, 2), (23, 2)]
private def certs46 : List (Nat × Gap) := [(1,⟨rootFrom (F46*1) (2797417392 <<< 59) 16, 45, 46, 1, 1⟩), (23,⟨rootFrom (F46*23) (3353985628 <<< 61) 16, 5, 28, 7, 39⟩), (2,⟨rootFrom (F46*2) (3956145615 <<< 59) 16, 5, 8, 27, 43⟩), (46,⟨rootFrom (F46*46) (2371625982 <<< 62) 16, 21, 40, 10, 19⟩)]
private theorem check46 : (certs46.all fun (r,w) => w.check (F46*r) S46) = true := by decide +kernel
private theorem sBound46 : T46 < (S46+1)^2 := by decide +kernel
private theorem matches46 : (certs46.map Prod.fst) = cores (exps46.map Prod.fst) := by decide +kernel
private theorem T_eq_46 : divProd 46 = T46 := by decide +kernel
private theorem fact_46_checked : F46*T46 = factorial 46 := by
  change F46*T46 = factFrom 1 0 (0+46)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_46 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 46) : factorial 46/Q+1 ≠ y^2 := by
  rw [T_eq_46] at hd
  exact exclude exps46 certs46 fact_46_checked (by decide +kernel) (by decide +kernel)
    sBound46 matches46 check46 hQ hd
#print axioms exclude_46
private def F47 : Nat := 0xe06a0e525c0c6da95469f59de944dfa20ff6cc0000000000
private def T47 : Nat := 47
private def S47 : Nat := 6
private def exps47 : List (Nat × Nat) := [(47, 1)]
private def certs47 : List (Nat × Gap) := [(1,⟨rootFrom (F47*1) (4021287501 <<< 64) 16, 2, 3, 3, 4⟩), (47,⟨rootFrom (F47*47) (3446069769 <<< 67) 16, 1, 2, 3, 5⟩)]
private theorem check47 : (certs47.all fun (r,w) => w.check (F47*r) S47) = true := by decide +kernel
private theorem sBound47 : T47 < (S47+1)^2 := by decide +kernel
private theorem matches47 : (certs47.map Prod.fst) = cores (exps47.map Prod.fst) := by decide +kernel
private theorem T_eq_47 : divProd 47 = T47 := by decide +kernel
private theorem fact_47_checked : F47*T47 = factorial 47 := by
  change F47*T47 = factFrom 1 0 (0+47)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_47 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 47) : factorial 47/Q+1 ≠ y^2 := by
  rw [T_eq_47] at hd
  exact exclude exps47 certs47 fact_47_checked (by decide +kernel) (by decide +kernel)
    sBound47 matches47 check47 hQ hd
#print axioms exclude_47
private def F48 : Nat := 0x823737b7b0ab8ea49f99230fc690428d718f34000000
private def T48 : Nat := 254803968
private def S48 : Nat := 15962
private def exps48 : List (Nat × Nat) := [(2, 20), (3, 5)]
private def certs48 : List (Nat × Gap) := [(1,⟨rootFrom (F48*1) (3063173128 <<< 56) 16, 2099, 4052, 7404, 14293⟩), (3,⟨rootFrom (F48*3) (2652785745 <<< 57) 16, 1529, 2311, 9043, 13668⟩), (2,⟨rootFrom (F48*2) (2165990491 <<< 57) 16, 11421, 15214, 3535, 4709⟩), (6,⟨rootFrom (F48*6) (3751605579 <<< 57) 16, 2889, 10630, 1900, 6991⟩)]
private theorem check48 : (certs48.all fun (r,w) => w.check (F48*r) S48) = true := by decide +kernel
private theorem sBound48 : T48 < (S48+1)^2 := by decide +kernel
private theorem matches48 : (certs48.map Prod.fst) = cores (exps48.map Prod.fst) := by decide +kernel
private theorem T_eq_48 : divProd 48 = T48 := by decide +kernel
private theorem fact_48_checked : F48*T48 = factorial 48 := by
  change F48*T48 = factFrom 1 0 (0+48)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_48 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 48) : factorial 48/Q+1 ≠ y^2 := by
  rw [T_eq_48] at hd
  exact exclude exps48 certs48 fact_48_checked (by decide +kernel) (by decide +kernel)
    sBound48 matches48 check48 hQ hd
#print axioms exclude_48
theorem band_39_49 {n Q y : Nat} (lo : 39 ≤ n) (hi : n < 49) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn39 : n=39
  · subst n; exact exclude_39 hQ hd
  by_cases hn40 : n=40
  · subst n; exact exclude_40 hQ hd
  by_cases hn41 : n=41
  · subst n; exact exclude_41 hQ hd
  by_cases hn42 : n=42
  · subst n; exact exclude_42 hQ hd
  by_cases hn43 : n=43
  · subst n; exact exclude_43 hQ hd
  by_cases hn44 : n=44
  · subst n; exact exclude_44 hQ hd
  by_cases hn45 : n=45
  · subst n; exact exclude_45 hQ hd
  by_cases hn46 : n=46
  · subst n; exact exclude_46 hQ hd
  by_cases hn47 : n=47
  · subst n; exact exclude_47 hQ hd
  by_cases hn48 : n=48
  · subst n; exact exclude_48 hQ hd
  omega
end KihelFarey
