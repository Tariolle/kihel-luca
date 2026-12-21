module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F79 : Nat := 0x49934972874025e5ebda7afd83d54ca63060e31e73872fe66d7e32ed88e4313b232956e36c503c000000000000000000
private def T79 : Nat := 79
private def S79 : Nat := 8
private def exps79 : List (Nat × Nat) := [(79, 1)]
private def certs79 : List (Nat × Gap) := [(1,⟨rootFrom (F79*1) (2302533810 <<< 160) 16, 1, 3, 3, 8⟩), (79,⟨rootFrom (F79*79) (2558171019 <<< 163) 16, 0, 1, 1, 8⟩)]
private theorem check79 : (certs79.all fun (r,w) => w.check (F79*r) S79) = true := by decide +kernel
private theorem sBound79 : T79 < (S79+1)^2 := by decide +kernel
private theorem matches79 : (certs79.map Prod.fst) = cores (exps79.map Prod.fst) := by decide +kernel
private theorem T_eq_79 : divProd 79 = T79 := by decide +kernel
private theorem fact_79_checked : F79*T79 = factorial 79 := by
  change F79*T79 = factFrom 1 0 (0+79)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_79 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 79) : factorial 79/Q+1 ≠ y^2 := by
  rw [T_eq_79] at hd
  exact exclude exps79 certs79 fact_79_checked (by decide +kernel) (by decide +kernel)
    sBound79 matches79 check79 hQ hd
#print axioms exclude_79
private def F80 : Nat := 0x94cc7bf6c6fbcb3629feaae95c8a1a66a0eb44284914ade0c339634f644fbfb98b83872c324c400000000000000
private def T80 : Nat := 3276800000
private def S80 : Nat := 57243
private def exps80 : List (Nat × Nat) := [(2, 20), (5, 5)]
private def certs80 : List (Nat × Gap) := [(1,⟨rootFrom (F80*1) (3274458904 <<< 150) 16, 3979, 28547, 7872, 56477⟩), (5,⟨rootFrom (F80*5) (3660956350 <<< 151) 16, 8250, 19973, 19037, 46088⟩), (2,⟨rootFrom (F80*2) (2315392096 <<< 151) 16, 20411, 30778, 28310, 42689⟩), (10,⟨rootFrom (F80*10) (2588687061 <<< 152) 16, 3079, 27605, 5548, 49741⟩)]
private theorem check80 : (certs80.all fun (r,w) => w.check (F80*r) S80) = true := by decide +kernel
private theorem sBound80 : T80 < (S80+1)^2 := by decide +kernel
private theorem matches80 : (certs80.map Prod.fst) = cores (exps80.map Prod.fst) := by decide +kernel
private theorem T_eq_80 : divProd 80 = T80 := by decide +kernel
private theorem fact_80_checked : F80*T80 = factorial 80 := by
  change F80*T80 = factFrom 1 0 (0+80)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_80 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 80) : factorial 80/Q+1 ≠ y^2 := by
  rw [T_eq_80] at hd
  exact exclude exps80 certs80 fact_80_checked (by decide +kernel) (by decide +kernel)
    sBound80 matches80 check80 hQ hd
#print axioms exclude_80
private def F81 : Nat := 0x27ddad3d5a7db5b84741b4c50ff2b22290347f469448322f3f30b6cf5dd69864852e474f54acb40000000000000000000
private def T81 : Nat := 59049
private def S81 : Nat := 243
private def exps81 : List (Nat × Nat) := [(3, 10)]
private def certs81 : List (Nat × Gap) := [(1,⟨rootFrom (F81*1) (3389774398 <<< 161) 16, 26, 33, 171, 217⟩), (3,⟨rootFrom (F81*3) (2935630742 <<< 162) 16, 59, 82, 136, 189⟩)]
private theorem check81 : (certs81.all fun (r,w) => w.check (F81*r) S81) = true := by decide +kernel
private theorem sBound81 : T81 < (S81+1)^2 := by decide +kernel
private theorem matches81 : (certs81.map Prod.fst) = cores (exps81.map Prod.fst) := by decide +kernel
private theorem T_eq_81 : divProd 81 = T81 := by decide +kernel
private theorem fact_81_checked : F81*T81 = factorial 81 := by
  change F81*T81 = factFrom 1 0 (0+81)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_81 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 81) : factorial 81/Q+1 ≠ y^2 := by
  rw [T_eq_81] at hd
  exact exclude exps81 certs81 fact_81_checked (by decide +kernel) (by decide +kernel)
    sBound81 matches81 check81 hQ hd
#print axioms exclude_81
private def F82 : Nat := 0x7023d75f2e3732bcf59c53a06b754edc90c8f06860344d435d8adeea1cba880f5775118a74e7375a0000000000000000000
private def T82 : Nat := 6724
private def S82 : Nat := 82
private def exps82 : List (Nat × Nat) := [(2, 2), (41, 2)]
private def certs82 : List (Nat × Gap) := [(1,⟨rootFrom (F82*1) (2842628882 <<< 166) 16, 37, 67, 21, 38⟩), (41,⟨rootFrom (F82*41) (2275213237 <<< 169) 16, 3, 20, 11, 73⟩), (2,⟨rootFrom (F82*2) (4020084318 <<< 166) 16, 7, 40, 10, 57⟩), (82,⟨rootFrom (F82*82) (3217637417 <<< 169) 16, 21, 44, 32, 67⟩)]
private theorem check82 : (certs82.all fun (r,w) => w.check (F82*r) S82) = true := by decide +kernel
private theorem sBound82 : T82 < (S82+1)^2 := by decide +kernel
private theorem matches82 : (certs82.map Prod.fst) = cores (exps82.map Prod.fst) := by decide +kernel
private theorem T_eq_82 : divProd 82 = T82 := by decide +kernel
private theorem fact_82_checked : F82*T82 = factorial 82 := by
  change F82*T82 = factFrom 1 0 (0+82)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_82 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 82) : factorial 82/Q+1 ≠ y^2 := by
  rw [T_eq_82] at hd
  exact exclude exps82 certs82 fact_82_checked (by decide +kernel) (by decide +kernel)
    sBound82 matches82 check82 hQ hd
#print axioms exclude_82
private def F83 : Nat := 0xb816d64dff9e1d0ab231e048186752b594addca757eddbd5d64f386fd1a935db2f51ee0b8a68909d7e80000000000000000000
private def T83 : Nat := 83
private def S83 : Nat := 9
private def exps83 : List (Nat × Nat) := [(83, 1)]
private def certs83 : List (Nat × Gap) := [(1,⟨rootFrom (F83*1) (3642118255 <<< 172) 16, 2, 7, 1, 3⟩), (83,⟨rootFrom (F83*83) (4147659557 <<< 175) 16, 7, 8, 8, 9⟩)]
private theorem check83 : (certs83.all fun (r,w) => w.check (F83*r) S83) = true := by decide +kernel
private theorem sBound83 : T83 < (S83+1)^2 := by decide +kernel
private theorem matches83 : (certs83.map Prod.fst) = cores (exps83.map Prod.fst) := by decide +kernel
private theorem T_eq_83 : divProd 83 = T83 := by decide +kernel
private theorem fact_83_checked : F83*T83 = factorial 83 := by
  change F83*T83 = factFrom 1 0 (0+83)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_83 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 83) : factorial 83/Q+1 ≠ y^2 := by
  rw [T_eq_83] at hd
  exact exclude exps83 certs83 fact_83_checked (by decide +kernel) (by decide +kernel)
    sBound83 matches83 check83 hQ hd
#print axioms exclude_83
private def F84 : Nat := 0x3d4bb1dbc02595352fe21ae28dbd37858f439c213090306079a66f541c0bf2a33f7bd636ff1363600000000000000000
private def T84 : Nat := 351298031616
private def S84 : Nat := 592704
private def exps84 : List (Nat × Nat) := [(2, 12), (3, 6), (7, 6)]
private def certs84 : List (Nat × Gap) := [(1,⟨rootFrom (F84*1) (4203246087 <<< 159) 16, 32453, 43595, 411983, 553428⟩), (7,⟨rootFrom (F84*7) (2780185962 <<< 161) 16, 11611, 289074, 14521, 361523⟩), (3,⟨rootFrom (F84*3) (3640117890 <<< 160) 16, 117291, 549791, 25679, 120368⟩), (21,⟨rootFrom (F84*21) (2407711670 <<< 162) 16, 350242, 589397, 9859, 16591⟩), (2,⟨rootFrom (F84*2) (2972143812 <<< 160) 16, 15322, 27675, 318325, 574967⟩), (14,⟨rootFrom (F84*14) (3931776693 <<< 161) 16, 77785, 142733, 282697, 518740⟩), (6,⟨rootFrom (F84*6) (2573952045 <<< 161) 16, 30370, 576991, 5451, 103562⟩), (42,⟨rootFrom (F84*42) (3405018498 <<< 162) 16, 7275, 540934, 4789, 356087⟩)]
private theorem check84 : (certs84.all fun (r,w) => w.check (F84*r) S84) = true := by decide +kernel
private theorem sBound84 : T84 < (S84+1)^2 := by decide +kernel
private theorem matches84 : (certs84.map Prod.fst) = cores (exps84.map Prod.fst) := by decide +kernel
private theorem T_eq_84 : divProd 84 = T84 := by decide +kernel
private theorem fact_84_checked : F84*T84 = factorial 84 := by
  change F84*T84 = factFrom 1 0 (0+84)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_84 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 84) : factorial 84/Q+1 ≠ y^2 := by
  rw [T_eq_84] at hd
  exact exclude exps84 certs84 fact_84_checked (by decide +kernel) (by decide +kernel)
    sBound84 matches84 check84 hQ hd
#print axioms exclude_84
private def F85 : Nat := 0x3afba582df985ab7856c7f880a744e1fbb73001028a4ba87c2ecad3c4c42373b7389bba8af97ff46ca8e00000000000000000000
private def T85 : Nat := 7225
private def S85 : Nat := 85
private def exps85 : List (Nat × Nat) := [(5, 2), (17, 2)]
private def certs85 : List (Nat × Gap) := [(1,⟨rootFrom (F85*1) (4123189375 <<< 175) 16, 7, 59, 5, 42⟩), (17,⟨rootFrom (F85*17) (4250086327 <<< 177) 16, 71, 84, 11, 13⟩), (5,⟨rootFrom (F85*5) (2304932932 <<< 177) 16, 16, 53, 13, 43⟩), (85,⟨rootFrom (F85*85) (2375870485 <<< 179) 16, 28, 33, 45, 53⟩)]
private theorem check85 : (certs85.all fun (r,w) => w.check (F85*r) S85) = true := by decide +kernel
private theorem sBound85 : T85 < (S85+1)^2 := by decide +kernel
private theorem matches85 : (certs85.map Prod.fst) = cores (exps85.map Prod.fst) := by decide +kernel
private theorem T_eq_85 : divProd 85 = T85 := by decide +kernel
private theorem fact_85_checked : F85*T85 = factorial 85 := by
  change F85*T85 = factFrom 1 0 (0+85)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_85 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 85) : factorial 85/Q+1 ≠ y^2 := by
  rw [T_eq_85] at hd
  exact exclude exps85 certs85 fact_85_checked (by decide +kernel) (by decide +kernel)
    sBound85 matches85 check85 hQ hd
#print axioms exclude_85
private def F86 : Nat := 0x135b41e2ba54af2a7b66eb7add92014ff8c26cfc5f626e6063dd22aa2bf4c0d8b534f4aa5e8e0e2e61fbed00000000000000000000
private def T86 : Nat := 7396
private def S86 : Nat := 86
private def exps86 : List (Nat × Nat) := [(2, 2), (43, 2)]
private def certs86 : List (Nat × Gap) := [(1,⟨rootFrom (F86*1) (2362016894 <<< 179) 16, 27, 49, 43, 78⟩), (43,⟨rootFrom (F86*43) (3872195144 <<< 181) 16, 35, 82, 3, 7⟩), (2,⟨rootFrom (F86*2) (3340396326 <<< 179) 16, 85, 86, 1, 1⟩), (86,⟨rootFrom (F86*86) (2738055445 <<< 182) 16, 9, 82, 1, 9⟩)]
private theorem check86 : (certs86.all fun (r,w) => w.check (F86*r) S86) = true := by decide +kernel
private theorem sBound86 : T86 < (S86+1)^2 := by decide +kernel
private theorem matches86 : (certs86.map Prod.fst) = cores (exps86.map Prod.fst) := by decide +kernel
private theorem T_eq_86 : divProd 86 = T86 := by decide +kernel
private theorem fact_86_checked : F86*T86 = factorial 86 := by
  change F86*T86 = factFrom 1 0 (0+86)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_86 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 86) : factorial 86/Q+1 ≠ y^2 := by
  rw [T_eq_86] at hd
  exact exclude exps86 certs86 fact_86_checked (by decide +kernel) (by decide +kernel)
    sBound86 matches86 check86 hQ hd
#print axioms exclude_86
private def F87 : Nat := 0x66d85d54496b242a8b3f86777a5ae230ffc84a6bfdbdbeaf38d9e21cc1d2f4dd93b60e13822935475c7910c00000000000000000000
private def T87 : Nat := 7569
private def S87 : Nat := 87
private def exps87 : List (Nat × Nat) := [(3, 2), (29, 2)]
private def certs87 : List (Nat × Gap) := [(1,⟨rootFrom (F87*1) (2722274014 <<< 182) 16, 37, 57, 50, 77⟩), (29,⟨rootFrom (F87*29) (3664973553 <<< 184) 16, 14, 37, 25, 66⟩), (3,⟨rootFrom (F87*3) (2357558452 <<< 183) 16, 3, 28, 7, 65⟩), (87,⟨rootFrom (F87*87) (3173960202 <<< 185) 16, 23, 59, 16, 41⟩)]
private theorem check87 : (certs87.all fun (r,w) => w.check (F87*r) S87) = true := by decide +kernel
private theorem sBound87 : T87 < (S87+1)^2 := by decide +kernel
private theorem matches87 : (certs87.map Prod.fst) = cores (exps87.map Prod.fst) := by decide +kernel
private theorem T_eq_87 : divProd 87 = T87 := by decide +kernel
private theorem fact_87_checked : F87*T87 = factorial 87 := by
  change F87*T87 = factFrom 1 0 (0+87)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_87 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 87) : factorial 87/Q+1 ≠ y^2 := by
  rw [T_eq_87] at hd
  exact exclude exps87 certs87 fact_87_checked (by decide +kernel) (by decide +kernel)
    sBound87 matches87 check87 hQ hd
#print axioms exclude_87
private def F88 : Nat := 0x1246cc7343993fb69c5d31c25f10e25793dfc9f4ab6d62c830c1b1f30af48b995c1b5ec34f80e44e1b266a82000000000000000000
private def T88 : Nat := 59969536
private def S88 : Nat := 7744
private def exps88 : List (Nat × Nat) := [(2, 12), (11, 4)]
private def certs88 : List (Nat × Gap) := [(1,⟨rootFrom (F88*1) (2295181681 <<< 179) 16, 2671, 3526, 4964, 6553⟩), (11,⟨rootFrom (F88*11) (3806128230 <<< 180) 16, 4386, 6377, 2117, 3078⟩), (2,⟨rootFrom (F88*2) (3245877061 <<< 179) 16, 4363, 4822, 6977, 7711⟩), (22,⟨rootFrom (F88*22) (2691339082 <<< 181) 16, 47, 247, 1461, 7678⟩)]
private theorem check88 : (certs88.all fun (r,w) => w.check (F88*r) S88) = true := by decide +kernel
private theorem sBound88 : T88 < (S88+1)^2 := by decide +kernel
private theorem matches88 : (certs88.map Prod.fst) = cores (exps88.map Prod.fst) := by decide +kernel
private theorem T_eq_88 : divProd 88 = T88 := by decide +kernel
private theorem fact_88_checked : F88*T88 = factorial 88 := by
  change F88*T88 = factFrom 1 0 (0+88)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_88 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 88) : factorial 88/Q+1 ≠ y^2 := by
  rw [T_eq_88] at hd
  exact exclude exps88 certs88 fact_88_checked (by decide +kernel) (by decide +kernel)
    sBound88 matches88 check88 hQ hd
#print axioms exclude_88
theorem band_79_89 {n Q y : Nat} (lo : 79 ≤ n) (hi : n < 89) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn79 : n=79
  · subst n; exact exclude_79 hQ hd
  by_cases hn80 : n=80
  · subst n; exact exclude_80 hQ hd
  by_cases hn81 : n=81
  · subst n; exact exclude_81 hQ hd
  by_cases hn82 : n=82
  · subst n; exact exclude_82 hQ hd
  by_cases hn83 : n=83
  · subst n; exact exclude_83 hQ hd
  by_cases hn84 : n=84
  · subst n; exact exclude_84 hQ hd
  by_cases hn85 : n=85
  · subst n; exact exclude_85 hQ hd
  by_cases hn86 : n=86
  · subst n; exact exclude_86 hQ hd
  by_cases hn87 : n=87
  · subst n; exact exclude_87 hQ hd
  by_cases hn88 : n=88
  · subst n; exact exclude_88 hQ hd
  omega
end KihelFarey
