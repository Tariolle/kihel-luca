module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F99 : Nat := 0x4b389ff5a8c2971de72f3946252fc61f0d7becfe5993d89e2bb3cb717b22bd608bb381aa06550f4345cb6e9f9598b63474077800000000000000000000000
private def T99 : Nat := 970299
private def S99 : Nat := 985
private def exps99 : List (Nat × Nat) := [(3, 6), (11, 3)]
private def certs99 : List (Nat × Gap) := [(1,⟨rootFrom (F99*1) (2328144762 <<< 218) 16, 91, 302, 295, 979⟩), (11,⟨rootFrom (F99*11) (3860791316 <<< 219) 16, 99, 299, 248, 749⟩), (3,⟨rootFrom (F99*3) (4032465014 <<< 218) 16, 301, 775, 87, 224⟩), (33,⟨rootFrom (F99*33) (3343543358 <<< 220) 16, 142, 275, 489, 947⟩)]
private theorem check99 : (certs99.all fun (r,w) => w.check (F99*r) S99) = true := by decide +kernel
private theorem sBound99 : T99 < (S99+1)^2 := by decide +kernel
private theorem matches99 : (certs99.map Prod.fst) = cores (exps99.map Prod.fst) := by decide +kernel
private theorem T_eq_99 : divProd 99 = T99 := by decide +kernel
private theorem fact_99_checked : F99*T99 = factorial 99 := by
  change F99*T99 = factFrom 1 0 (0+99)
  rw [factFrom_add, anchor_0]
  decide +kernel
theorem exclude_99 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 99) : factorial 99/Q+1 ≠ y^2 := by
  rw [T_eq_99] at hd
  exact exclude exps99 certs99 fact_99_checked (by decide +kernel) (by decide +kernel)
    sBound99 matches99 check99 hQ hd
#print axioms exclude_99
private def F100 : Nat := 0x74c77e7ef06cc3444b96fd37ab2a4c22578d9ac2431b2efba5ef7a802ce4c7a778a73f09613b626b3bb2a9cc34136b79a498890000000000000000000000
private def T100 : Nat := 1000000000
private def S100 : Nat := 31622
private def exps100 : List (Nat × Nat) := [(2, 9), (5, 9)]
private def certs100 : List (Nat × Gap) := [(1,⟨rootFrom (F100*1) (2900833245 <<< 216) 16, 290, 30051, 141, 14611⟩), (5,⟨rootFrom (F100*5) (3243230164 <<< 217) 16, 6752, 10871, 17607, 28348⟩), (2,⟨rootFrom (F100*2) (4102397717 <<< 216) 16, 11731, 30119, 5306, 13623⟩), (10,⟨rootFrom (F100*10) (2293310042 <<< 218) 16, 23804, 31225, 14165, 18581⟩)]
private theorem check100 : (certs100.all fun (r,w) => w.check (F100*r) S100) = true := by decide +kernel
private theorem sBound100 : T100 < (S100+1)^2 := by decide +kernel
private theorem matches100 : (certs100.map Prod.fst) = cores (exps100.map Prod.fst) := by decide +kernel
private theorem T_eq_100 : divProd 100 = T100 := by decide +kernel
private theorem fact_100_checked : F100*T100 = factorial 100 := by
  change F100*T100 = factFrom 1 0 (100+0)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_100 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 100) : factorial 100/Q+1 ≠ y^2 := by
  rw [T_eq_100] at hd
  exact exclude exps100 certs100 fact_100_checked (by decide +kernel) (by decide +kernel)
    sBound100 matches100 check100 hQ hd
#print axioms exclude_100
private def F101 : Nat := 0x1b30964ec395dc24069528d54bbda40d16e966ef9a70eb21b5b2943a321cdf10391745570cca9420c6ecb3b72ed2ee8b02ea2735c61a000000000000000000000000
private def T101 : Nat := 101
private def S101 : Nat := 10
private def exps101 : List (Nat × Nat) := [(101, 1)]
private def certs101 : List (Nat × Gap) := [(1,⟨rootFrom (F101*1) (2799450734 <<< 231) 16, 3, 8, 2, 5⟩), (101,⟨rootFrom (F101*101) (3516766461 <<< 234) 16, 2, 9, 1, 4⟩)]
private theorem check101 : (certs101.all fun (r,w) => w.check (F101*r) S101) = true := by decide +kernel
private theorem sBound101 : T101 < (S101+1)^2 := by decide +kernel
private theorem matches101 : (certs101.map Prod.fst) = cores (exps101.map Prod.fst) := by decide +kernel
private theorem T_eq_101 : divProd 101 = T101 := by decide +kernel
private theorem fact_101_checked : F101*T101 = factorial 101 := by
  change F101*T101 = factFrom 1 0 (100+1)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_101 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 101) : factorial 101/Q+1 ≠ y^2 := by
  rw [T_eq_101] at hd
  exact exclude exps101 certs101 fact_101_checked (by decide +kernel) (by decide +kernel)
    sBound101 matches101 check101 hQ hd
#print axioms exclude_101
private def F102 : Nat := 0xa997af8564bfc82f8aee9ae7b489d481c274288d6ebbcc1ad633af4a44cb17c0a7bd9685cb20d54d16795f2569b20b37e9779538c00000000000000000000000
private def T102 : Nat := 108243216
private def S102 : Nat := 10404
private def exps102 : List (Nat × Nat) := [(2, 4), (3, 4), (17, 4)]
private def certs102 : List (Nat × Gap) := [(1,⟨rootFrom (F102*1) (3495773034 <<< 224) 16, 4457, 10400, 3, 7⟩), (17,⟨rootFrom (F102*17) (3603360366 <<< 226) 16, 2837, 4044, 4896, 6979⟩), (3,⟨rootFrom (F102*3) (3027428253 <<< 225) 16, 4723, 6994, 6393, 9467⟩), (51,⟨rootFrom (F102*51) (3120601616 <<< 227) 16, 309, 8669, 200, 5611⟩), (2,⟨rootFrom (F102*2) (2471884818 <<< 225) 16, 3251, 6308, 3804, 7381⟩), (34,⟨rootFrom (F102*34) (2547960550 <<< 227) 16, 246, 359, 7097, 10357⟩), (6,⟨rootFrom (F102*6) (4281430095 <<< 225) 16, 6503, 9251, 3978, 5659⟩), (102,⟨rootFrom (F102*102) (2206598564 <<< 228) 16, 6701, 7574, 5304, 5995⟩)]
private theorem check102 : (certs102.all fun (r,w) => w.check (F102*r) S102) = true := by decide +kernel
private theorem sBound102 : T102 < (S102+1)^2 := by decide +kernel
private theorem matches102 : (certs102.map Prod.fst) = cores (exps102.map Prod.fst) := by decide +kernel
private theorem T_eq_102 : divProd 102 = T102 := by decide +kernel
private theorem fact_102_checked : F102*T102 = factorial 102 := by
  change F102*T102 = factFrom 1 0 (100+2)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_102 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 102) : factorial 102/Q+1 ≠ y^2 := by
  rw [T_eq_102] at hd
  exact exclude exps102 certs102 fact_102_checked (by decide +kernel) (by decide +kernel)
    sBound102 matches102 check102 hQ hd
#print axioms exclude_102
private def F103 : Nat := 0x4462d40b5a2c8b0f1c0e681377df98fc6c0049c5e290c16368de868fdeca5d88ed976786514c034ff05296825ae4c5b7e1f4ad5e5fa0a4c000000000000000000000000
private def T103 : Nat := 103
private def S103 : Nat := 10
private def exps103 : List (Nat × Nat) := [(103, 1)]
private def certs103 : List (Nat × Gap) := [(1,⟨rootFrom (F103*1) (2219850015 <<< 238) 16, 4, 5, 5, 6⟩), (103,⟨rootFrom (F103*103) (2816127137 <<< 241) 16, 4, 5, 5, 6⟩)]
private theorem check103 : (certs103.all fun (r,w) => w.check (F103*r) S103) = true := by decide +kernel
private theorem sBound103 : T103 < (S103+1)^2 := by decide +kernel
private theorem matches103 : (certs103.map Prod.fst) = cores (exps103.map Prod.fst) := by decide +kernel
private theorem T_eq_103 : divProd 103 = T103 := by decide +kernel
private theorem fact_103_checked : F103*T103 = factorial 103 := by
  change F103*T103 = factFrom 1 0 (100+3)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_103 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 103) : factorial 103/Q+1 ≠ y^2 := by
  rw [T_eq_103] at hd
  exact exclude exps103 certs103 fact_103_checked (by decide +kernel) (by decide +kernel)
    sBound103 matches103 check103 hQ hd
#print axioms exclude_103
private def F104 : Nat := 0x19a60e8255ca17f4e3412de8c5d640230355fc353e7c702637697b872cfd7a96ddb68358b66fb4cdb29343c090166a153134f743ac14a20000000000000000000000
private def T104 : Nat := 116985856
private def S104 : Nat := 10816
private def exps104 : List (Nat × Nat) := [(2, 12), (13, 4)]
private def certs104 : List (Nat × Gap) := [(1,⟨rootFrom (F104*1) (2718956161 <<< 231) 16, 5491, 6053, 6087, 6710⟩), (13,⟨rootFrom (F104*13) (2450833963 <<< 233) 16, 501, 8281, 622, 10281⟩), (2,⟨rootFrom (F104*2) (3845184678 <<< 231) 16, 1145, 4964, 2454, 10639⟩), (26,⟨rootFrom (F104*26) (3466002630 <<< 233) 16, 2027, 5712, 3241, 9133⟩)]
private theorem check104 : (certs104.all fun (r,w) => w.check (F104*r) S104) = true := by decide +kernel
private theorem sBound104 : T104 < (S104+1)^2 := by decide +kernel
private theorem matches104 : (certs104.map Prod.fst) = cores (exps104.map Prod.fst) := by decide +kernel
private theorem T_eq_104 : divProd 104 = T104 := by decide +kernel
private theorem fact_104_checked : F104*T104 = factorial 104 := by
  change F104*T104 = factFrom 1 0 (100+4)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_104 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 104) : factorial 104/Q+1 ≠ y^2 := by
  rw [T_eq_104] at hd
  exact exclude exps104 certs104 fact_104_checked (by decide +kernel) (by decide +kernel)
    sBound104 matches104 check104 hQ hd
#print axioms exclude_104
private def F105 : Nat := 0xa1ff88d0c5a0f67f6ed0f2731b59712a40f3e02967af1921067488fceec027eadd87f28f1d4e9aa66476028d90a7c744519e330c5c520000000000000000000000000
private def T105 : Nat := 121550625
private def S105 : Nat := 11025
private def exps105 : List (Nat × Nat) := [(3, 4), (5, 4), (7, 4)]
private def certs105 : List (Nat × Gap) := [(1,⟨rootFrom (F105*1) (3416606385 <<< 234) 16, 704, 8017, 753, 8575⟩), (7,⟨rootFrom (F105*7) (2259872706 <<< 236) 16, 3674, 6707, 3439, 6278⟩), (5,⟨rootFrom (F105*5) (3819882065 <<< 235) 16, 7586, 9855, 1227, 1594⟩), (35,⟨rootFrom (F105*35) (2526614496 <<< 237) 16, 1871, 2518, 6602, 8885⟩), (3,⟨rootFrom (F105*3) (2958867925 <<< 235) 16, 6149, 10650, 347, 601⟩), (21,⟨rootFrom (F105*21) (3914214345 <<< 236) 16, 555, 5647, 658, 6695⟩), (15,⟨rootFrom (F105*15) (3308114908 <<< 236) 16, 229, 2287, 992, 9907⟩), (105,⟨rootFrom (F105*105) (2188112339 <<< 238) 16, 2122, 3995, 5403, 10172⟩)]
private theorem check105 : (certs105.all fun (r,w) => w.check (F105*r) S105) = true := by decide +kernel
private theorem sBound105 : T105 < (S105+1)^2 := by decide +kernel
private theorem matches105 : (certs105.map Prod.fst) = cores (exps105.map Prod.fst) := by decide +kernel
private theorem T_eq_105 : divProd 105 = T105 := by decide +kernel
private theorem fact_105_checked : F105*T105 = factorial 105 := by
  change F105*T105 = factFrom 1 0 (100+5)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_105 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 105) : factorial 105/Q+1 ≠ y^2 := by
  rw [T_eq_105] at hd
  exact exclude exps105 certs105 fact_105_checked (by decide +kernel) (by decide +kernel)
    sBound105 matches105 check105 hQ hd
#print axioms exclude_105
private def F106 : Nat := 0xb12887c1eb0a401be6db26b821c0798362e59878d618d66b203db6392acc83818bd5c3d5571128258b3c5d40a54e26251c0481dbaef22e4450000000000000000000000000
private def T106 : Nat := 11236
private def S106 : Nat := 106
private def exps106 : List (Nat × Nat) := [(2, 2), (53, 2)]
private def certs106 : List (Nat × Gap) := [(1,⟨rootFrom (F106*1) (3572898321 <<< 244) 16, 29, 95, 11, 36⟩), (53,⟨rootFrom (F106*53) (3251386550 <<< 247) 16, 20, 89, 9, 40⟩), (2,⟨rootFrom (F106*2) (2526420632 <<< 245) 16, 16, 49, 33, 101⟩), (106,⟨rootFrom (F106*106) (2299077478 <<< 248) 16, 15, 106, 1, 7⟩)]
private theorem check106 : (certs106.all fun (r,w) => w.check (F106*r) S106) = true := by decide +kernel
private theorem sBound106 : T106 < (S106+1)^2 := by decide +kernel
private theorem matches106 : (certs106.map Prod.fst) = cores (exps106.map Prod.fst) := by decide +kernel
private theorem T_eq_106 : divProd 106 = T106 := by decide +kernel
private theorem fact_106_checked : F106*T106 = factorial 106 := by
  change F106*T106 = factFrom 1 0 (100+6)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_106 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 106) : factorial 106/Q+1 ≠ y^2 := by
  rw [T_eq_106] at hd
  exact exclude exps106 certs106 fact_106_checked (by decide +kernel) (by decide +kernel)
    sBound106 matches106 check106 hQ hd
#print axioms exclude_106
private def F107 : Nat := 0x1e5f96e67b300de5c8a06aaf69a963d54aa0a5181794da22f5d31491e51a783be1dd72473fa16d060fd3256ce9575a0234c1b5d38e0a7d76ae4740000000000000000000000000
private def T107 : Nat := 107
private def S107 : Nat := 10
private def exps107 : List (Nat × Nat) := [(107, 1)]
private def certs107 : List (Nat × Gap) := [(1,⟨rootFrom (F107*1) (2958806422 <<< 251) 16, 1, 3, 3, 8⟩), (107,⟨rootFrom (F107*107) (3825766452 <<< 254) 16, 4, 7, 3, 5⟩)]
private theorem check107 : (certs107.all fun (r,w) => w.check (F107*r) S107) = true := by decide +kernel
private theorem sBound107 : T107 < (S107+1)^2 := by decide +kernel
private theorem matches107 : (certs107.map Prod.fst) = cores (exps107.map Prod.fst) := by decide +kernel
private theorem T_eq_107 : divProd 107 = T107 := by decide +kernel
private theorem fact_107_checked : F107*T107 = factorial 107 := by
  change F107*T107 = factFrom 1 0 (100+7)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_107 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 107) : factorial 107/Q+1 ≠ y^2 := by
  rw [T_eq_107] at hd
  exact exclude exps107 certs107 fact_107_checked (by decide +kernel) (by decide +kernel)
    sBound107 matches107 check107 hQ hd
#print axioms exclude_107
private def F108 : Nat := 0x3b5fcfbbcab19a9167c47f1c28fd46ded075e32a9565f8c990fad5588ac1da2699c624f7065c53c5b3259c58be18f399cfd5d80aab8dfb1d00000000000000000000000
private def T108 : Nat := 1586874322944
private def S108 : Nat := 1259712
private def exps108 : List (Nat × Nat) := [(2, 12), (3, 18)]
private def certs108 : List (Nat × Gap) := [(1,⟨rootFrom (F108*1) (4136842553 <<< 237) 16, 279997, 795856, 418032, 1188203⟩), (3,⟨rootFrom (F108*3) (3582610743 <<< 238) 16, 648622, 670687, 1150029, 1189151⟩), (2,⟨rootFrom (F108*2) (2925189422 <<< 238) 16, 70129, 195977, 392737, 1097512⟩), (6,⟨rootFrom (F108*6) (2533288351 <<< 239) 16, 231247, 245259, 1153875, 1223792⟩)]
private theorem check108 : (certs108.all fun (r,w) => w.check (F108*r) S108) = true := by decide +kernel
private theorem sBound108 : T108 < (S108+1)^2 := by decide +kernel
private theorem matches108 : (certs108.map Prod.fst) = cores (exps108.map Prod.fst) := by decide +kernel
private theorem T_eq_108 : divProd 108 = T108 := by decide +kernel
private theorem fact_108_checked : F108*T108 = factorial 108 := by
  change F108*T108 = factFrom 1 0 (100+8)
  rw [factFrom_add, anchor_100]
  decide +kernel
theorem exclude_108 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 108) : factorial 108/Q+1 ≠ y^2 := by
  rw [T_eq_108] at hd
  exact exclude exps108 certs108 fact_108_checked (by decide +kernel) (by decide +kernel)
    sBound108 matches108 check108 hQ hd
#print axioms exclude_108
theorem band_99_109 {n Q y : Nat} (lo : 99 ≤ n) (hi : n < 109) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn99 : n=99
  · subst n; exact exclude_99 hQ hd
  by_cases hn100 : n=100
  · subst n; exact exclude_100 hQ hd
  by_cases hn101 : n=101
  · subst n; exact exclude_101 hQ hd
  by_cases hn102 : n=102
  · subst n; exact exclude_102 hQ hd
  by_cases hn103 : n=103
  · subst n; exact exclude_103 hQ hd
  by_cases hn104 : n=104
  · subst n; exact exclude_104 hQ hd
  by_cases hn105 : n=105
  · subst n; exact exclude_105 hQ hd
  by_cases hn106 : n=106
  · subst n; exact exclude_106 hQ hd
  by_cases hn107 : n=107
  · subst n; exact exclude_107 hQ hd
  by_cases hn108 : n=108
  · subst n; exact exclude_108 hQ hd
  omega
end KihelFarey
