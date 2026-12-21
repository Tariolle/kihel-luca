module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F199 : Nat := 0x44984182f73adcedf84081cdf9a12a0a0d966de2b12b565c990646f8293e7390ec9a77d42596cce8b612735bd18965ed1e93ac9037027c9ce64b82b01b6ba80d85ec42c29c98722955ca62a2c4c76eae04391006d0c76be9f102ff9300de15d63ea2fa66c7fd6f85c5fb32af970753350afb8a81f8c2c8c824af73a103877d2bf2ec000000000000000000000000000000000000000000000000
private def T199 : Nat := 199
private def S199 : Nat := 14
private def exps199 : List (Nat × Nat) := [(199, 1)]
private def certs199 : List (Nat × Gap) := [(1,⟨rootFrom (F199*1) (2223234721 <<< 584) 16, 2, 3, 9, 13⟩), (199,⟨rootFrom (F199*199) (3920323153 <<< 587) 16, 1, 4, 3, 11⟩)]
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
#print axioms exclude_199
private def F200 : Nat := 0xb73643642cbacf0d24dfb9e313c9f173aabb54b8cf31d3ecd3332185b37e87e4d16701667027676310b82dc7bab7a3f01a2061465d64d8aa59482c489575df501dda76a1c0185bd68338a72008cde0e725cf31012e3d0adc58554e9c45dee337dd88444e8ca941b5d5d87be54abe5634ad36155f005f38c778b25cbd317dd42800000000000000000000000000000000000000000000
private def T200 : Nat := 64000000000000
private def S200 : Nat := 8000000
private def exps200 : List (Nat × Nat) := [(2, 18), (5, 12)]
private def certs200 : List (Nat × Gap) := [(1,⟨rootFrom (F200*1) (3633429985 <<< 568) 16, 195313, 4779182, 305408, 7473135⟩), (5,⟨rootFrom (F200*5) (4062298219 <<< 569) 16, 5832663, 7276721, 893747, 1115022⟩), (2,⟨rootFrom (F200*2) (2569222982 <<< 569) 16, 4219849, 5417855, 4391534, 5638281⟩), (10,⟨rootFrom (F200*10) (2872478618 <<< 570) 16, 5372463, 5803897, 7266163, 7849670⟩)]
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
#print axioms exclude_200
private def F201 : Nat := 0x350e7165e55b19edb73894cc7db3108e61fe066d3b43de617e296eb1b2aff24d96878e9859699d9dde05c0f2d7205d20482afa8744a87d995bae11392b7f68b614eb661ae7d96a7350a541b49593ba9552f2a9f7e605dea723221ec1586ea4b612475f87c7069d10e7435ece6bf1024f1df28fa1443116c33e71e59358a8ff1b1b9da0000000000000000000000000000000000000000000000000
private def T201 : Nat := 40401
private def S201 : Nat := 201
private def exps201 : List (Nat × Nat) := [(3, 2), (67, 2)]
private def certs201 : List (Nat × Gap) := [(1,⟨rootFrom (F201*1) (3910558946 <<< 587) 16, 56, 131, 59, 138⟩), (67,⟨rootFrom (F201*67) (4001163063 <<< 590) 16, 147, 191, 137, 178⟩), (3,⟨rootFrom (F201*3) (3386643390 <<< 588) 16, 8, 11, 139, 191⟩), (201,⟨rootFrom (F201*201) (3465108858 <<< 591) 16, 65, 103, 77, 122⟩)]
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
#print axioms exclude_201
private def F202 : Nat := 0x29738bd4ffceb96186e47a3b6d096d6cc8aad2cb1267edfde69c6649f2e51d751a2eed248f7aa358131179b344acf689eb3bea1dc51ee764de532311e5d4776d2f809038da2d247a755b7c779fe3c1f1f0833834f7b47506b0280ed99461a674c2fbcfa8e2bc4048fe43528f339bcaff3f501ac21b38bf6998f5a5bdd5c1eecaa3920390000000000000000000000000000000000000000000000000
private def T202 : Nat := 40804
private def S202 : Nat := 202
private def exps202 : List (Nat × Nat) := [(2, 2), (101, 2)]
private def certs202 : List (Nat × Gap) := [(1,⟨rootFrom (F202*1) (3456521214 <<< 591) 16, 99, 151, 40, 61⟩), (101,⟨rootFrom (F202*101) (2171100518 <<< 595) 16, 40, 199, 39, 194⟩), (2,⟨rootFrom (F202*2) (2444129590 <<< 592) 16, 57, 125, 83, 182⟩), (202,⟨rootFrom (F202*202) (3070399797 <<< 595) 16, 13, 14, 183, 197⟩)]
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
#print axioms exclude_202
private def F203 : Nat := 0x208bed10493f75248e5907c6d142241feab8ba33088558cbde7814f7073f48e208d5981c2ca2f3d7069e044e09af9bfae9457c9c4d003ec9d1f3ff102948d04afdac04c95422617830d5f5f711b2f7b5a1473021dd5e6153106c103b315f5a3463438c68af082f3e5b587238fd77b4415c18922c26c0cb19abd301219b02755d7dca8234c0000000000000000000000000000000000000000000000000
private def T203 : Nat := 41209
private def S203 : Nat := 203
private def exps203 : List (Nat × Nat) := [(7, 2), (29, 2)]
private def certs203 : List (Nat × Gap) := [(1,⟨rootFrom (F203*1) (3062827900 <<< 595) 16, 21, 74, 44, 155⟩), (29,⟨rootFrom (F203*29) (4123458254 <<< 597) 16, 137, 145, 120, 127⟩), (7,⟨rootFrom (F203*7) (4051740466 <<< 596) 16, 133, 202, 27, 41⟩), (203,⟨rootFrom (F203*203) (2727411271 <<< 599) 16, 89, 196, 5, 11⟩)]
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
#print axioms exclude_203
private def F204 : Nat := 0x3fb076eb63e38bed8da6a558b74dd70dbe638b8aaa59d597942926cee0e7abbedfffbe105526e41685c79387a9808ecb6625909b06664b1909401a0b3bdc0cf1a93257e2dfc7de885235eebbb523aef809c30c169b3d1868d5452a8f89e6be828f460a4b9156bd8e7682569db53e2aeeb7ebf6b1dc0baf711192bcff390edb3e3e3c900000000000000000000000000000000000000000000000
private def T204 : Nat := 72074394832896
private def S204 : Nat := 8489664
private def exps204 : List (Nat × Nat) := [(2, 12), (3, 6), (17, 6)]
private def certs204 : List (Nat × Gap) := [(1,⟨rootFrom (F204*1) (4284529741 <<< 583) 16, 2866509, 7463032, 1075189, 2799283⟩), (17,⟨rootFrom (F204*17) (2208196085 <<< 586) 16, 5319407, 5467326, 7886815, 8106127⟩), (3,⟨rootFrom (F204*3) (3710511599 <<< 584) 16, 4099721, 7781329, 398193, 755776⟩), (51,⟨rootFrom (F204*51) (3824707812 <<< 586) 16, 1480568, 7902123, 884691, 4721794⟩), (2,⟨rootFrom (F204*2) (3029620034 <<< 584) 16, 2023101, 8250493, 60019, 244766⟩), (34,⟨rootFrom (F204*34) (3122860851 <<< 586) 16, 6121193, 8114943, 402020, 532963⟩), (6,⟨rootFrom (F204*6) (2623727913 <<< 585) 16, 1600682, 6402793, 1403675, 5614757⟩), (102,⟨rootFrom (F204*102) (2704476830 <<< 587) 16, 3369865, 4043967, 3719913, 4464038⟩)]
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
#print axioms exclude_204
private def F205 : Nat := 0x145d8dc40dd8d2d324f35685bce87aea720c802ae93b5bbaa7e320aeb65736b3615e5f23f3c105615263515c3bf03c0f398119def485c3fdbae177a988f2e79d8ea11ac87bccf6cbdd896a42412767f891dd6e9b018f9e6b58a44baa9cfeefc56a293b61b1cbb233e2d8ac1f45502cb1e97a6eb6d5af9a5e8a221c690f32f0b3ab0c9a47b1c500000000000000000000000000000000000000000000000000
private def T205 : Nat := 42025
private def S205 : Nat := 205
private def exps205 : List (Nat × Nat) := [(5, 2), (41, 2)]
private def certs205 : List (Nat × Gap) := [(1,⟨rootFrom (F205*1) (2422795846 <<< 603) 16, 77, 96, 150, 187⟩), (41,⟨rootFrom (F205*41) (3878365700 <<< 605) 16, 11, 62, 30, 169⟩), (5,⟨rootFrom (F205*5) (2708768103 <<< 604) 16, 74, 77, 173, 180⟩), (205,⟨rootFrom (F205*205) (2168072337 <<< 607) 16, 17, 27, 114, 181⟩)]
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
#print axioms exclude_205
private def F206 : Nat := 0x103aa64735c5bdde7ba28e2aea2cf88393663e459cf0511cea2fb5d375cd240d447b17b0ccf0b4a44c42e23595565e62a323eee9994ba0493d5635263dfe30d0d049621ff7d22f22f448b6c768d2dd19f65ff536b2bbf7e89020de2e7fe043a51e9a9d624b3e189618661299995dc76c4828cb3a3bde18e00bf8834f5a2cd276dda49ee2f7c17580000000000000000000000000000000000000000000000000
private def T206 : Nat := 42436
private def S206 : Nat := 206
private def exps206 : List (Nat × Nat) := [(2, 2), (103, 2)]
private def certs206 : List (Nat × Gap) := [(1,⟨rootFrom (F206*1) (2162803624 <<< 607) 16, 141, 178, 61, 77⟩), (103,⟨rootFrom (F206*103) (2743757431 <<< 610) 16, 59, 145, 35, 86⟩), (2,⟨rootFrom (F206*2) (3058666217 <<< 607) 16, 55, 161, 41, 120⟩), (206,⟨rootFrom (F206*206) (3880258971 <<< 610) 16, 3, 7, 88, 205⟩)]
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
#print axioms exclude_206
private def F207 : Nat := 0x10129add8bdaa3ea039c7434d95124937d7af3798c1a00a4c843b4fcd20f0d2cb3e6dccc89e41a8101a0c5e27cdf54d49c86862be77fd6430c92cb533cda0b6f55be82ac062ab9a90971ec8cc71e397afe9330a97a6c3cd61225cbf36e0a5b05b6639af0e39b6c11cec8fe6fa5c75ba9c2d195ee18759a1590383fc06b40d429f0a0619c486b3600000000000000000000000000000000000000000000000000
private def T207 : Nat := 8869743
private def S207 : Nat := 2978
private def exps207 : List (Nat × Nat) := [(3, 6), (23, 3)]
private def certs207 : List (Nat × Gap) := [(1,⟨rootFrom (F207*1) (2152355297 <<< 607) 16, 457, 1151, 941, 2370⟩), (23,⟨rootFrom (F207*23) (2580583345 <<< 609) 16, 1807, 2948, 719, 1173⟩), (3,⟨rootFrom (F207*3) (3727988730 <<< 607) 16, 1130, 2527, 893, 1997⟩), (69,⟨rootFrom (F207*69) (2234850734 <<< 610) 16, 899, 990, 2371, 2611⟩)]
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
#print axioms exclude_207
private def F208 : Nat := 0x137f707e6925aac6c3dbb53655bad0361a8b4b64350b7d7f8e28cda9f8d67e0bf479c1946c2888d2e606e18e29bee387dc8b4f6a50a0309cfc505c5ab68fcd699d44ba96033cd7f57c45a1b4e4383c1f033d6abb73809195fd1aa8be418f9ede726154357525d6a398e53811d7d355f3283d39da37dd3adbff0a88c42cecadcf4b79bdf11bcfeeca0000000000000000000000000000000000000000000000
private def T208 : Nat := 389328928768
private def S208 : Nat := 623962
private def exps208 : List (Nat × Nat) := [(2, 20), (13, 5)]
private def certs208 : List (Nat × Gap) := [(1,⟨rootFrom (F208*1) (2370624641 <<< 603) 16, 127135, 131696, 574881, 595505⟩), (13,⟨rootFrom (F208*13) (4273704349 <<< 604) 16, 104, 622579, 3, 17959⟩), (2,⟨rootFrom (F208*2) (3352569519 <<< 603) 16, 296124, 412885, 385105, 536951⟩), (26,⟨rootFrom (F208*26) (3021965326 <<< 605) 16, 210742, 281389, 311631, 416099⟩)]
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
#print axioms exclude_208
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
end KihelFarey
