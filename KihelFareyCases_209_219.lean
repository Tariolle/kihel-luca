module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F209 : Nat := 0x874e479dd82b8a609758ea369d2c6c05013a52d51717b410031bdfce53836cd6f8bbf4956ee4e85d650e225e832dc68bdd214b3c0c9b16b64e94005c4d296f1bf66146cd1fa51c8cbcb5f2c9477d7589cc161ac36124f7cf894aa724a7251af83e0fb6e6bdcc6778c5bee7529906a4de4b069f238b4293e80f4c551abebdb70f0855b55de5334235c2000000000000000000000000000000000000000000000000000
private def T209 : Nat := 43681
private def S209 : Nat := 209
private def exps209 : List (Nat × Nat) := [(11, 2), (19, 2)]
private def certs209 : List (Nat × Gap) := [(1,⟨rootFrom (F209*1) (3122468413 <<< 618) 16, 2, 167, 1, 83⟩), (19,⟨rootFrom (F209*19) (3402631067 <<< 620) 16, 191, 204, 147, 157⟩), (11,⟨rootFrom (F209*11) (2589014036 <<< 620) 16, 76, 107, 103, 145⟩), (209,⟨rootFrom (F209*209) (2821312637 <<< 622) 16, 139, 153, 149, 164⟩)]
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
#print axioms exclude_209
private def F210 : Nat := 0x168ce5276bd2f21dcb9fc2421bf1d7317db11546e3bf5efcac0d27d316b5f1deee4340732ebadc7c56312d4b927dbba5db2c1ae40b1a3fcaae93be244152d230d9fba9fba82d05e9a2ab9bb3e5f6c97925f1299e58c92f7b9eb4778b95cb4e4b4868fb5bfdcde150c19dc17b417e0905473ea5f9a0e31116b693185cec0660c7a4f975406a40000000000000000000000000000000000000000000000000
private def T210 : Nat := 3782285936100000000
private def S210 : Nat := 1944810000
private def exps210 : List (Nat × Nat) := [(2, 8), (3, 8), (5, 8), (7, 8)]
private def certs210 : List (Nat × Gap) := [(1,⟨rootFrom (F210*1) (2549451332 <<< 599) 16, 470854547, 854385187, 861360541, 1562974578⟩), (7,⟨rootFrom (F210*7) (3372607102 <<< 600) 16, 678345379, 1144928495, 968835316, 1635224761⟩), (5,⟨rootFrom (F210*5) (2850373242 <<< 600) 16, 898816007, 1919961441, 221728977, 473635408⟩), (35,⟨rootFrom (F210*35) (3770689371 <<< 601) 16, 46597482, 1537790605, 17384827, 573726787⟩), (3,⟨rootFrom (F210*3) (2207889619 <<< 600) 16, 420334613, 792787196, 734331158, 1385011659⟩), (21,⟨rootFrom (F210*21) (2920763427 <<< 601) 16, 218202385, 314525846, 1144110016, 1649166991⟩), (15,⟨rootFrom (F210*15) (2468495638 <<< 601) 16, 745732761, 1618157381, 352775099, 765482838⟩), (105,⟨rootFrom (F210*105) (3265512785 <<< 602) 16, 50189481, 381456986, 231979016, 1763118775⟩), (2,⟨rootFrom (F210*2) (3605468650 <<< 599) 16, 686116581, 1289530667, 996363962, 1872629113⟩), (14,⟨rootFrom (F210*14) (2384793352 <<< 601) 16, 862504752, 1570001597, 351761669, 640305321⟩), (10,⟨rootFrom (F210*10) (4031036496 <<< 600) 16, 258848819, 285708673, 1599405585, 1765370416⟩), (70,⟨rootFrom (F210*70) (2666280024 <<< 602) 16, 112552011, 159603146, 1286750024, 1824661773⟩), (6,⟨rootFrom (F210*6) (3122427444 <<< 600) 16, 279893773, 488002399, 892692475, 1556433588⟩), (42,⟨rootFrom (F210*42) (4130583251 <<< 601) 16, 1931900317, 1934257544, 662014136, 662821899⟩), (30,⟨rootFrom (F210*30) (3490980009 <<< 601) 16, 1261294451, 1872196632, 487720321, 723945421⟩), (210,⟨rootFrom (F210*210) (2309066234 <<< 603) 16, 108465866, 1387642167, 137165385, 1754805259⟩)]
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
#print axioms exclude_210
private def F211 : Nat := 0x49fa9e3b965227838f7aaff2ccb738bc7c1c35900bcb395acbdc45bdccf5c54966f6215f4b2c39b7e8af23759b33945f808521a6d44ea475e4df4d18df56bce4bbad7700cddfbaadaecf805b47e087628191664b90e6eb325a0520ba1203a55786141be59372138b2fa4b6715d5ea8b6e1ace818ee3c8e98f783953b5575ab97d6f5ab17b52978b8ef11b7a4000000000000000000000000000000000000000000000000000
private def T211 : Nat := 211
private def S211 : Nat := 14
private def exps211 : List (Nat × Nat) := [(211, 1)]
private def certs211 : List (Nat × Gap) := [(1,⟨rootFrom (F211*1) (2308841071 <<< 630) 16, 9, 10, 10, 11⟩), (211,⟨rootFrom (F211*211) (4192231722 <<< 633) 16, 5, 9, 4, 7⟩)]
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
#print axioms exclude_211
private def F212 : Nat := 0x58e966974479b41799935c597ceb26c0722a7854e713c72a23948968139604b6a29170325e89e897c4a08c50777408cf5f7f4958223fb66ffb1a0b8c70c2a70dfb5a18003cc8b84291c127b53f540652d8c844431fb4a71c86cd62a97e8c2c83cd57df2e58710b00c6b3ea4e77b08efc0ef471cf0a17bfe2f3572600c57da7dc7e054360064b8afbf923c8c00000000000000000000000000000000000000000000000000
private def T212 : Nat := 9528128
private def S212 : Nat := 3086
private def exps212 : List (Nat × Nat) := [(2, 6), (53, 3)]
private def certs212 : List (Nat × Gap) := [(1,⟨rootFrom (F212*1) (2531158776 <<< 626) 16, 2933, 2939, 489, 490⟩), (53,⟨rootFrom (F212*53) (2303389254 <<< 629) 16, 195, 788, 707, 2857⟩), (2,⟨rootFrom (F212*2) (3579599069 <<< 626) 16, 450, 733, 1447, 2357⟩), (106,⟨rootFrom (F212*106) (3257484323 <<< 629) 16, 169, 2019, 244, 2915⟩)]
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
#print axioms exclude_212
private def F213 : Nat := 0x3cb047a0b1cb652f6652a314b86d376d1a2ba6017df4ee3e4c01b6e2381eb9c9a4854b09f2deaa50fdd970a36d328514477f3e10f3c324b2f7c1536596507d19766e3ed37535304be397eeb97472a6f33b61534c4ce5ff541105856b927f0c16bac7ab8ad9504e313934cfe1fe74786a0208b790b229007904498f1924d939be2865f73a9a7e78ccbe42d5bab0000000000000000000000000000000000000000000000000000
private def T213 : Nat := 45369
private def S213 : Nat := 213
private def exps213 : List (Nat × Nat) := [(3, 2), (71, 2)]
private def certs213 : List (Nat × Gap) := [(1,⟨rootFrom (F213*1) (4182379225 <<< 633) 16, 72, 205, 13, 37⟩), (71,⟨rootFrom (F213*71) (2202584610 <<< 637) 16, 86, 171, 85, 169⟩), (3,⟨rootFrom (F213*3) (3622046657 <<< 634) 16, 39, 83, 86, 183⟩), (213,⟨rootFrom (F213*213) (3814988452 <<< 637) 16, 158, 171, 73, 79⟩)]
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
#print axioms exclude_213
private def F214 : Nat := 0x324243ea88063d4e1e4416ea0886abd4aa54f10ac24bd53e59074ebf8e8f3d5d0cbcc27721a8b5097979da12083d4cdf48e9256058e5eb73ee3b9c5be18d4d0ee78a47c20620255d937282410ced19125b2badc5be64a85e79679ae36393b09f96f8648fc92c27689aee5b80a562505fd3bff9d99e621d418711b89a9ccd08b89f6d739afea4e54d1bacf26da7c8000000000000000000000000000000000000000000000000000
private def T214 : Nat := 45796
private def S214 : Nat := 214
private def exps214 : List (Nat × Nat) := [(2, 2), (107, 2)]
private def certs214 : List (Nat × Gap) := [(1,⟨rootFrom (F214*1) (3806064490 <<< 637) 16, 25, 201, 26, 209⟩), (107,⟨rootFrom (F214*107) (2460639826 <<< 641) 16, 76, 97, 105, 134⟩), (2,⟨rootFrom (F214*2) (2691294011 <<< 638) 16, 96, 163, 43, 73⟩), (214,⟨rootFrom (F214*214) (3479870214 <<< 641) 16, 141, 173, 119, 146⟩)]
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
#print axioms exclude_214
private def F215 : Nat := 0x29d15e59f83628b3b226755f6a67ddf78d8050133d88a8da3879e4ed56991486f7579ff1bf1ce988b87103c09a8a131b0c92828a743cc63be6df675d0b80c03592c616aed07213c7415346e8782b4e1b7f187de3bb8867411023ea87cdb30d821b832d6bcdea69a54e745a62c2c2dccf6f6c70c3142c63b0f59cb788d4cf6f891826369ba9328a794163e6832a0ee0000000000000000000000000000000000000000000000000000
private def T215 : Nat := 46225
private def S215 : Nat := 215
private def exps215 : List (Nat × Nat) := [(5, 2), (43, 2)]
private def certs215 : List (Nat × Gap) := [(1,⟨rootFrom (F215*1) (3471768061 <<< 641) 16, 85, 88, 142, 147⟩), (43,⟨rootFrom (F215*43) (2845738204 <<< 644) 16, 127, 188, 25, 37⟩), (5,⟨rootFrom (F215*5) (3881554693 <<< 642) 16, 75, 169, 79, 178⟩), (215,⟨rootFrom (F215*215) (3181632035 <<< 645) 16, 123, 199, 34, 55⟩)]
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
#print axioms exclude_215
private def F216 : Nat := 0x60e2e1471e40448b6a64dc4790b2e62e8e4c7e027a8f84f104daa11b7cd2350b767be4c7cc1de7c8ce845476a17ab880ac31e885abcbca455f0147f9da55f9f55325ace5c4426cacb3be4833811c982fd8cb5ecc8c2e27b1da63b62ff6980f42ca79cb8ae76562a7dba7ff66b88156e3fe5ac31aa56b41e214e0b7391d0253d11fc14bbb7928cb83f809aa7d00000000000000000000000000000000000000000000000
private def T216 : Nat := 4738381338321616896
private def S216 : Nat := 2176782336
private def exps216 : List (Nat × Nat) := [(2, 24), (3, 24)]
private def certs216 : List (Nat × Gap) := [(1,⟨rootFrom (F216*1) (2642232024 <<< 622) 16, 1874362030, 2028310139, 972100979, 1051943136⟩), (3,⟨rootFrom (F216*3) (2288240056 <<< 623) 16, 974622233, 1336693201, 1213957952, 1664941847⟩), (2,⟨rootFrom (F216*2) (3736680364 <<< 622) 16, 670291771, 1116499466, 1281859498, 2135182777⟩), (6,⟨rootFrom (F216*6) (3236060121 <<< 623) 16, 1222773, 313728974, 8067866, 2069986271⟩)]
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
#print axioms exclude_216
private def F217 : Nat := 0x1d5c19f4dd2042b082e19b1309852a55cb529d4082be64cf85a7ceadc6d7cbd323d26fd565faa36a6eb9262d73545f9163bc6964d2a8295193cc916e29601de59f53533e5d38c0e311445006965bddae363e24a051075113d7d4c7e0a81b8035bc6cde6dcbd3eaac166e4af5de4ba4a4e60819385423fd530644b18bf6084724795d8eef32ad6b87ba75f4c099bec4a500000000000000000000000000000000000000000000000000000
private def T217 : Nat := 47089
private def S217 : Nat := 217
private def exps217 : List (Nat × Nat) := [(7, 2), (31, 2)]
private def certs217 : List (Nat × Gap) := [(1,⟨rootFrom (F217*1) (2909016648 <<< 649) 16, 32, 163, 11, 56⟩), (31,⟨rootFrom (F217*31) (4049179806 <<< 651) 16, 25, 38, 127, 193⟩), (7,⟨rootFrom (F217*7) (3848267306 <<< 650) 16, 69, 149, 44, 95⟩), (217,⟨rootFrom (F217*217) (2678280695 <<< 653) 16, 21, 52, 82, 203⟩)]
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
#print axioms exclude_217
private def F218 : Nat := 0x18c5d860d9efd499c9a9abbb6a8ac025cb495aa368bd47fcc52c5d9d1d0c4649c360790351f5a1c8b79959f13d559730073dbde681c38cbc23c23321a715e985097741b39b6b3fc784d24e1c3cb193e79abffc1b1ad3f9f2824f04ecedfd8d8d0c1308cc31669a21fb5932fbaf67be20bb81938e1a0a7ec9c862a64456786819e3ed5e3db552fef940aa1b03a1235a9c4480000000000000000000000000000000000000000000000000000
private def T218 : Nat := 47524
private def S218 : Nat := 218
private def exps218 : List (Nat × Nat) := [(2, 2), (109, 2)]
private def certs218 : List (Nat × Gap) := [(1,⟨rootFrom (F218*1) (2672130789 <<< 653) 16, 29, 49, 103, 174⟩), (109,⟨rootFrom (F218*109) (3487233059 <<< 656) 16, 47, 161, 40, 137⟩), (2,⟨rootFrom (F218*2) (3778963602 <<< 653) 16, 17, 207, 6, 73⟩), (218,⟨rootFrom (F218*218) (2465846143 <<< 657) 16, 109, 175, 38, 61⟩)]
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
#print axioms exclude_218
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
end KihelFarey
