module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F289 : Nat := 0x6cd3bba4454f18294d5b3fe484e218c035429a5cc0b15ef44c70459e96835379fa0a640e5366172223b038ee29ed47c28cffcc2512e362d1d003a3c223589ca871fc4532b12e6d05333d9950f5444d6092ab391d785ef8a5cf573445f20d63381e53f9d37b9f16d28f726d451f9596845fe4d44e56ed297a4e263dee3b16bb62a02eff83d776263fd8b4d6ebba0af9c348d688a625acf8dd38276d228676fe05e0d43a4b43a38751cd73ef3c46d56df8e541012fa9c5946c2c4456fc61032ca5ca5a252ebe6a1b75623e8862dba40400000000000000000000000000000000000000000000000000000000000000000000000
private def T289 : Nat := 4913
private def S289 : Nat := 70
private def exps289 : List (Nat × Nat) := [(17, 3)]
private def certs289 : List (Nat × Gap) := [(1,⟨rootFrom (F289*1) (2800324569 <<< 938) 16, 37, 54, 24, 35⟩), (17,⟨rootFrom (F289*17) (2886508496 <<< 940) 16, 35, 38, 47, 51⟩)]
private theorem check289 : (certs289.all fun (r,w) => w.check (F289*r) S289) = true := by decide +kernel
private theorem sBound289 : T289 < (S289+1)^2 := by decide +kernel
private theorem matches289 : (certs289.map Prod.fst) = cores (exps289.map Prod.fst) := by decide +kernel
private theorem T_eq_289 : divProd 289 = T289 := by decide +kernel
private theorem fact_289_checked : F289*T289 = factorial 289 := by
  change F289*T289 = factFrom 1 0 (200+89)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_289 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 289) : factorial 289/Q+1 ≠ y^2 := by
  rw [T_eq_289] at hd
  exact exclude exps289 certs289 fact_289_checked (by decide +kernel) (by decide +kernel)
    sBound289 matches289 check289 hQ hd
#print axioms exclude_289
private def F290 : Nat := 0x59cb63e4a2983cedaa698c11b3627cc07a59a4b1dbfe419bc3d4e4f4893eba09d41c5c1da0d1a82de68147ab71c3331682a709ce7e906dd62608541868d223560e7591f1ef95bdbdfce9b1f16920e4199adea23b50209118d9b175911f1d4f2dc0d38fb5b904f953720253775880cde9f458a3fac97b8547d4c403a5180d9b1bc2a5800544073dfb495fde6b6284799d7bff7a23616bfb1ba7c146640ab494d65a1b4b41bcca689125235e7c6a58b64c4d7e4fdeaec41fc236fcf84cf2fb18568068c40936e981d0fa7bcecbfc080000000000000000000000000000000000000000000000000000000000000000000000
private def T290 : Nat := 7072810000
private def S290 : Nat := 84100
private def exps290 : List (Nat × Nat) := [(2, 4), (5, 4), (29, 4)]
private def certs290 : List (Nat × Gap) := [(1,⟨rootFrom (F290*1) (2543693206 <<< 932) 16, 14721, 52558, 20164, 71991⟩), (29,⟨rootFrom (F290*29) (3424551783 <<< 934) 16, 2107, 2658, 64774, 81713⟩), (5,⟨rootFrom (F290*5) (2843935461 <<< 933) 16, 33811, 83429, 1185, 2924⟩), (145,⟨rootFrom (F290*145) (3828765290 <<< 935) 16, 44316, 78661, 11089, 19683⟩), (2,⟨rootFrom (F290*2) (3597325430 <<< 932) 16, 40861, 65412, 46325, 74159⟩), (58,⟨rootFrom (F290*58) (2421523788 <<< 935) 16, 25097, 76075, 2785, 8442⟩), (10,⟨rootFrom (F290*10) (4021932099 <<< 933) 16, 1640, 4049, 33009, 81496⟩), (290,⟨rootFrom (F290*290) (2707345900 <<< 936) 16, 7673, 70277, 6434, 58929⟩)]
private theorem check290 : (certs290.all fun (r,w) => w.check (F290*r) S290) = true := by decide +kernel
private theorem sBound290 : T290 < (S290+1)^2 := by decide +kernel
private theorem matches290 : (certs290.map Prod.fst) = cores (exps290.map Prod.fst) := by decide +kernel
private theorem T_eq_290 : divProd 290 = T290 := by decide +kernel
private theorem fact_290_checked : F290*T290 = factorial 290 := by
  change F290*T290 = factFrom 1 0 (200+90)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_290 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 290) : factorial 290/Q+1 ≠ y^2 := by
  rw [T_eq_290] at hd
  exact exclude exps290 certs290 fact_290_checked (by decide +kernel) (by decide +kernel)
    sBound290 matches290 check290 hQ hd
#print axioms exclude_290
private def F291 : Nat := 0x8215e1bbc7b3a909e71fc62c0b5d62775be5d254b5e0db72bdac9d29feb4310fff5ca3510ea3391ca3b109f476ac39cf8a5476e8aa23e15ac8e00a97fe671adb8f94d3ec52543e8ada95e323e3c843e39bad3a41930eef78e3df56858e3402acd3e43a4e3f8b54ff9ac9db923499ff483fc4bb3ca246e86ad1a5717798eecc96fd26df77cb6bb2fec100d5c3b52a815fb96078d289885efea46676f383fd6a0812001709710565eb531078539e273bd21c9702bce7cb3b0a2a12eaf9ddf7d289ef106797503897cbb163b281395635e5800000000000000000000000000000000000000000000000000000000000000000000000
private def T291 : Nat := 84681
private def S291 : Nat := 291
private def exps291 : List (Nat × Nat) := [(3, 2), (97, 2)]
private def certs291 : List (Nat × Gap) := [(1,⟨rootFrom (F291*1) (3061641128 <<< 944) 16, 107, 248, 85, 197⟩), (97,⟨rootFrom (F291*97) (3769208514 <<< 947) 16, 13, 162, 11, 137⟩), (3,⟨rootFrom (F291*3) (2651458995 <<< 945) 16, 123, 133, 160, 173⟩), (291,⟨rootFrom (F291*291) (3264230325 <<< 948) 16, 156, 253, 37, 60⟩)]
private theorem check291 : (certs291.all fun (r,w) => w.check (F291*r) S291) = true := by decide +kernel
private theorem sBound291 : T291 < (S291+1)^2 := by decide +kernel
private theorem matches291 : (certs291.map Prod.fst) = cores (exps291.map Prod.fst) := by decide +kernel
private theorem T_eq_291 : divProd 291 = T291 := by decide +kernel
private theorem fact_291_checked : F291*T291 = factorial 291 := by
  change F291*T291 = factFrom 1 0 (200+91)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_291 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 291) : factorial 291/Q+1 ≠ y^2 := by
  rw [T_eq_291] at hd
  exact exclude exps291 certs291 fact_291_checked (by decide +kernel) (by decide +kernel)
    sBound291 matches291 check291 hQ hd
#print axioms exclude_291
private def F292 : Nat := 0x81322d6137f527b320aece65d7271873cf855584fe31cb33215c8542454fe5a76e24ecbe97e87a6c7ac8b29434c7cb27617c13de345caff3acf75256f2cfef882edde84bbac4784d523a31d9efff3b0ac61edd8ab4300365f94d0de47f87dc7a50de91a3659541d5cdebe98a95dcfac0e1eba9f8bbc4de26aa6fa3e455ed30bd49d6af687d1dc5e899f78968f5b9cb5d391d79327f2ec2f6817fab497de259909274285d961b2660d7dc9ab76c70fcd0590691d3101644a31bb158ec08e3b228b9fb8f86162ab4ff928ba2b6a1689977980000000000000000000000000000000000000000000000000000000000000000000000
private def T292 : Nat := 24897088
private def S292 : Nat := 4989
private def exps292 : List (Nat × Nat) := [(2, 6), (73, 3)]
private def certs292 : List (Nat × Gap) := [(1,⟨rootFrom (F292*1) (3051156056 <<< 944) 16, 3938, 4173, 4491, 4759⟩), (73,⟨rootFrom (F292*73) (3258636096 <<< 947) 16, 1209, 2224, 1639, 3015⟩), (2,⟨rootFrom (F292*2) (2157493138 <<< 945) 16, 1442, 2335, 1857, 3007⟩), (146,⟨rootFrom (F292*146) (2304203681 <<< 948) 16, 2888, 3555, 3715, 4573⟩)]
private theorem check292 : (certs292.all fun (r,w) => w.check (F292*r) S292) = true := by decide +kernel
private theorem sBound292 : T292 < (S292+1)^2 := by decide +kernel
private theorem matches292 : (certs292.map Prod.fst) = cores (exps292.map Prod.fst) := by decide +kernel
private theorem T_eq_292 : divProd 292 = T292 := by decide +kernel
private theorem fact_292_checked : F292*T292 = factorial 292 := by
  change F292*T292 = factFrom 1 0 (200+92)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_292 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 292) : factorial 292/Q+1 ≠ y^2 := by
  rw [T_eq_292] at hd
  exact exclude exps292 certs292 fact_292_checked (by decide +kernel) (by decide +kernel)
    sBound292 matches292 check292 hQ hd
#print axioms exclude_292
private def F293 : Nat := 0xbfb97c903e888605263ef0c9e89fa41d3263cb480f31581db520babff778201b2de77b3419514e16b5d88f6407f04275c57e1f42d61fd0db01fc7858882dbb23cd9eadfe4b9d994fac475ca4fc92f7b7cdc0633f1ac3a537068c8d1f0791d75b22bcbdcb649a15f5fe68b82ef8c3713c167316d8ddf356b40c9a128c33546fbd52907f06f4f59c069c65f351ba71126e2c27413003f51e71cbedfba99c37936e1719b0bbdb6673bca42dbf37b5048ee7d630cc0c20e62fa4b5b336e7ab74178d4878b3fd592aa9dfa8d247fb79b8878815d876000000000000000000000000000000000000000000000000000000000000000000000000
private def T293 : Nat := 293
private def S293 : Nat := 17
private def exps293 : List (Nat × Nat) := [(293, 1)]
private def certs293 : List (Nat × Gap) := [(1,⟨rootFrom (F293*1) (3716881797 <<< 956) 16, 8, 17, 1, 2⟩), (293,⟨rootFrom (F293*293) (3976423004 <<< 960) 16, 1, 4, 4, 15⟩)]
private theorem check293 : (certs293.all fun (r,w) => w.check (F293*r) S293) = true := by decide +kernel
private theorem sBound293 : T293 < (S293+1)^2 := by decide +kernel
private theorem matches293 : (certs293.map Prod.fst) = cores (exps293.map Prod.fst) := by decide +kernel
private theorem T_eq_293 : divProd 293 = T293 := by decide +kernel
private theorem fact_293_checked : F293*T293 = factorial 293 := by
  change F293*T293 = factFrom 1 0 (200+93)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_293 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 293) : factorial 293/Q+1 ≠ y^2 := by
  rw [T_eq_293] at hd
  exact exclude exps293 certs293 fact_293_checked (by decide +kernel) (by decide +kernel)
    sBound293 matches293 check293 hQ hd
#print axioms exclude_293
private def F294 : Nat := 0x6dd78fa3c8e92822a6ddc4a53d7e5cf8e9442db6052c8fe9778a27fd715f44cf89339353f2fd155c8fdaf5f1b8ffbb6457e2f16899c23e2fddd220c5a7c6876f7720798b169cf279afecb2379075e79d100dd57458f0793d0cd3587c438cbc116ed2f051f8ca4c29cf9dc3348f791a08c888f9c316e6af1d8c2987d098b6df5a566d399bba0bf52c022e4468f3174f0743b9d71e92f906013878c07c05569d85aea9072a8944003eb8c08ec41821be3486008b0272fce673f9cc2e72b070205259ab9e5f6fcfff9b1412f7b3abecbed00000000000000000000000000000000000000000000000000000000000000000000000
private def T294 : Nat := 645779095649856
private def S294 : Nat := 25412184
private def exps294 : List (Nat × Nat) := [(2, 6), (3, 6), (7, 12)]
private def certs294 : List (Nat × Gap) := [(1,⟨rootFrom (F294*1) (2813352592 <<< 940) 16, 1419403, 1633544, 20685127, 23805829⟩), (7,⟨rootFrom (F294*7) (3721715654 <<< 941) 16, 5556586, 9514221, 9693843, 16598207⟩), (3,⟨rootFrom (F294*3) (2436434814 <<< 941) 16, 6478198, 24637465, 269109, 1023458⟩), (21,⟨rootFrom (F294*21) (3223100302 <<< 942) 16, 10899442, 24209689, 5322699, 11822705⟩), (2,⟨rootFrom (F294*2) (3978681391 <<< 940) 16, 3418449, 12762386, 3455915, 12902261⟩), (14,⟨rootFrom (F294*14) (2631650377 <<< 942) 16, 6847564, 25079231, 371883, 1362023⟩), (6,⟨rootFrom (F294*6) (3445639158 <<< 941) 16, 1980146, 21782585, 2172295, 23896319⟩), (42,⟨rootFrom (F294*42) (2279076080 <<< 943) 16, 7522894, 13118483, 13345399, 23271814⟩)]
private theorem check294 : (certs294.all fun (r,w) => w.check (F294*r) S294) = true := by decide +kernel
private theorem sBound294 : T294 < (S294+1)^2 := by decide +kernel
private theorem matches294 : (certs294.map Prod.fst) = cores (exps294.map Prod.fst) := by decide +kernel
private theorem T_eq_294 : divProd 294 = T294 := by decide +kernel
private theorem fact_294_checked : F294*T294 = factorial 294 := by
  change F294*T294 = factFrom 1 0 (200+94)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_294 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 294) : factorial 294/Q+1 ≠ y^2 := by
  rw [T_eq_294] at hd
  exact exclude exps294 certs294 fact_294_checked (by decide +kernel) (by decide +kernel)
    sBound294 matches294 check294 hQ hd
#print axioms exclude_294
private def F295 : Nat := 0xdab0ded60622ae82cbb324759a34168a100f6e24fe9e26214a1172bd119adf40a1160d91ce6ca01db6f9b2952503afb67c3f1f552385c4cd02f348370b8c9fc96a4da46b160c34c0acfa523274e625b81df3a84f8d9d08cc661efa459570efe3e49ea69e42149cc74fd372cb53d8e946cf70093a0a74d35db65fd30710d058b40d7e14b0ba84b5f36440e66e3bd149a0421b1f22cd847bc01489bd8f9a0c00be18bc6374c2c10b91678e302740387952fafeabacfe64ef5c88b8895897ea1857ab8696b041b700d4c05b31713d3506b07082e9cc000000000000000000000000000000000000000000000000000000000000000000000000
private def T295 : Nat := 87025
private def S295 : Nat := 295
private def exps295 : List (Nat × Nat) := [(5, 2), (59, 2)]
private def certs295 : List (Nat × Gap) := [(1,⟨rootFrom (F295*1) (3969677583 <<< 960) 16, 219, 236, 116, 125⟩), (59,⟨rootFrom (F295*59) (3811459011 <<< 963) 16, 47, 191, 63, 256⟩), (5,⟨rootFrom (F295*5) (2219117231 <<< 962) 16, 138, 179, 101, 131⟩), (295,⟨rootFrom (F295*295) (4261340721 <<< 964) 16, 31, 154, 30, 149⟩)]
private theorem check295 : (certs295.all fun (r,w) => w.check (F295*r) S295) = true := by decide +kernel
private theorem sBound295 : T295 < (S295+1)^2 := by decide +kernel
private theorem matches295 : (certs295.map Prod.fst) = cores (exps295.map Prod.fst) := by decide +kernel
private theorem T_eq_295 : divProd 295 = T295 := by decide +kernel
private theorem fact_295_checked : F295*T295 = factorial 295 := by
  change F295*T295 = factFrom 1 0 (200+95)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_295 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 295) : factorial 295/Q+1 ≠ y^2 := by
  rw [T_eq_295] at hd
  exact exclude exps295 certs295 fact_295_checked (by decide +kernel) (by decide +kernel)
    sBound295 matches295 check295 hQ hd
#print axioms exclude_295
private def F296 : Nat := 0xbbdcbe07360810c5ddb9496ea1b87a64883ab359ad965c1d32afa3cefb68fcdbbafb75f8f61a29036cbdd455c5bca2bc7cadab92d8c99aef4417a1b13033e44f3ccc9d966b66f936eaf751895e4b6077668e2784e9dddfc68e2fdcdfc58d1849372519f2c28071dd8477d685cd98d16351237206492ee7e338cbb53dc9934ae8ff67c1978ebe4aee994bca519967b1b28023acf0edc3d4c72291931157de589e29fedc46c5ed50c5829986da9f87ab432fbfbb28a5651708838c5023e5be9863feb72cd26f8262ee43557fce82aa63258756cf3e0000000000000000000000000000000000000000000000000000000000000000000000
private def T296 : Nat := 7676563456
private def S296 : Nat := 87616
private def exps296 : List (Nat × Nat) := [(2, 12), (37, 4)]
private def certs296 : List (Nat × Gap) := [(1,⟨rootFrom (F296*1) (3679253120 <<< 956) 16, 34671, 83665, 2227, 5374⟩), (37,⟨rootFrom (F296*37) (2797502877 <<< 959) 16, 13385, 43172, 24778, 79919⟩), (2,⟨rootFrom (F296*2) (2601624831 <<< 957) 16, 32917, 51268, 27125, 42247⟩), (74,⟨rootFrom (F296*74) (3956266510 <<< 959) 16, 52053, 65879, 19694, 24925⟩)]
private theorem check296 : (certs296.all fun (r,w) => w.check (F296*r) S296) = true := by decide +kernel
private theorem sBound296 : T296 < (S296+1)^2 := by decide +kernel
private theorem matches296 : (certs296.map Prod.fst) = cores (exps296.map Prod.fst) := by decide +kernel
private theorem T_eq_296 : divProd 296 = T296 := by decide +kernel
private theorem fact_296_checked : F296*T296 = factorial 296 := by
  change F296*T296 = factFrom 1 0 (200+96)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_296 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 296) : factorial 296/Q+1 ≠ y^2 := by
  rw [T_eq_296] at hd
  exact exclude exps296 certs296 fact_296_checked (by decide +kernel) (by decide +kernel)
    sBound296 matches296 check296 hQ hd
#print axioms exclude_296
private def F297 : Nat := 0xd7076ee27c58c2c522c123d5ca98138e549fc434bfcc48175e4c31c37d17626568d1bac7b5d4f140ff716bc0d0e31a90286b2cb9b356d240f69a78d6fd6c3cedab77c3f443395e6571f3412c63ad588b0fe80502725e200f99e923cc14ceb432a1882433253a42d8d775fc9b8f3e32fb550cde879d35314be26ee7cdc75efe0da9ff4d1c8d264c3e38729f78cf36ea71c6eac33dbd5007019c373f63af11b40df69089e39649f017be13954494a31ba06e5ae2c763d8eeabffed8e1f86088493b4cc0eba7dec42d6f221cbf12f0865bc89c184e0000000000000000000000000000000000000000000000000000000000000000000000000
private def T297 : Nat := 7780827681
private def S297 : Nat := 88209
private def exps297 : List (Nat × Nat) := [(3, 12), (11, 4)]
private def certs297 : List (Nat × Gap) := [(1,⟨rootFrom (F297*1) (3936302194 <<< 960) 16, 36667, 53631, 45730, 66887⟩), (11,⟨rootFrom (F297*11) (3263809360 <<< 962) 16, 11517, 46708, 19201, 77871⟩), (3,⟨rootFrom (F297*3) (3408937697 <<< 961) 16, 46795, 61412, 41343, 54257⟩), (33,⟨rootFrom (F297*33) (2826541819 <<< 963) 16, 1791, 26908, 4540, 68209⟩)]
private theorem check297 : (certs297.all fun (r,w) => w.check (F297*r) S297) = true := by decide +kernel
private theorem sBound297 : T297 < (S297+1)^2 := by decide +kernel
private theorem matches297 : (certs297.map Prod.fst) = cores (exps297.map Prod.fst) := by decide +kernel
private theorem T_eq_297 : divProd 297 = T297 := by decide +kernel
private theorem fact_297_checked : F297*T297 = factorial 297 := by
  change F297*T297 = factFrom 1 0 (200+97)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_297 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 297) : factorial 297/Q+1 ≠ y^2 := by
  rw [T_eq_297] at hd
  exact exclude exps297 certs297 fact_297_checked (by decide +kernel) (by decide +kernel)
    sBound297 matches297 check297 hQ hd
#print axioms exclude_297
private def F298 : Nat := 0x14ea5981fec2599d6aea3f14a31c67785e1d6cbf88949756ad132024e008e9762a30b0ccfba427d968d667e43c356810368dfe96413e1e37074e7b4aea2c59a4a4be99c5b609edb272b8a5877a634b5039a14fd0c2aaeb1d2086deac2886d39c4ee4489ed6e93f4b2ccd2c483cb399be7e50c89013e60ad897ead3d7b48e3370246a94c7791ef554d4face943df8cf646a73bbf7d8bf73eb74a016ceeb822aeddd3b156ae89eaf758fd075b9fe790f413b89f647ff514111e4635dbe0075304b46c8ddcb4e692f116c924ad2d07591e06b444d639b2e2b0000000000000000000000000000000000000000000000000000000000000000000000000
private def T298 : Nat := 88804
private def S298 : Nat := 298
private def exps298 : List (Nat × Nat) := [(2, 2), (149, 2)]
private def certs298 : List (Nat × Gap) := [(1,⟨rootFrom (F298*1) (2455292602 <<< 973) 16, 277, 287, 194, 201⟩), (149,⟨rootFrom (F298*149) (3746333213 <<< 976) 16, 2, 17, 35, 297⟩), (2,⟨rootFrom (F298*2) (3472308098 <<< 973) 16, 91, 107, 165, 194⟩), (298,⟨rootFrom (F298*298) (2649057619 <<< 977) 16, 119, 184, 130, 201⟩)]
private theorem check298 : (certs298.all fun (r,w) => w.check (F298*r) S298) = true := by decide +kernel
private theorem sBound298 : T298 < (S298+1)^2 := by decide +kernel
private theorem matches298 : (certs298.map Prod.fst) = cores (exps298.map Prod.fst) := by decide +kernel
private theorem T_eq_298 : divProd 298 = T298 := by decide +kernel
private theorem fact_298_checked : F298*T298 = factorial 298 := by
  change F298*T298 = factFrom 1 0 (200+98)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_298 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 298) : factorial 298/Q+1 ≠ y^2 := by
  rw [T_eq_298] at hd
  exact exclude exps298 certs298 fact_298_checked (by decide +kernel) (by decide +kernel)
    sBound298 matches298 check298 hQ hd
#print axioms exclude_298
theorem band_289_299 {n Q y : Nat} (lo : 289 ≤ n) (hi : n < 299) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn289 : n=289
  · subst n; exact exclude_289 hQ hd
  by_cases hn290 : n=290
  · subst n; exact exclude_290 hQ hd
  by_cases hn291 : n=291
  · subst n; exact exclude_291 hQ hd
  by_cases hn292 : n=292
  · subst n; exact exclude_292 hQ hd
  by_cases hn293 : n=293
  · subst n; exact exclude_293 hQ hd
  by_cases hn294 : n=294
  · subst n; exact exclude_294 hQ hd
  by_cases hn295 : n=295
  · subst n; exact exclude_295 hQ hd
  by_cases hn296 : n=296
  · subst n; exact exclude_296 hQ hd
  by_cases hn297 : n=297
  · subst n; exact exclude_297 hQ hd
  by_cases hn298 : n=298
  · subst n; exact exclude_298 hQ hd
  omega
end KihelFarey
