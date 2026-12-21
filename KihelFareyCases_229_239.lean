module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F229 : Nat := 0x49e218d41ec4985f64d6df9e907046cc96a11c66478ee3ef9a2e24e496fa4f0df746d8aa38119f3b2915ac236d3f9e8c36df706734ef2566c3c1cc25fed1667706d59e5fbcedccb61f86c04ebe76791ae17c3284ecad835dd4b14d88f48eeeed85b89cad9282316eab1a89f138efcaf06376b548aac311bb58f5b391fc279bfdb6c1532193adbe60538e0d0c00d401276b139fd4a83ac5970ad89500000000000000000000000000000000000000000000000000000000
private def T229 : Nat := 229
private def S229 : Nat := 15
private def exps229 : List (Nat × Nat) := [(229, 1)]
private def certs229 : List (Nat × Gap) := [(1,⟨rootFrom (F229*1) (2307345880 <<< 700) 16, 2, 3, 9, 13⟩), (229,⟨rootFrom (F229*229) (2182279939 <<< 704) 16, 5, 14, 4, 11⟩)]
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
#print axioms exclude_229
private def F230 : Nat := 0x5b22263352e747dbf4f34822cf273556d0a3863dde1b35afae29e40e444b5a1061a098e4c4ff77197a09b63d88e9171ebf12e67388aba9812a522082d5ae48aa6d42bcfdcd737a00dfbf58f5cd6b370b760b484eadb6728c71d69306b24f3442a228c17c973493fc619f8cce4c0b0b5594691b192dae69b21219f85815c46e95da3cf71b825f5d170d6dd9cca7f1cc331c052134502f706b3360000000000000000000000000000000000000000000000000000000
private def T230 : Nat := 2798410000
private def S230 : Nat := 52900
private def exps230 : List (Nat × Nat) := [(2, 4), (5, 4), (23, 4)]
private def certs230 : List (Nat × Gap) := [(1,⟨rootFrom (F230*1) (2562587210 <<< 692) 16, 2318, 26985, 2265, 26368⟩), (23,⟨rootFrom (F230*23) (3072434131 <<< 694) 16, 10147, 14822, 33191, 48483⟩), (5,⟨rootFrom (F230*5) (2865059600 <<< 693) 16, 1671, 3722, 22730, 50629⟩), (115,⟨rootFrom (F230*115) (3435085787 <<< 695) 16, 19159, 36926, 19916, 38385⟩), (2,⟨rootFrom (F230*2) (3624045588 <<< 692) 16, 3677, 7588, 22172, 45755⟩), (46,⟨rootFrom (F230*46) (2172539009 <<< 695) 16, 1325, 4371, 15281, 50410⟩), (10,⟨rootFrom (F230*10) (4051806144 <<< 693) 16, 9278, 46909, 1305, 6598⟩), (230,⟨rootFrom (F230*230) (2428972454 <<< 696) 16, 244, 1185, 10729, 52106⟩)]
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
#print axioms exclude_230
private def F231 : Nat := 0x50d1a41aa16ebec1554cc403cedbde815761d5c2cae09bca4756480319a13ab9d7cb3ad4b3c678fd757cd0cbac695b7cff4b0a09526fb4c09b01439cd5fe8b0cbf76a4a25b7b39419daba893845f5fd10eddcb05d6e6981eded99017ce4db7cf9df0c1d48a79f5ec346cfe2422a9a0d8dcb479e6f3e6451fc825b665e4a9ef50d1dcf1a01f3350758b11a1058d48c41084bb0b17e1e28485af9a00000000000000000000000000000000000000000000000000000000
private def T231 : Nat := 2847396321
private def S231 : Nat := 53361
private def exps231 : List (Nat × Nat) := [(3, 4), (7, 4), (11, 4)]
private def certs231 : List (Nat × Gap) := [(1,⟨rootFrom (F231*1) (2413216988 <<< 696) 16, 45485, 53277, 718, 841⟩), (11,⟨rootFrom (F231*11) (4001867643 <<< 697) 16, 3188, 39393, 2173, 26851⟩), (7,⟨rootFrom (F231*7) (3192386004 <<< 697) 16, 30656, 49671, 7479, 12118⟩), (77,⟨rootFrom (F231*77) (2646986641 <<< 699) 16, 3439, 6027, 29379, 51488⟩), (3,⟨rootFrom (F231*3) (4179814432 <<< 696) 16, 4388, 8885, 23349, 47278⟩), (33,⟨rootFrom (F231*33) (3465719041 <<< 698) 16, 10517, 12196, 35848, 41571⟩), (21,⟨rootFrom (F231*21) (2764687379 <<< 698) 16, 24657, 47624, 17114, 33055⟩), (231,⟨rootFrom (F231*231) (2292357674 <<< 700) 16, 181, 38447, 251, 53316⟩)]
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
#print axioms exclude_231
private def F232 : Nat := 0x47fccbb236ee4f441ecd88243a460e2df595519f16ccb05f001ae60d0102be3cfec1414891dd5266fb3633e8f287e2aa24ff638b321dc2de44a2b1671461abfea3ae956c68afe8579552c468bc775cb6e1fc1d08b89fb4360c01d484e85057801438942fa3ba19b0b775e9cd8b08ff8734df6e4156457517c1d5216eed34e9555d041d1a5eb786d48ad76ca01d7ae040589cd5610de8c52b556f7fc9000000000000000000000000000000000000000000000000000000
private def T232 : Nat := 2897022976
private def S232 : Nat := 53824
private def exps232 : List (Nat × Nat) := [(2, 12), (29, 4)]
private def certs232 : List (Nat × Gap) := [(1,⟨rootFrom (F232*1) (2277552379 <<< 700) 16, 27204, 47981, 11729, 20687⟩), (29,⟨rootFrom (F232*29) (3066248729 <<< 702) 16, 4668, 24305, 8117, 42263⟩), (2,⟨rootFrom (F232*2) (3220945463 <<< 700) 16, 27218, 41141, 21367, 32297⟩), (58,⟨rootFrom (F232*58) (2168165269 <<< 703) 16, 29881, 35126, 27568, 32407⟩)]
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
#print axioms exclude_232
private def F233 : Nat := 0x308e833131125fbc3aaf2a4a3024b682d6f2281860ede03fcf4b14bfe1d856bbb645d061f41fcf0bb5869e34fa9dc146fc0139c7c0f5902be27f956d4f70d6d66bcdd39ab9efb585da08fe3a45ae1abbfd3789013cc09c8b13dab8c6072f479a349baf0faf75a841b94a3f3c77edd97415dd4c5f5f020d006e9aab9b716cc85a57c3f525a446f6886357d93d72cc7c8c750946e33544dba4e8025b8b5ed19000000000000000000000000000000000000000000000000000000000
private def T233 : Nat := 233
private def S233 : Nat := 15
private def exps233 : List (Nat × Nat) := [(233, 1)]
private def certs233 : List (Nat × Gap) := [(1,⟨rootFrom (F233*1) (3741057716 <<< 715) 16, 9, 11, 5, 6⟩), (233,⟨rootFrom (F233*233) (3569047979 <<< 719) 16, 3, 8, 5, 13⟩)]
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
#print axioms exclude_233
private def F234 : Nat := 0x4542af82f0d99a5b1544289301fcd5590381134989b7cec8be259e644604a53835ba9d542b6786318632571ff65330dc1cfc4d7ab79a450a275ead8f338e1fbfd8870f078c006e18588d4329e968c42656cf86f87a49fb5408dae3ba9018614e524aa2936cc4b7ecb1dde4251060d4d8b04884b87cd512961ee94bd5239c840eb130b7cece2863fd6dacc66dbf1bec4bc4c69e743b111c2491329680000000000000000000000000000000000000000000000000000000
private def T234 : Nat := 164170508913216
private def S234 : Nat := 12812904
private def exps234 : List (Nat × Nat) := [(2, 6), (3, 12), (13, 6)]
private def certs234 : List (Nat × Gap) := [(1,⟨rootFrom (F234*1) (2233997385 <<< 700) 16, 877694, 7417457, 1029035, 8696451⟩), (13,⟨rootFrom (F234*13) (4027396060 <<< 701) 16, 4986727, 11367333, 4184474, 9538583⟩), (3,⟨rootFrom (F234*3) (3869396974 <<< 700) 16, 1613102, 11326633, 960821, 6746546⟩), (39,⟨rootFrom (F234*39) (3487827299 <<< 702) 16, 1073300, 4638041, 1946261, 8410359⟩), (2,⟨rootFrom (F234*2) (3159349400 <<< 700) 16, 2624507, 4927173, 4515371, 8477026⟩), (26,⟨rootFrom (F234*26) (2847799065 <<< 702) 16, 1061006, 1097959, 11862089, 12275225⟩), (6,⟨rootFrom (F234*6) (2736076840 <<< 701) 16, 6155147, 9767927, 4657338, 7390975⟩), (78,⟨rootFrom (F234*78) (2466266335 <<< 703) 16, 4194825, 7903207, 3672493, 6919114⟩)]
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
#print axioms exclude_234
private def F235 : Nat := 0x2c0190af3a7911ac855ad13ee51cc758e029e12797814047b8144644cf6db4efd286e1383aa20948ddf81aaa588ac435f51ea02fc3f0863586746496d1bd932e27f2a17bf1ec7ca387615bd95b14f2041fe51000e43de9ec7193a0cd4615f8e22decb81c443751f5e9ce5c7577240b4757a9854ab0463dd7c0d59f37e58fa27a85e3a94313646e86c151720c058791cba6c40efe3d000c21d5b450bc420b0be000000000000000000000000000000000000000000000000000000000
private def T235 : Nat := 55225
private def S235 : Nat := 235
private def exps235 : List (Nat × Nat) := [(5, 2), (47, 2)]
private def certs235 : List (Nat × Gap) := [(1,⟨rootFrom (F235*1) (3561446165 <<< 719) 16, 142, 179, 119, 150⟩), (47,⟨rootFrom (F235*47) (3052005598 <<< 722) 16, 39, 148, 34, 129⟩), (5,⟨rootFrom (F235*5) (3981817861 <<< 720) 16, 46, 51, 175, 194⟩), (235,⟨rootFrom (F235*235) (3412245992 <<< 723) 16, 61, 212, 40, 139⟩)]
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
#print axioms exclude_235
private def F236 : Nat := 0x2ba24beac95819b13513cd8958062a2ccd9c5315804db41f1b0cc91cd65ee968d93c6d4762c4e50858ee034f98ff5edfd7d287f37f89dc96d66bb6dc03fd190e31749518af9dad47e4330220b4b30b6b474859fc1a9246b0caafd680866157790ce4901293c81dc88f0cbfd503b02061be2b5ae97b7f4df7c7f35d6f6bf65239e1d570cc54bb38bbbbbd58a2656fd4f3be145aa21046be7152cc7162b5a9aa7e00000000000000000000000000000000000000000000000000000000
private def T236 : Nat := 13144256
private def S236 : Nat := 3625
private def exps236 : List (Nat × Nat) := [(2, 6), (59, 3)]
private def certs236 : List (Nat × Gap) := [(1,⟨rootFrom (F236*1) (3546355291 <<< 719) 16, 343, 720, 1483, 3113⟩), (59,⟨rootFrom (F236*59) (3405008983 <<< 722) 16, 1285, 2808, 1312, 2867⟩), (2,⟨rootFrom (F236*2) (2507651875 <<< 720) 16, 2141, 3548, 1088, 1803⟩), (118,⟨rootFrom (F236*118) (2407704942 <<< 723) 16, 754, 3527, 543, 2540⟩)]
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
#print axioms exclude_236
private def F237 : Nat := 0x24ed0f79e667e27162be5c60f6784370b70d6144e3881aa1ea18570f62dee7b6f82b400b67fed59dbacfa45d7f3a9e42b971288245bf438cc4611920fa9ec59963d223cef2f051db28b3730ace7d5ae7b731c62b079f1c8e237164fff10bea43d038d268c039aea183aed1e81cb4db6ba968efd70566a794f882179a9a9188edde2603d835b7d1c043dba18c23b8f36b06d34fbbcbfdcf28bd503e4e04d8dd4e688000000000000000000000000000000000000000000000000000000000
private def T237 : Nat := 56169
private def S237 : Nat := 237
private def exps237 : List (Nat × Nat) := [(3, 2), (79, 2)]
private def certs237 : List (Nat × Gap) := [(1,⟨rootFrom (F237*1) (3262391743 <<< 727) 16, 40, 203, 27, 137⟩), (79,⟨rootFrom (F237*79) (3624596510 <<< 730) 16, 49, 51, 221, 230⟩), (3,⟨rootFrom (F237*3) (2825314127 <<< 728) 16, 95, 129, 109, 148⟩), (237,⟨rootFrom (F237*237) (3138992656 <<< 731) 16, 236, 237, 1, 1⟩)]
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
#print axioms exclude_237
private def F238 : Nat := 0x2762bb60d7980c105725a91a45fe6c6c5bc7b81675140fffab9697aab3da35bb1e56abd8bed234532211755bea2f03b2b1261e6ce79431b349cd1079264afab85159c105c490d84542b8ac25dc9932b680296fe6e8cf743e1d10bd76550295b0f260146bf6c42ea8739fcccb6f4c8c62c5fa9803c52cb4bad59dbcef94813d26e43071483cea0a07c4566baef5bc62d5ed1925c1c3287e20339454fbf54725d9f000000000000000000000000000000000000000000000000000000000
private def T238 : Nat := 3208542736
private def S238 : Nat := 56644
private def exps238 : List (Nat × Nat) := [(2, 4), (7, 4), (17, 4)]
private def certs238 : List (Nat × Gap) := [(1,⟨rootFrom (F238*1) (3369294728 <<< 723) 16, 1289, 8090, 8918, 55971⟩), (17,⟨rootFrom (F238*17) (3472989512 <<< 725) 16, 13798, 25499, 20141, 37221⟩), (7,⟨rootFrom (F238*7) (2228578986 <<< 725) 16, 2161, 11265, 9297, 48464⟩), (119,⟨rootFrom (F238*119) (2297166639 <<< 727) 16, 6931, 28445, 9142, 37519⟩), (2,⟨rootFrom (F238*2) (2382451150 <<< 724) 16, 28281, 38350, 15139, 20529⟩), (34,⟨rootFrom (F238*34) (2455774435 <<< 726) 16, 23441, 28624, 43291, 52863⟩), (14,⟨rootFrom (F238*14) (3151686627 <<< 725) 16, 106, 3583, 1595, 53914⟩), (238,⟨rootFrom (F238*238) (3248684215 <<< 727) 16, 8285, 39674, 9184, 43979⟩)]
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
#print axioms exclude_238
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
end KihelFarey
