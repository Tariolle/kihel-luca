module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F519 : Nat := 0x1272e4d7aa936bbfd778f35eb2d5a3b05e2b7587dee1a3a387a1dc1debbd0a4cfce54d52ba06a03eb9f697de289f29add0b4a4c41a13831e5dea18c6467fab5fab2c6d043e0bb825334fc1e34d88f43e27fddcc0a90da4cc0d82dee0751af35b60bd83f3deccbb4fa913e3cddc3360ca3e66a0a1bfcc5859e69ffa51ef6f31435b776acc8fc981b9384eac9ac1de4c3bebc42833cc849caecb3bb2922ddd6275629b3b0a33d054bd56ca2ef1441ba6067c3bf2fdf7b7510c2968eedc7354a26a55886f4397b773d7dc4bfb774f515b9f43bc7fc1fbe0ecea0bc37e7ba62254c05d9222e9b2f240e69e96fafa1464ba05d3be2a4f008ac90abde465c3628f46c18d884b04df54deeb287607f1de6d2f0fc4b54b26f8751c7931265335f3487aefe00c6e19e64cbdb07cad7d0a5f3b9a7f08bd6e7172d80522c76213d145ec7abe0fbdf98fb7210c976fda1a045ba504be5480b5f156bcb541d1b156bf46bbd4b6f06ad6fd180a2ae531790ee7a151a18f91ef9c8adf259d185f2a83121f5ac42589a819eafa52c13c611dd1d227e4eca4d49d3f27e371e34f769ad7436842c98d61672b4c327f3482866c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T519 : Nat := 269361
private def S519 : Nat := 519
private def exps519 : List (Nat × Nat) := [(3, 2), (173, 2)]
private def certs519 : List (Nat × Gap) := [(1,⟨rootFrom (F519*1) (2305971774 <<< 1929) 16, 301, 352, 242, 283⟩), (173,⟨rootFrom (F519*173) (3791290403 <<< 1932) 16, 123, 338, 119, 327⟩), (3,⟨rootFrom (F519*3) (3994060273 <<< 1929) 16, 127, 446, 43, 151⟩), (519,⟨rootFrom (F519*519) (3283353803 <<< 1933) 16, 334, 451, 177, 239⟩)]
private theorem check519 : (certs519.all fun (r,w) => w.check (F519*r) S519) = true := by decide +kernel
private theorem sBound519 : T519 < (S519+1)^2 := by decide +kernel
private theorem matches519 : (certs519.map Prod.fst) = cores (exps519.map Prod.fst) := by decide +kernel
private theorem T_eq_519 : divProd 519 = T519 := by decide +kernel
private theorem fact_519_checked : F519*T519 = factorial 519 := by
  change F519*T519 = factFrom 1 0 (500+19)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_519 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 519) : factorial 519/Q+1 ≠ y^2 := by
  rw [T_eq_519] at hd
  exact exclude exps519 certs519 fact_519_checked (by decide +kernel) (by decide +kernel)
    sBound519 matches519 check519 hQ hd
#print axioms exclude_519
private def F520 : Nat := 0x880e77751492d95bc7f5dda485b59b1f0c9b05fde521325016f8cb82a6f102bbef11817dde028ac4632d5bd6bbfd2f6765bb5c4af6f7481f433d8945a57aee1833faa6fa688ae92efab809425ce37e1c3eefc4abbb40b578f1409aee1eb126d4ab10738bcc6abb26e8faf7a3a8a0f133e60166a19134eb791dc64a8ef3f56ff8e68e49bf62e480d627489291084d57e34ca095febd9e8ac94e6c64d9cfdc62fae03e1c847bb41131ae6186edd233c5236beb3a17deea2faa82f1d752eda2df5e26b9511dcc34d9ce0d91551543f9a1466343d031404a1195de3f7dd5141cfd5a28d3236b583309c74bc3202e90710a33b1a0efd695d8f84934288be108fff9054be5988e27da16e9e0d791435ca1743b907af6f1477968019c6b54f51601cc6cac90829eb771f2b4df40c579061f66749ba85ea8ffcbdd032b01084b7b8ded6bbf65a5acbf241377827b90129c7ced842fcbc0d4420461ddeff7e0a9b4bcac8ae5c7f9d052293a2dce1b9fb4604bfdd92290be11c7f32e389ac833f7941c07efee551196774c522cd7b84935e962eddc5f0ac95bc4f6873153dcf2b2e660c42feb4bede8310724000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T520 : Nat := 5345972853145600000000
private def S520 : Nat := 73116160000
private def exps520 : List (Nat × Nat) := [(2, 24), (5, 8), (13, 8)]
private def certs520 : List (Nat × Gap) := [(1,⟨rootFrom (F520*1) (3131118776 <<< 1906) 16, 14167932232, 69132481591, 2993219319, 14605425554⟩), (13,⟨rootFrom (F520*13) (2822352324 <<< 1908) 16, 4868339758, 39796447871, 8476201675, 69289066678⟩), (5,⟨rootFrom (F520*5) (3500697214 <<< 1907) 16, 29547035415, 68417971223, 6867045092, 15901063741⟩), (65,⟨rootFrom (F520*65) (3155485826 <<< 1909) 16, 38123242283, 54227666485, 26788208173, 38104367088⟩), (2,⟨rootFrom (F520*2) (2214035319 <<< 1907) 16, 3306589663, 58390253426, 2020988131, 35688132235⟩), (26,⟨rootFrom (F520*26) (3991408934 <<< 1908) 16, 64854737803, 73023879449, 23060924062, 25965691879⟩), (10,⟨rootFrom (F520*10) (2475366739 <<< 1908) 16, 32304487831, 50839947309, 38365113068, 60377998781⟩), (130,⟨rootFrom (F520*130) (2231265426 <<< 1910) 16, 4305264951, 6908658839, 41648474774, 66833309135⟩)]
private theorem check520 : (certs520.all fun (r,w) => w.check (F520*r) S520) = true := by decide +kernel
private theorem sBound520 : T520 < (S520+1)^2 := by decide +kernel
private theorem matches520 : (certs520.map Prod.fst) = cores (exps520.map Prod.fst) := by decide +kernel
private theorem T_eq_520 : divProd 520 = T520 := by decide +kernel
private theorem fact_520_checked : F520*T520 = factorial 520 := by
  change F520*T520 = factFrom 1 0 (500+20)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_520 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 520) : factorial 520/Q+1 ≠ y^2 := by
  rw [T_eq_520] at hd
  exact exclude exps520 certs520 fact_520_checked (by decide +kernel) (by decide +kernel)
    sBound520 matches520 check520 hQ hd
#print axioms exclude_520
private def F521 : Nat := 0x9a05f62b3cecd5a7f223f6b175ec805698371f820c891275c9f185e05da1a2b2cab538d4a09bf23b13e7781240eb4a2869d5e9901487e27e2c91def7fb8d866f48fa79988bf65235f4e4faa48fba4ae389dba473e6e57d0cbdbd66ed8cb3ddb9ccc0df7cf5c7e58dc3c29aa8a30ee165e34078e8c9bbede624a48ef9782463883d54935e008f6a03276ce158d48b9e8c3f46fd2f21290b4a9381623db3fcb4344528fadb158f0e6d64100ee1b39fcc5746f6651a7a6804221eea3e648154cc351c1cc8f0d74703a1b4ff9b1222ef4a42afcbdccbe33c935b3b5055402362c0b8387794659c7e3c3cd0b05ad57905060cd6e7f26f94ada4d703c4fd23f9f09d8158b59817b66c82b472b9ccb4d2432297f32e3c4b4b29555456212bc17f2b5f73135ed55d9ebba3e4aaba9c6f791cfbdf89481529920a966b6d3660053aff86a6525bef55ece4290bff065caf0dfad178b7bba95f9bdf2e8a1ff635f29f9b136791cdf855c4209f81dac14262c82cb3b81fa0a900844329c48b3fbad12b1c84c6e823387a99e127b590276ae9107e11877fafda4f0a9f6a2553a0d07a4a559d5b6d29d22e35798f73e62e3e4f24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T521 : Nat := 521
private def S521 : Nat := 22
private def exps521 : List (Nat × Nat) := [(521, 1)]
private def certs521 : List (Nat × Gap) := [(1,⟨rootFrom (F521*1) (3331448262 <<< 1942) 16, 1, 17, 1, 16⟩), (521,⟨rootFrom (F521*521) (2376303767 <<< 1947) 16, 13, 22, 3, 5⟩)]
private theorem check521 : (certs521.all fun (r,w) => w.check (F521*r) S521) = true := by decide +kernel
private theorem sBound521 : T521 < (S521+1)^2 := by decide +kernel
private theorem matches521 : (certs521.map Prod.fst) = cores (exps521.map Prod.fst) := by decide +kernel
private theorem T_eq_521 : divProd 521 = T521 := by decide +kernel
private theorem fact_521_checked : F521*T521 = factorial 521 := by
  change F521*T521 = factFrom 1 0 (500+21)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_521 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 521) : factorial 521/Q+1 ≠ y^2 := by
  rw [T_eq_521] at hd
  exact exclude exps521 certs521 fact_521_checked (by decide +kernel) (by decide +kernel)
    sBound521 matches521 check521 hQ hd
#print axioms exclude_521
private def F522 : Nat := 0x8e4850ec2bd6794b47e2ec401c0375757feff1c963121efbd4771766c1739e1e385fed2bff52563b48e1a24c85cd884c852a96bdc4db0c0e2263ff31aac26d7fba5146dac07f84108abace101bd3cd60fb845d69e9fdf7cb4d7e7c9aa2639864b111e75387b4894aa7ae792a0a86217740c0e312562eff3c328ed6abf88ae7a9d8a24a3375f3d00ff1760fffadc9bc7859ca605fa2e07617207af7bfe10521c5bd65dc659c6006773d4394101ec95418a39c33227b3d36421808c35b90cac7c8f3b8e2e703312362f493d6cdb5d144f618701f62560dce9a3d6cf2e3b7eaa8b72beb678ec7763bff4c7d450aeb0804ac38465c5ab20aab419236de64e38d29e8e477fffd961b3a5a0200dc9bf0f8c37e8dbf6b8a434ccef891e99f13e9e31fbece28fa5439123127b2c0934a63642bd88ccfa9ed5f69f053d1e37ca816762c8c01a96b2a89e43c3fb3bd5f5baebf093a83c6141514e873f2ff57a77a9ca347ccb47f3b8120c322be218ca693397c0d326f93e92cfea40466a7133255fc2b63a36acadcbbdafb209477cb1fd4cd243bb76478cc7c9755015fff3bdc4a48f81a8eaf1e8f81913ebd1dda00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T522 : Nat := 20231264034275904
private def S522 : Nat := 142236648
private def exps522 : List (Nat × Nat) := [(2, 6), (3, 12), (29, 6)]
private def certs522 : List (Nat × Gap) := [(1,⟨rootFrom (F522*1) (3201957765 <<< 1924) 16, 101588282, 125173497, 43704345, 53850952⟩), (29,⟨rootFrom (F522*29) (2155383784 <<< 1927) 16, 89713471, 110137814, 36799304, 45177105⟩), (3,⟨rootFrom (F522*3) (2772976767 <<< 1925) 16, 95087502, 130135781, 50533925, 69160212⟩), (87,⟨rootFrom (F522*87) (3733234223 <<< 1927) 16, 28756357, 87091708, 20100964, 60877923⟩), (2,⟨rootFrom (F522*2) (2264126049 <<< 1925) 16, 10148618, 29425233, 42396983, 122927191⟩), (58,⟨rootFrom (F522*58) (3048172979 <<< 1927) 16, 59881564, 65011655, 73415071, 79704586⟩), (6,⟨rootFrom (F522*6) (3921581351 <<< 1925) 16, 40375292, 130608761, 3762305, 12170562⟩), (174,⟨rootFrom (F522*174) (2639795235 <<< 1928) 16, 60952845, 61542991, 137935111, 139270600⟩)]
private theorem check522 : (certs522.all fun (r,w) => w.check (F522*r) S522) = true := by decide +kernel
private theorem sBound522 : T522 < (S522+1)^2 := by decide +kernel
private theorem matches522 : (certs522.map Prod.fst) = cores (exps522.map Prod.fst) := by decide +kernel
private theorem T_eq_522 : divProd 522 = T522 := by decide +kernel
private theorem fact_522_checked : F522*T522 = factorial 522 := by
  change F522*T522 = factFrom 1 0 (500+22)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_522 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 522) : factorial 522/Q+1 ≠ y^2 := by
  rw [T_eq_522] at hd
  exact exclude exps522 certs522 fact_522_checked (by decide +kernel) (by decide +kernel)
    sBound522 matches522 check522 hQ hd
#print axioms exclude_522
private def F523 : Nat := 0x27f2ae14fe9f1e999d38c5208e996918c59e6301693b90ac52128f049d54d73c4e7c70d780d0765b43d573b7befbae85bb9429c1fd1d2ed5d0d40ce4120bb8b72ebdebc7d94410da4bce60046ca195a2a41e3a370a09b3170d19a6d93a535a10cbaba1aeef589aa90cdf02001f3b90e47ea8f5a4036b888fa5eeb8af92c1b31b22c526b13c55f24345aa98b1dbaf5eccf8bcebd468621ed4558229908825b9a68314851110c750a24df8fcb618a820fdfe7111a0b631a89b7003e9d2edfdb3ef41d4b4bb5c1bc48081bb5ff29c14cf630c0b983a1705b2e9846221be60b581c33fb03eba7b2ecb245771cf6d1831762dd6409c5461e029edfed3a85643d820bfdf57a84c9d71c485e875f1c8817d46d1c843d4c618c45e483dcf3e32e1794a336f0d03879636837de3aa62a916f9ed111e0174b21e47543ba88d3f7737496c66b5022573098efca7e322c0cbac9896b286ea5189c2c3ca7875d26a05b79696f047945b69d19c6492cc524a1572123d14501ef9b938edd1ee208c35567666176d7d4efb8ae757623e329d8335e705ac90a45566776a5db0e622a0c87649b5d4ce298ffde9f961515d73ba2c2be372aa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T523 : Nat := 523
private def S523 : Nat := 22
private def exps523 : List (Nat × Nat) := [(523, 1)]
private def certs523 : List (Nat × Gap) := [(1,⟨rootFrom (F523*1) (3393260684 <<< 1951) 16, 5, 7, 13, 18⟩), (523,⟨rootFrom (F523*523) (2425035448 <<< 1956) 16, 7, 8, 15, 17⟩)]
private theorem check523 : (certs523.all fun (r,w) => w.check (F523*r) S523) = true := by decide +kernel
private theorem sBound523 : T523 < (S523+1)^2 := by decide +kernel
private theorem matches523 : (certs523.map Prod.fst) = cores (exps523.map Prod.fst) := by decide +kernel
private theorem T_eq_523 : divProd 523 = T523 := by decide +kernel
private theorem fact_523_checked : F523*T523 = factorial 523 := by
  change F523*T523 = factFrom 1 0 (500+23)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_523 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 523) : factorial 523/Q+1 ≠ y^2 := by
  rw [T_eq_523] at hd
  exact exclude exps523 certs523 fact_523_checked (by decide +kernel) (by decide +kernel)
    sBound523 matches523 check523 hQ hd
#print axioms exclude_523
private def F524 : Nat := 0x137ab4af955a85dfa5d382ce5010ce63b473d6b63c0e115961c40a7c4e3592871cbd263dcad7d4276e2f8b9f0252d5b81e3ebac08a75ab1a67d3c67f972ffa1eef8b492826c10443b810f975a9f8004956ef028133c7ce71a9fd155ff1b77ab2756c51c37002a11254c5b5f0b1c56b7425985da4a2005f784d736018fcd6ce58ec6be3aafda1a6ed434fae1ee7be4f31b867b27fa68e08db6acf7bc0289c3bcbd4cf18aecd1f7a46669d1f7f9806338fbca5f11d8a697492252ac473717f65003c06a2bedc229a80ddbe585895bdae164f894d13e5b189b4ebdd90ca25b302b965edc92b6b47b3be99a7e64927f2499681ec28b9aadec4dc4b63582028b8458d9473b84baac49ff936dc33d7c0c28273de518ec2f6315be79d9c1dac3d8d69cd44dfb9669e2094221dd516da68db21726ce15e3dd268723aa8340c452bb611aec70a5eba7196bd768c0606cd7040243f9a3bb07a8c68d6d8a7d78331a4cf4533183cc3f53e651ccc58f31faa07bcdfa6da3a651802570e1191d14b47f3711b47f61857737b9f0a90fc24c4637fc309fd9546543eb44e532f9c2b9ce596cae712ea183cae89256a12affad4cfc0317800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T524 : Nat := 143877824
private def S524 : Nat := 11994
private def exps524 : List (Nat × Nat) := [(2, 6), (131, 3)]
private def certs524 : List (Nat × Gap) := [(1,⟨rootFrom (F524*1) (2369500285 <<< 1947) 16, 1185, 2713, 4702, 10765⟩), (131,⟨rootFrom (F524*131) (3390021294 <<< 1950) 16, 9271, 10994, 1173, 1391⟩), (2,⟨rootFrom (F524*2) (3350979440 <<< 1947) 16, 7761, 9613, 4639, 5746⟩), (262,⟨rootFrom (F524*262) (2397107045 <<< 1951) 16, 3571, 4531, 8589, 10898⟩)]
private theorem check524 : (certs524.all fun (r,w) => w.check (F524*r) S524) = true := by decide +kernel
private theorem sBound524 : T524 < (S524+1)^2 := by decide +kernel
private theorem matches524 : (certs524.map Prod.fst) = cores (exps524.map Prod.fst) := by decide +kernel
private theorem T_eq_524 : divProd 524 = T524 := by decide +kernel
private theorem fact_524_checked : F524*T524 = factorial 524 := by
  change F524*T524 = factFrom 1 0 (500+24)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_524 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 524) : factorial 524/Q+1 ≠ y^2 := by
  rw [T_eq_524] at hd
  exact exclude exps524 certs524 fact_524_checked (by decide +kernel) (by decide +kernel)
    sBound524 matches524 check524 hQ hd
#print axioms exclude_524
private def F525 : Nat := 0x49af02aa893833e35f7daf1aa333dfd525d49c47337b7d88cc3b344d5acbaae77b5cb596f2fc1530cd86c0d44802af2a6f3bc327282393741be111e8b1e9a8b7edd1e09f0a508bba93ad179aac8042c696466d01bafadc44f60545f5adaefac10b4a67efd302a648c1c68333045aefaad53ec4d473f4d88421b1f825cb18d8af8f58956d2ef313d581b6b7ffe62ccc0ad04b3ad3fd002285afb8124f31ce3a2065350cba1cabf516f4645ab6613bb725d0aab2d129f6380959cfd4b52816aa921e382fbf658b889db1c76a71d40ec1427bba5efeec04e2dc14c65ff3df15f2883cabac08df30c7a807fb8f9615d9218cd65a3100e57f132c2b00b81835e7a5288a1adc8d7d129ff96ef9fbddf537a905bd850c29217ff4623d930fcb7586db95ae0fb96c9ad337c95215eaf9fc2ddf0862f530c2fc86db51f6171af3cf90bdb24e3071551efbb99136f1ca3daaf72b30b1d3c89ff9f683f62244614c6a83eb6b7a657c4b4f12d02335a4f3acf7d658ce0a17907ea6055c10e087ccd9f012a5c7d9df23d99fe0bcd93fcb62a3e1809bc30bd6768f542640909f376ee184a2aa1af1a2aec83a89f41f421dff20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T525 : Nat := 20938994384765625
private def S525 : Nat := 144703125
private def exps525 : List (Nat × Nat) := [(3, 6), (5, 12), (7, 6)]
private def certs525 : List (Nat × Gap) := [(1,⟨rootFrom (F525*1) (2304227727 <<< 1938) 16, 117788801, 118029893, 60489561, 60613372⟩), (7,⟨rootFrom (F525*7) (3048206765 <<< 1939) 16, 17431303, 45142484, 39767119, 102986365⟩), (5,⟨rootFrom (F525*5) (2576204917 <<< 1939) 16, 33665921, 63179856, 74656710, 140106079⟩), (35,⟨rootFrom (F525*35) (3407998768 <<< 1940) 16, 56671677, 101716168, 36040597, 64686835⟩), (3,⟨rootFrom (F525*3) (3991039496 <<< 1938) 16, 103383347, 139645870, 24223288, 32719797⟩), (21,⟨rootFrom (F525*21) (2639824495 <<< 1940) 16, 31352205, 42214303, 96396022, 129792813⟩), (15,⟨rootFrom (F525*15) (2231058903 <<< 1940) 16, 89292062, 130660831, 55113687, 80647708⟩), (105,⟨rootFrom (F525*105) (2951413509 <<< 1941) 16, 35109205, 141803803, 1068982, 4317549⟩)]
private theorem check525 : (certs525.all fun (r,w) => w.check (F525*r) S525) = true := by decide +kernel
private theorem sBound525 : T525 < (S525+1)^2 := by decide +kernel
private theorem matches525 : (certs525.map Prod.fst) = cores (exps525.map Prod.fst) := by decide +kernel
private theorem T_eq_525 : divProd 525 = T525 := by decide +kernel
private theorem fact_525_checked : F525*T525 = factorial 525 := by
  change F525*T525 = factFrom 1 0 (500+25)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_525 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 525) : factorial 525/Q+1 ≠ y^2 := by
  rw [T_eq_525] at hd
  exact exclude exps525 certs525 fact_525_checked (by decide +kernel) (by decide +kernel)
    sBound525 matches525 check525 hQ hd
#print axioms exclude_525
private def F526 : Nat := 0xa6bb9f6492e02542a7b3adb7846152e3ed814acfe288300ba2eac15375774f72c48d2986fb9f4488ec48ee9ba072bfc0a0c01744858b6ef07b9dba02c128d7257f20d7f084403e3981fed5c0062a58566df51e588900de9d684636e98021311072f547d0ad5f0174e5c97eb176634b3a3af5b2bae8b0ff2e0d90df9d651dfae9872297f406370cc1a3fe2c38be8619b3fbd7abadd70496e77c7d7098d2c1d5ca58544e6af0f50f9685ab88b49ec63389afb8addab3c1ae5282c7d6374f85261402a3e25117dbe3827ee31a52f0ac480e8c8d066fca09969ad3c256fdd1e8991235d268de976eb36e688a7c546a895eb8ec1179d04ee3165672134febac2d66a85a81d2e3e9b8dd87bf1a66059fece0f392e949555556f492291da1ee9d23707d363c6955b2536e29e70681bce95511404ac7a8ffeb30fd446b6d724d8670e5b93c8489d5e5d4035bdae2ad6f02eb0d2d34cd0e5dd5384f105b53a48c5a7a9bc907a7663e75b62276b7f2a9dd49c0bd57883428b25b0a82643f1f4e597029137813ca891f0b0bd15a1805dd83fab7de8bf7a96f3299a5e26362e3bcd1130f962455ea01be938cd339aad258fb5c2cb74c470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T526 : Nat := 276676
private def S526 : Nat := 526
private def exps526 : List (Nat × Nat) := [(2, 2), (263, 2)]
private def certs526 : List (Nat × Gap) := [(1,⟨rootFrom (F526*1) (3466175369 <<< 1960) 16, 109, 405, 116, 431⟩), (263,⟨rootFrom (F526*263) (3513244891 <<< 1964) 16, 35, 229, 59, 386⟩), (2,⟨rootFrom (F526*2) (2450956108 <<< 1961) 16, 355, 372, 188, 197⟩), (526,⟨rootFrom (F526*526) (2484239287 <<< 1965) 16, 151, 471, 42, 131⟩)]
private theorem check526 : (certs526.all fun (r,w) => w.check (F526*r) S526) = true := by decide +kernel
private theorem sBound526 : T526 < (S526+1)^2 := by decide +kernel
private theorem matches526 : (certs526.map Prod.fst) = cores (exps526.map Prod.fst) := by decide +kernel
private theorem T_eq_526 : divProd 526 = T526 := by decide +kernel
private theorem fact_526_checked : F526*T526 = factorial 526 := by
  change F526*T526 = factFrom 1 0 (500+26)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_526 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 526) : factorial 526/Q+1 ≠ y^2 := by
  rw [T_eq_526] at hd
  exact exclude exps526 certs526 fact_526_checked (by decide +kernel) (by decide +kernel)
    sBound526 matches526 check526 hQ hd
#print axioms exclude_526
private def F527 : Nat := 0x155ef16df9d35f3c2a94d706c6e43018ed500243d594e32fc8a10150c3241b66a62a52ae108af25eca02342c6cb126e2d665349f2d4b206352df748220558035c409f4779ee8d0248041a8776e4cf998c832f416da872ea0dd85f3c70459ee86488c78cc1fcafa03f48d2d13f7998cac0f95aaef0a1a6108ac3846818e0f4c6eac5a845b9f5d2d2ce4cccebad0db5000d1bd0b944e561a1d456ac35f2d9b0dea4d58637128e0bd20a2d41942feca02b5147c4912b1d87e0c501e5600c508d2a8bb1873dd018a6185d9d7e6a5968d92d1fd73cfe1e611f27b091ae63f6f7af5ac4428d4c0774b81636f88060724fb4c0bebe2ceac34f524ccce502d2ccb803931d115a58f070f252a35be1ba594db7ff35d37088020393469c5a0aecf9fddee13fcfc010d2e921c31951791dc8c4bd37d1948008a98e6757e9ec5f3302b4f663ddadf7f9ab6eed3ee7445f26f84886f97767290cec7feee6937308a44ccc96d836195bd8e626178fb5ca0af6f78da2882fb8e571004a24f0091b3a003ecfbd8753c950edce6cfdb9332f46fd1704be40eb8977374c8f462cbad563d0d8f12d5893cab246342329cfdf747d6b91834eccc357e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T527 : Nat := 277729
private def S527 : Nat := 527
private def exps527 : List (Nat × Nat) := [(17, 2), (31, 2)]
private def certs527 : List (Nat × Gap) := [(1,⟨rootFrom (F527*1) (2481881204 <<< 1965) 16, 301, 373, 347, 430⟩), (31,⟨rootFrom (F527*31) (3454632430 <<< 1967) 16, 311, 435, 153, 214⟩), (17,⟨rootFrom (F527*17) (2558264589 <<< 1967) 16, 139, 457, 73, 240⟩), (527,⟨rootFrom (F527*527) (3560953602 <<< 1969) 16, 283, 500, 30, 53⟩)]
private theorem check527 : (certs527.all fun (r,w) => w.check (F527*r) S527) = true := by decide +kernel
private theorem sBound527 : T527 < (S527+1)^2 := by decide +kernel
private theorem matches527 : (certs527.map Prod.fst) = cores (exps527.map Prod.fst) := by decide +kernel
private theorem T_eq_527 : divProd 527 = T527 := by decide +kernel
private theorem fact_527_checked : F527*T527 = factorial 527 := by
  change F527*T527 = factFrom 1 0 (500+27)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_527 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 527) : factorial 527/Q+1 ≠ y^2 := by
  rw [T_eq_527] at hd
  exact exclude exps527 certs527 fact_527_checked (by decide +kernel) (by decide +kernel)
    sBound527 matches527 check527 hQ hd
#print axioms exclude_527
private def F528 : Nat := 0x22542866068392a0a6b8246879f1822254e419809674f8337a40d063b98771cbec5bee6b45d722deff82c4c5931115e6903aef9d58de981cb0204ee6f2842395b1b93f1f3908e863deeb5c40564c40bd84dc5b0c82f5e320cc0ae99475d37a90b9214ed0cf71951944e27e7f417e8e1e08160877ff883207ca2afa6101a6ce3d23c35a153123d1b464ccf39439cf71953f07d9b2634959a4b17889442f3b0cea13abb322977cfb3e522b80e9c0773e9bfd4d3245138886a03428097d385723b6bf0e31761532ea54625db5c7c81a9361c5a7fb1817872e3acd7022c42ce760dbd04afca7ce0f44f040940248c39a651f414359b28a21cbed26805e0cf70ef0f3318c830eca772b7800bed931298e6ed728a68c5484c0301f4a28e9d0de6b9d83e64b562ed0c9662c95740c9d73998a47bf999a81a4d84427e64256b6a01496a1436b0c4c181428ef870ec0d87387c48eb10469fbc43bb06f29e24523991c9ad4efc957108745add900ab1e4f12ed0cc1227c248ce1633658a03b5836f82435e4658313f11da36b53980d8aea426d62095a4675fcde8bacbef5f60d2102d0893224366a4a43539948b1ed8d024caee40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T528 : Nat := 1683988903155628637813735424
private def S528 : Nat := 41036433850368
private def exps528 : List (Nat × Nat) := [(2, 40), (3, 10), (11, 10)]
private def certs528 : List (Nat × Gap) := [(1,⟨rootFrom (F528*1) (3145566095 <<< 1933) 16, 28155925059197, 37387224437820, 21782647910612, 28924382508187⟩), (11,⟨rootFrom (F528*11) (2608165623 <<< 1935) 16, 26088439878299, 29088304816849, 36524042326876, 40723879285377⟩), (3,⟨rootFrom (F528*3) (2724140148 <<< 1934) 16, 19214366032525, 31810936746589, 9816277376559, 16251640995290⟩), (33,⟨rootFrom (F528*33) (2258737687 <<< 1936) 16, 16019841724825, 30508915747629, 8936135926919, 17018384000714⟩), (2,⟨rootFrom (F528*2) (2224251117 <<< 1934) 16, 13045269184257, 31237531414537, 4142374481947, 9919117128434⟩), (22,⟨rootFrom (F528*22) (3688503197 <<< 1935) 16, 27120892833464, 32392761474887, 19966253224663, 23847374134220⟩), (6,⟨rootFrom (F528*6) (3852515943 <<< 1934) 16, 12583554532303, 23210243734041, 10551037438670, 19461285757523⟩), (66,⟨rootFrom (F528*66) (3194337470 <<< 1936) 16, 12295421409789, 16362895416422, 22985790841010, 30589768260871⟩)]
private theorem check528 : (certs528.all fun (r,w) => w.check (F528*r) S528) = true := by decide +kernel
private theorem sBound528 : T528 < (S528+1)^2 := by decide +kernel
private theorem matches528 : (certs528.map Prod.fst) = cores (exps528.map Prod.fst) := by decide +kernel
private theorem T_eq_528 : divProd 528 = T528 := by decide +kernel
private theorem fact_528_checked : F528*T528 = factorial 528 := by
  change F528*T528 = factFrom 1 0 (500+28)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_528 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 528) : factorial 528/Q+1 ≠ y^2 := by
  rw [T_eq_528] at hd
  exact exclude exps528 certs528 fact_528_checked (by decide +kernel) (by decide +kernel)
    sBound528 matches528 check528 hQ hd
#print axioms exclude_528
theorem band_519_529 {n Q y : Nat} (lo : 519 ≤ n) (hi : n < 529) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn519 : n=519
  · subst n; exact exclude_519 hQ hd
  by_cases hn520 : n=520
  · subst n; exact exclude_520 hQ hd
  by_cases hn521 : n=521
  · subst n; exact exclude_521 hQ hd
  by_cases hn522 : n=522
  · subst n; exact exclude_522 hQ hd
  by_cases hn523 : n=523
  · subst n; exact exclude_523 hQ hd
  by_cases hn524 : n=524
  · subst n; exact exclude_524 hQ hd
  by_cases hn525 : n=525
  · subst n; exact exclude_525 hQ hd
  by_cases hn526 : n=526
  · subst n; exact exclude_526 hQ hd
  by_cases hn527 : n=527
  · subst n; exact exclude_527 hQ hd
  by_cases hn528 : n=528
  · subst n; exact exclude_528 hQ hd
  omega
end KihelFarey
