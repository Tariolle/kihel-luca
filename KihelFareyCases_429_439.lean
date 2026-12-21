module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F429 : Nat := 0xa1a437cb080cb9260e6184fcb8095e2a7a35b2f83f033575206e1b5b287f06a4050ab05abcf9383400110f79b89af52afd02773d397f6892bc364502ced9625d87fb07d904a05354be9481930e772ed971cf8894b70f88430cb7d4102f5b10d5539ede1c71ad83780a954a3ce388fefe553a45626751938147014ad3c11db5dbc593e12860a0fcd9cf30acc323f218b8634d51ebcc925c70b2aee178dcfb6c566e0f4c734f0762c7c57e9d9e952270000f8b5596b918f8e93b4cc043c9293466b1520ebac49d42a49309a12e51c8d04c248034827d0d7e95fce45e6f1aaf91b32a419789482fba5addc5721b571b9a7a65a82a21a38bd6b070cd1e2bc4e742f3f3d091306826b518e9e9916553fc7d3f650cd874314588463d84bda260262e349526b9b9f7ac792e8e01c92a798162e9985bcd1f1ee908ee1129d05de42d79ffc6236ce20114eb3fe39a5ee6531bdf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T429 : Nat := 33871089681
private def S429 : Nat := 184041
private def exps429 : List (Nat × Nat) := [(3, 4), (11, 4), (13, 4)]
private def certs429 : List (Nat × Gap) := [(1,⟨rootFrom (F429*1) (3412842786 <<< 1520) 16, 10988, 15885, 125681, 181693⟩), (13,⟨rootFrom (F429*13) (3076294915 <<< 1522) 16, 57195, 67276, 102016, 119997⟩), (11,⟨rootFrom (F429*11) (2829779748 <<< 1522) 16, 44444, 149385, 25817, 86776⟩), (143,⟨rootFrom (F429*143) (2550728995 <<< 1524) 16, 86734, 168225, 37089, 71936⟩), (3,⟨rootFrom (F429*3) (2955608552 <<< 1521) 16, 12029, 117812, 7364, 72123⟩), (39,⟨rootFrom (F429*39) (2664149546 <<< 1523) 16, 84273, 151972, 74302, 133991⟩), (33,⟨rootFrom (F429*33) (2450661149 <<< 1523) 16, 40901, 143875, 28968, 101899⟩), (429,⟨rootFrom (F429*429) (2208996108 <<< 1525) 16, 78487, 108497, 69770, 96447⟩)]
private theorem check429 : (certs429.all fun (r,w) => w.check (F429*r) S429) = true := by decide +kernel
private theorem sBound429 : T429 < (S429+1)^2 := by decide +kernel
private theorem matches429 : (certs429.map Prod.fst) = cores (exps429.map Prod.fst) := by decide +kernel
private theorem T_eq_429 : divProd 429 = T429 := by decide +kernel
private theorem fact_429_checked : F429*T429 = factorial 429 := by
  change F429*T429 = factFrom 1 0 (400+29)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_429 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 429) : factorial 429/Q+1 ≠ y^2 := by
  rw [T_eq_429] at hd
  exact exclude exps429 certs429 fact_429_checked (by decide +kernel) (by decide +kernel)
    sBound429 matches429 check429 hQ hd
#print axioms exclude_429
private def F430 : Nat := 0x10cfd8558cf205c1ddda83a32a1fe21464e6ba513b18d4edb2fa11d9ce7d5af58eda9b94ba88849844d481d3aa24c738892292238978653bf2458c2980d0a23bcd29fb0885014c9037c7e3030c84699e25dbf86f22276f477ad5be1a388cad022bf9e684091b99587e1dd2d4e1ce6b99fac4a8e9db218b760bb6e626f80c0e1195bfbdc0111cbc5fb6a499f4070994e7463b76aa331652c8bc50c039b81708e0bb63878f4db81f7af31ca56297f3dfea66edadd9f62fe392e3a658891475a99395426bd8b4a9a705cb214050573fbada7c82d77bd335fa5587a293fa8d40ddf6c5e850c18b0dc3c2a766c87c3d64c61a9c19f8a16b2413259b3b392bdb0b1e0a90f21040f5ad271a24e918889e2bb1b6f5e66bbf87b290300fb7d81119cfd81b018d1c7ee8b21415ac5cf171132b3574c5cc8c809769f6dbd24cf29aa179bf270e47630bc322ca3e2f6049ab68e8eab2d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T430 : Nat := 34188010000
private def S430 : Nat := 184900
private def exps430 : List (Nat × Nat) := [(2, 4), (5, 4), (43, 4)]
private def certs430 : List (Nat × Gap) := [(1,⟨rootFrom (F430*1) (2201294789 <<< 1525) 16, 3461, 67542, 8669, 169177⟩), (43,⟨rootFrom (F430*43) (3608713813 <<< 1527) 16, 723, 179807, 23, 5720⟩), (5,⟨rootFrom (F430*5) (2461122394 <<< 1526) 16, 136601, 170982, 45731, 57241⟩), (215,⟨rootFrom (F430*215) (4034664699 <<< 1528) 16, 18255, 168893, 2132, 19725⟩), (2,⟨rootFrom (F430*2) (3113100946 <<< 1525) 16, 29266, 94963, 28445, 92299⟩), (86,⟨rootFrom (F430*86) (2551746009 <<< 1528) 16, 14155, 71023, 29052, 145769⟩), (10,⟨rootFrom (F430*10) (3480552667 <<< 1526) 16, 28249, 72776, 50759, 130767⟩), (430,⟨rootFrom (F430*430) (2852938769 <<< 1529) 16, 37375, 41297, 152883, 168926⟩)]
private theorem check430 : (certs430.all fun (r,w) => w.check (F430*r) S430) = true := by decide +kernel
private theorem sBound430 : T430 < (S430+1)^2 := by decide +kernel
private theorem matches430 : (certs430.map Prod.fst) = cores (exps430.map Prod.fst) := by decide +kernel
private theorem T_eq_430 : divProd 430 = T430 := by decide +kernel
private theorem fact_430_checked : F430*T430 = factorial 430 := by
  change F430*T430 = factFrom 1 0 (400+30)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_430 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 430) : factorial 430/Q+1 ≠ y^2 := by
  rw [T_eq_430] at hd
  exact exclude exps430 certs430 fact_430_checked (by decide +kernel) (by decide +kernel)
    sBound430 matches430 check430 hQ hd
#print axioms exclude_430
private def F431 : Nat := 0x85d2ad57178fccb3f3bcc165b86e43104b77cd68976fa6aafa7adea31fe0b0886e225c3a36a83462a81bfffae4814e1e839ec47a88905371e303324f28a43fed7ec04d06654bbae8003c0ae92812436069d2d4321860a70c9ebb82a96198e9369ed9268a16898136faaef4a6422f629eeba7022995f26088727aac6fdc79e887c59bc3c38386169e563433f39496a5d52ed54f69b0f4a9afa31e2ec490770d4a0b4c771839936de0aa87e452cfa3fdc9877df32b97d05fb3d74f336daea31b773abe3368d8016b19f90569fb00376b939d63e4b8ff78366d9b30b97cb99c8ba1883e5332ec80f83f6207c6a8cc70c6b23e08c796fd7058b858327a9bb038a2dcaf17141981c00a8ebe2ddac292ba24feba30a8ea443a2229bc15403cf9a1cf47a3a89ae5eb1650a4fcd8d0623d410f766c5e81420873a6d4aea5ffd708fbc19781f090f71acd18f9127f3e66ebf95005d1fc237f90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T431 : Nat := 431
private def S431 : Nat := 20
private def exps431 : List (Nat × Nat) := [(431, 1)]
private def certs431 : List (Nat × Gap) := [(1,⟨rootFrom (F431*1) (3105311634 <<< 1542) 16, 2, 3, 13, 19⟩), (431,⟨rootFrom (F431*431) (4029246551 <<< 1546) 16, 5, 14, 4, 11⟩)]
private theorem check431 : (certs431.all fun (r,w) => w.check (F431*r) S431) = true := by decide +kernel
private theorem sBound431 : T431 < (S431+1)^2 := by decide +kernel
private theorem matches431 : (certs431.map Prod.fst) = cores (exps431.map Prod.fst) := by decide +kernel
private theorem T_eq_431 : divProd 431 = T431 := by decide +kernel
private theorem fact_431_checked : F431*T431 = factorial 431 := by
  change F431*T431 = factFrom 1 0 (400+31)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_431 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 431) : factorial 431/Q+1 ≠ y^2 := by
  rw [T_eq_431] at hd
  exact exclude exps431 certs431 fact_431_checked (by decide +kernel) (by decide +kernel)
    sBound431 matches431 check431 hQ hd
#print axioms exclude_431
private def F432 : Nat := 0x207c5eea19abdcfcb1aa6f8b57df09e04fe404864e95c1ccf44b528a8d116e0e6c717c7bd9dc8bb332c2d35e7af54d4c061020b6b655a40dd61a15c063e276ead9c18c99cece970e825bc2b059b6dd5d38f094d87ddda2d182377d60e235abfab1bd65c0ac1ab0b8a28a62d852f182aea8eb46c5d72b43d5ead17a7a272e18748c6560135ad5ae32a6bc18e5ac7793160963ea57eec4c860c3c481639a31a0c753f647071966f58106503a8d13be202db999c6f3b1b36f84f99efbb32e9e4ff4fb24d9d3de3a34b70d6cc276e350004bf25920833cffd14ca747d952f9deab10815b8ea7d1220b3416470fc15cdbcb740b45c688bd7aef97212ff4baf48c37c63b792eb52eb98f0a8b562e724a731a91a10443f9a4064cced3fd9460894b4ae78e8d5709fbbcc6542edd6d810f01b54333304d40e1702cb86954e138258d9b210fe558ea77330adf9b4bddf97f17d77b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T432 : Nat := 226379693794030958489370624
private def S432 : Nat := 15045919506432
private def exps432 : List (Nat × Nat) := [(2, 40), (3, 30)]
private def certs432 : List (Nat × Gap) := [(1,⟨rootFrom (F432*1) (3059967494 <<< 1507) 16, 446368445063, 2189087341381, 2767741972826, 13573604908535⟩), (3,⟨rootFrom (F432*3) (2650009585 <<< 1508) 16, 6435221996511, 13869927634033, 1873652605885, 4038310732564⟩), (2,⟨rootFrom (F432*2) (2163723766 <<< 1508) 16, 11093907806883, 14458855078637, 1209660320897, 1576568291236⟩), (6,⟨rootFrom (F432*6) (3747679495 <<< 1508) 16, 3334543453893, 8099724439741, 3361108508992, 8164251901747⟩)]
private theorem check432 : (certs432.all fun (r,w) => w.check (F432*r) S432) = true := by decide +kernel
private theorem sBound432 : T432 < (S432+1)^2 := by decide +kernel
private theorem matches432 : (certs432.map Prod.fst) = cores (exps432.map Prod.fst) := by decide +kernel
private theorem T_eq_432 : divProd 432 = T432 := by decide +kernel
private theorem fact_432_checked : F432*T432 = factorial 432 := by
  change F432*T432 = factFrom 1 0 (400+32)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_432 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 432) : factorial 432/Q+1 ≠ y^2 := by
  rw [T_eq_432] at hd
  exact exclude exps432 certs432 fact_432_checked (by decide +kernel) (by decide +kernel)
    sBound432 matches432 check432 hQ hd
#print axioms exclude_432
private def F433 : Nat := 0x17c331c187f20bb43016934344e8ac2e83b68cdc436bd6533a2c134a6d2810b8a9b65fea62368c1548a3c0cb17d529d4111510195601c8a127f4504de852724df6d2bb6d53ba9b773412a95bf89a8630bdaa6ca7c92e218990ab81aa7d917be12fe2c504e312788eb83152f7099e93fe020e0eb54c5d22be1a7be26078e1319723c9b199d679ae422b8492fd8f71640043a9e672df68e1a56cf1db03ed3af3bf16d39ae1b0313ab1b5a7d33de858b98f69ec104ecc9c030e5a0a533cc8d37c5f82d147f6ece2f87983a4c31a8ec0d73d1d217ddc0d74e382245f7ddfb2a1591735c6391bf9d8c29499332b7977154278245de518c28e93f0f3c12e9f67217e8339a31414ab770e9feaaafa692eb7c793af25a5ee610f6692f322b20113bf886353826f4935675d5fdbd9abb881aa6e73e22c23e9aeaa312ea1e6ffd6b9db5c171c15ac6db0a54d203215d21f9c84ac0298924a79a59cd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T433 : Nat := 433
private def S433 : Nat := 20
private def exps433 : List (Nat × Nat) := [(433, 1)]
private def certs433 : List (Nat × Gap) := [(1,⟨rootFrom (F433*1) (2617072403 <<< 1551) 16, 0, 1, 1, 20⟩), (433,⟨rootFrom (F433*433) (3403609314 <<< 1555) 16, 12, 13, 13, 14⟩)]
private theorem check433 : (certs433.all fun (r,w) => w.check (F433*r) S433) = true := by decide +kernel
private theorem sBound433 : T433 < (S433+1)^2 := by decide +kernel
private theorem matches433 : (certs433.map Prod.fst) = cores (exps433.map Prod.fst) := by decide +kernel
private theorem T_eq_433 : divProd 433 = T433 := by decide +kernel
private theorem fact_433_checked : F433*T433 = factorial 433 := by
  change F433*T433 = factFrom 1 0 (400+33)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_433 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 433) : factorial 433/Q+1 ≠ y^2 := by
  rw [T_eq_433] at hd
  exact exclude exps433 certs433 fact_433_checked (by decide +kernel) (by decide +kernel)
    sBound433 matches433 check433 hQ hd
#print axioms exclude_433
private def F434 : Nat := 0x83fb0d9406cf01092fce3a2b86b5b46e80491a1fd900d751fe8ad3cac273f72f6837bee1de15e1613a25ba94a1d205e0c77700901ce49c3c5e7483bcedad2ad51f8c9b305bd20d0f7403ac854b065a5e54a1bc37a4d67e6d3b91e86610351ed8dbde0ec3f972f9a342205e4882a19b4cfe547321e7d60198ed6c37bcd13e8a342745f9fb015f711a18c84fc38fa6b96edf5ca197afc82376e11d13d310aef176b651ed66af2ef888743ba4a8e58e746ac800d8f310c98ee8b11c1106970b5e82a2f2fe35ee6758adb9e92448c0de3a00348c62f060dd3b5074116940a6aabe1fdfaf47d9842ac9ee053c269389be98f585d16279a5d26d04fae8782f426cc332b8929c6ddc9e635f1ac0c2183c30c4dee6c965c8b76dcc9e7cf04898bf65d8dd207c76d1e5ba82b920332f739b384b7b532f8c94795ad2693507d6ef37e1836d60000181f0e247d5caa33d667030e59326efc41aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T434 : Nat := 35477982736
private def S434 : Nat := 188356
private def exps434 : List (Nat × Nat) := [(2, 4), (7, 4), (31, 4)]
private def certs434 : List (Nat × Gap) := [(1,⟨rootFrom (F434*1) (3083862833 <<< 1542) 16, 60907, 87415, 129849, 186362⟩), (31,⟨rootFrom (F434*31) (4292555395 <<< 1544) 16, 54689, 93819, 96088, 164839⟩), (7,⟨rootFrom (F434*7) (4079567066 <<< 1543) 16, 95549, 102242, 105585, 112981⟩), (217,⟨rootFrom (F434*217) (2839258516 <<< 1546) 16, 161733, 176161, 11602, 12637⟩), (2,⟨rootFrom (F434*2) (2180620321 <<< 1543) 16, 71305, 183929, 1919, 4950⟩), (62,⟨rootFrom (F434*62) (3035295028 <<< 1545) 16, 16430, 20253, 140117, 172720⟩), (14,⟨rootFrom (F434*14) (2884689537 <<< 1544) 16, 84722, 159185, 46709, 87762⟩), (434,⟨rootFrom (F434*434) (4015317900 <<< 1546) 16, 62027, 137397, 41294, 91471⟩)]
private theorem check434 : (certs434.all fun (r,w) => w.check (F434*r) S434) = true := by decide +kernel
private theorem sBound434 : T434 < (S434+1)^2 := by decide +kernel
private theorem matches434 : (certs434.map Prod.fst) = cores (exps434.map Prod.fst) := by decide +kernel
private theorem T_eq_434 : divProd 434 = T434 := by decide +kernel
private theorem fact_434_checked : F434*T434 = factorial 434 := by
  change F434*T434 = factFrom 1 0 (400+34)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_434 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 434) : factorial 434/Q+1 ≠ y^2 := by
  rw [T_eq_434] at hd
  exact exclude exps434 certs434 fact_434_checked (by decide +kernel) (by decide +kernel)
    sBound434 matches434 check434 hQ hd
#print axioms exclude_434
private def F435 : Nat := 0xde357d2cbb198d8aaa0c1dac638bd2962d48b48442485e1e7bda17235dc785b945cb3dcfe4cc62896c570548e8531e323549db27169f51542b861b10b5b3897a914b443eac6ce63c6a51c3a9b48ae908265991cf3aedfcb8f9b532f412facafdf0339a9003efd34804a750a75933774f37d65cedaf7a1cce9f391d0b4b53baa09512ed6f8e59110aa533c427d39059aa602a092f7f4379137d9967e440f783006ece65acf778a9e8cd63f671495687f70e996933489bd4ac4f4b1adabc577b3153ef02c68744bb93ae014771a2d2a8224fb666a873b1b09f5e6da1f89dfa14fd5f2d8cc5f9d34b0219b54ff06f80ebf80e3a3e7332359f33ad5337d9ddba3f248f0c96aaec01b1fae1b4c01f20e6e968fdf258322a7448dba3ea57b5292b6ee6e7d7135292f45e14ce0570b65a5163ae3b79fac75969e7e87de372fd376c553f66b67c675b0dc702ab3429fd5c149047be6f593b3e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T435 : Nat := 35806100625
private def S435 : Nat := 189225
private def exps435 : List (Nat × Nat) := [(3, 4), (5, 4), (29, 4)]
private def certs435 : List (Nat × Gap) := [(1,⟨rootFrom (F435*1) (4001479937 <<< 1546) 16, 107787, 176459, 22949, 37570⟩), (29,⟨rootFrom (F435*29) (2693578617 <<< 1549) 16, 14169, 77651, 25667, 140664⟩), (5,⟨rootFrom (F435*5) (2236895288 <<< 1548) 16, 26832, 158905, 22345, 132332⟩), (145,⟨rootFrom (F435*145) (3011512445 <<< 1550) 16, 48007, 181855, 14261, 54022⟩), (3,⟨rootFrom (F435*3) (3465383278 <<< 1547) 16, 100064, 153309, 42869, 65680⟩), (87,⟨rootFrom (F435*87) (2332707509 <<< 1550) 16, 14899, 76249, 27564, 141065⟩), (15,⟨rootFrom (F435*15) (3874416289 <<< 1548) 16, 76082, 183655, 2387, 5762⟩), (435,⟨rootFrom (F435*435) (2608046281 <<< 1551) 16, 14956, 115489, 22069, 170415⟩)]
private theorem check435 : (certs435.all fun (r,w) => w.check (F435*r) S435) = true := by decide +kernel
private theorem sBound435 : T435 < (S435+1)^2 := by decide +kernel
private theorem matches435 : (certs435.map Prod.fst) = cores (exps435.map Prod.fst) := by decide +kernel
private theorem T_eq_435 : divProd 435 = T435 := by decide +kernel
private theorem fact_435_checked : F435*T435 = factorial 435 := by
  change F435*T435 = factFrom 1 0 (400+35)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_435 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 435) : factorial 435/Q+1 ≠ y^2 := by
  rw [T_eq_435] at hd
  exact exclude exps435 certs435 fact_435_checked (by decide +kernel) (by decide +kernel)
    sBound435 matches435 check435 hQ hd
#print axioms exclude_435
private def F436 : Nat := 0x27ea76db8a7c4b3276386f9e9d9ea42b62b1c34e20adef58e335b3c021fdfd59176872bfd2e5d661b539abff9252e16bceffc17c5c82c803a0456071dae51586fda2475554457e11c64986bd31214387482a337e1e24a5c62d40f7a6089240c67c699688e055763154964bb84bce9d9b0f7672e8766497420cf52f92d3d94edb60ed4d9a8b4bfb5f440d30df82dbfba72cefb199550d29a45d42400486740e3f86e34175387598cff0f2ba28fc214bd4c51b11bdaeca397f52029899d87399efe56e2a2673b02cdff001bb66512ae47c99da89e94d2e69a23aa3dac7020334330398b624c6df511db501703ce1a79598a09dfd201587dc8a5d828c0aaa4149fedcae8e4da932a761285bf3b12d77d4a1d581641246f60b2eda412dd16baab92e7f8be8efdfc49e098ee7625064e4c8c310669e545579699dcc7fb663ef093c454c274ee880d51f70fed9b5cb1f7229bd1430076606225d6e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T436 : Nat := 82881856
private def S436 : Nat := 9103
private def exps436 : List (Nat × Nat) := [(2, 6), (109, 3)]
private def certs436 : List (Nat × Gap) := [(1,⟨rootFrom (F436*1) (3391897403 <<< 1555) 16, 5549, 9031, 400, 651⟩), (109,⟨rootFrom (F436*109) (2213278034 <<< 1559) 16, 4791, 8626, 436, 785⟩), (2,⟨rootFrom (F436*2) (2398433655 <<< 1556) 16, 5033, 8772, 1443, 2515⟩), (218,⟨rootFrom (F436*218) (3130047812 <<< 1559) 16, 57, 319, 1591, 8904⟩)]
private theorem check436 : (certs436.all fun (r,w) => w.check (F436*r) S436) = true := by decide +kernel
private theorem sBound436 : T436 < (S436+1)^2 := by decide +kernel
private theorem matches436 : (certs436.map Prod.fst) = cores (exps436.map Prod.fst) := by decide +kernel
private theorem T_eq_436 : divProd 436 = T436 := by decide +kernel
private theorem fact_436_checked : F436*T436 = factorial 436 := by
  change F436*T436 = factFrom 1 0 (400+36)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_436 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 436) : factorial 436/Q+1 ≠ y^2 := by
  rw [T_eq_436] at hd
  exact exclude exps436 certs436 fact_436_checked (by decide +kernel) (by decide +kernel)
    sBound436 matches436 check436 hQ hd
#print axioms exclude_436
private def F437 : Nat := 0x738434e3d5bb8f778844a2296b675f9a8c661367354bd0d5e3269df117cabca879eb61d6486bf6f38fc5ccc10bd2e43c8cc08458e23b5dc673de782d815fc67cf982dec60e675667e1df79935f8e3312b0b0e3c4476e0b0516bbfd0f756adde8c7891a32f00def40e97742897e66ca8c760fd97e9055fde5eceb6c45f32ec3c2f5300debfbacc63159c309832b92bb688f6235f5777b7d39fbdebd5186b182dd9de06e6c45ea614cf647a1f018180957f153cc8b9b9e2f02f63d8d04e9a6166f8c4069fc6a76224c30f70dbdf550617f532c07145cb01f2e46a265b2e9cec061ce5f045ab6f62ad8f0cf4a0b9adf49fc3e70ed180028a5da073b60b0e04785006a3c2c60cf117dee20ac90f6e93e7f3fae6649c3c9f3e949766304974c7f2833346afba47a8c00123f0200e36e2c76f98dc2cc90b9784768c7085584bfc73f068ee20c6d0a85430f7daed0cee88e2eebafad6ebd12358054db800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T437 : Nat := 190969
private def S437 : Nat := 437
private def exps437 : List (Nat × Nat) := [(19, 2), (23, 2)]
private def certs437 : List (Nat × Gap) := [(1,⟨rootFrom (F437*1) (2885105920 <<< 1564) 16, 261, 352, 109, 147⟩), (23,⟨rootFrom (F437*23) (3459120479 <<< 1566) 16, 1, 9, 48, 431⟩), (19,⟨rootFrom (F437*19) (3143971286 <<< 1566) 16, 103, 382, 24, 89⟩), (437,⟨rootFrom (F437*437) (3769489151 <<< 1568) 16, 43, 134, 112, 349⟩)]
private theorem check437 : (certs437.all fun (r,w) => w.check (F437*r) S437) = true := by decide +kernel
private theorem sBound437 : T437 < (S437+1)^2 := by decide +kernel
private theorem matches437 : (certs437.map Prod.fst) = cores (exps437.map Prod.fst) := by decide +kernel
private theorem T_eq_437 : divProd 437 = T437 := by decide +kernel
private theorem fact_437_checked : F437*T437 = factorial 437 := by
  change F437*T437 = factFrom 1 0 (400+37)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_437 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 437) : factorial 437/Q+1 ≠ y^2 := by
  rw [T_eq_437] at hd
  exact exclude exps437 certs437 fact_437_checked (by decide +kernel) (by decide +kernel)
    sBound437 matches437 check437 hQ hd
#print axioms exclude_437
private def F438 : Nat := 0x433560faff103dfd31d09615b3615aee0a3c3ceefd80e475656a0c857342214fed2df308e43cf45280a2c5b784a47fb5c82bbe3aac72f56df5897b9fad3fab33caf2db647930b4adb30acccf89fb3fda8412921416f041cac6c85af8c42ad3910bfcb71d183998d36ae8472baa845451721261ca947962477ab2c3158a953fc2026b2ee62fa969479e211e9a8d883c1c30b01752305916b66d094f73c7586cc2665fdd3156e45a244bf14fb5aebdf9f63fe4b2c021f9429bd18748139db86989d5cd6ba92ac3389981240c1025bb1a0ab6dc33ec11589e65e7b7a41993c2b3b44317aeba837af7d59f9f207af1462544fd4ebe31d842b9281e37f57c40100c96c6565fb336bb74af5e63540f87e6be623d7b41d3f439902e2b5878199ba3f7f9d0b137ff91757d308b80719975236d6510f0be0836fd92fa38c426fcc74e3a82221e94f4280f1fde9bfe3ac7af6ea878a5045d031f15fe37500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T438 : Nat := 36804120336
private def S438 : Nat := 191844
private def exps438 : List (Nat × Nat) := [(2, 4), (3, 4), (73, 4)]
private def certs438 : List (Nat × Gap) := [(1,⟨rootFrom (F438*1) (2200655268 <<< 1560) 16, 29748, 51943, 104695, 182808⟩), (73,⟨rootFrom (F438*73) (2350300856 <<< 1563) 16, 158957, 191549, 153080, 184467⟩), (3,⟨rootFrom (F438*3) (3811646733 <<< 1560) 16, 22474, 37027, 109005, 179591⟩), (219,⟨rootFrom (F438*219) (4070840496 <<< 1563) 16, 107748, 146147, 129503, 175655⟩), (2,⟨rootFrom (F438*2) (3112196526 <<< 1560) 16, 36556, 147977, 13513, 54700⟩), (146,⟨rootFrom (F438*146) (3323827346 <<< 1563) 16, 46667, 114064, 39524, 96605⟩), (6,⟨rootFrom (F438*6) (2695241253 <<< 1561) 16, 69092, 72563, 121543, 127649⟩), (438,⟨rootFrom (F438*438) (2878518920 <<< 1564) 16, 76623, 178483, 81748, 190421⟩)]
private theorem check438 : (certs438.all fun (r,w) => w.check (F438*r) S438) = true := by decide +kernel
private theorem sBound438 : T438 < (S438+1)^2 := by decide +kernel
private theorem matches438 : (certs438.map Prod.fst) = cores (exps438.map Prod.fst) := by decide +kernel
private theorem T_eq_438 : divProd 438 = T438 := by decide +kernel
private theorem fact_438_checked : F438*T438 = factorial 438 := by
  change F438*T438 = factFrom 1 0 (400+38)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_438 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 438) : factorial 438/Q+1 ≠ y^2 := by
  rw [T_eq_438] at hd
  exact exclude exps438 certs438 fact_438_checked (by decide +kernel) (by decide +kernel)
    sBound438 matches438 check438 hQ hd
#print axioms exclude_438
theorem band_429_439 {n Q y : Nat} (lo : 429 ≤ n) (hi : n < 439) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn429 : n=429
  · subst n; exact exclude_429 hQ hd
  by_cases hn430 : n=430
  · subst n; exact exclude_430 hQ hd
  by_cases hn431 : n=431
  · subst n; exact exclude_431 hQ hd
  by_cases hn432 : n=432
  · subst n; exact exclude_432 hQ hd
  by_cases hn433 : n=433
  · subst n; exact exclude_433 hQ hd
  by_cases hn434 : n=434
  · subst n; exact exclude_434 hQ hd
  by_cases hn435 : n=435
  · subst n; exact exclude_435 hQ hd
  by_cases hn436 : n=436
  · subst n; exact exclude_436 hQ hd
  by_cases hn437 : n=437
  · subst n; exact exclude_437 hQ hd
  by_cases hn438 : n=438
  · subst n; exact exclude_438 hQ hd
  omega
end KihelFarey
