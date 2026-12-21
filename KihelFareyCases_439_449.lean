module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F439 : Nat := 0x23feb13a53dc300b705ed7aeabc15c958a05647e6e25af7db21f07aa1f5a19a4174c34812283bca55b4848bc0d60f61cc11d4fb20e680af43dbbfbb3f95e2e04d315d3521dee8374f3652e71bcb30173e73bb56b1a6b56afd632a3aa08a03b83a1c812e1b4b0daa82a392ea62e88f12a9d11b2fcb2e12afc764b2dccc0282ba10039eb627b48359c1f779587758660efd2bbec700a9849b910a784924bd46c8e9ad3d2e3970e89fdd81e1cf5100eaf6a5d291295fbe1459672961cfe5ff6ef934e67381b0c402025d40ac7ed8e86bc2d4fca26cfebc854ca087429b4f5badc8fe77b4623bbe664ac879158b7dd74da02da1ca4a845dd9375f841154ab396eb6894ec3227dcf662a00ae39ed400b222f40a427d5b9558571bec8824299e2ad3fe6c436d2f0f81df6fa3fc21a87ec3d637e175d19d3da78dddd62783186976228e70db583ecaece12254adcfc5aa8b237c0be64e0471270cacc51989525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T439 : Nat := 439
private def S439 : Nat := 20
private def exps439 : List (Nat × Nat) := [(439, 1)]
private def certs439 : List (Nat × Gap) := [(1,⟨rootFrom (F439*1) (3220996927 <<< 1577) 16, 19, 20, 1, 1⟩), (439,⟨rootFrom (F439*439) (4217961272 <<< 1581) 16, 0, 1, 1, 20⟩)]
private theorem check439 : (certs439.all fun (r,w) => w.check (F439*r) S439) = true := by decide +kernel
private theorem sBound439 : T439 < (S439+1)^2 := by decide +kernel
private theorem matches439 : (certs439.map Prod.fst) = cores (exps439.map Prod.fst) := by decide +kernel
private theorem T_eq_439 : divProd 439 = T439 := by decide +kernel
private theorem fact_439_checked : F439*T439 = factorial 439 := by
  change F439*T439 = factFrom 1 0 (400+39)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_439 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 439) : factorial 439/Q+1 ≠ y^2 := by
  rw [T_eq_439] at hd
  exact exclude exps439 certs439 fact_439_checked (by decide +kernel) (by decide +kernel)
    sBound439 matches439 check439 hQ hd
#print axioms exclude_439
private def F440 : Nat := 0x164a0f924c2d45f318e3971328c985c3a725fc1e5a4395dedd7730a8944c6caa2d1ec7578272ab40377abe4537b5ea72a47de367c946d6ddabe243e632ef7d483a09daef916b45eec1a968700ce3f3952340e7c40511e9b531ae6e8bd83f941135dceccdde71fc0df6091218c15128156d6d66e9cba767e022b068fe8373615b9390d6c7d3f460113cc4f99c4dbb89e9b631787e6dcfe40b00afda8fbe8ade6d8ed88ceb6636420c59d595d4d135a4da47191cc4053d71156dac4c3cb4aad0f147a98632dc64bc5cdae5f38d66ad999a752779542215e48ef3f5bc2b87f07d2e5ae9dd95f2b445610289b5cb5ebeb74cd970c03b4b115a21076fa53ea5248a9f56f51adbbe647c0c011bf2c8c63cc8fe1d0572721e99d021088ad1c1d7e46576c24d67282254dd8e5ac1dc851208d7e6c41f7ac87740ec931905204e01de8f34f5983b3ad13fe93f5123991cdaf6b54ba3f4a9b2a38e2203a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T440 : Nat := 1404822362521600000000
private def S440 : Nat := 37480960000
private def exps440 : List (Nat × Nat) := [(2, 24), (5, 8), (11, 8)]
private def certs440 : List (Nat × Gap) := [(1,⟨rootFrom (F440*1) (2534650539 <<< 1551) 16, 3855179387, 36701909034, 176304367, 1678445071⟩), (11,⟨rootFrom (F440*11) (4203242406 <<< 1552) 16, 2847859292, 22911333553, 3650240513, 29366576564⟩), (5,⟨rootFrom (F440*5) (2833825452 <<< 1552) 16, 410234891, 1813264272, 8383264716, 37054562461⟩), (55,⟨rootFrom (F440*55) (2349683937 <<< 1554) 16, 80074324, 9936729393, 268967673, 33377228162⟩), (2,⟨rootFrom (F440*2) (3584537168 <<< 1551) 16, 4239602676, 19166180623, 6322930987, 28584385525⟩), (22,⟨rootFrom (F440*22) (2972141208 <<< 1553) 16, 8506388317, 21134156836, 13071664225, 32476603647⟩), (10,⟨rootFrom (F440*10) (4007634388 <<< 1552) 16, 370429999, 3616930350, 3601181041, 35162435651⟩), (110,⟨rootFrom (F440*110) (3322954890 <<< 1554) 16, 19339641433, 32736680335, 16157778375, 27350663528⟩)]
private theorem check440 : (certs440.all fun (r,w) => w.check (F440*r) S440) = true := by decide +kernel
private theorem sBound440 : T440 < (S440+1)^2 := by decide +kernel
private theorem matches440 : (certs440.map Prod.fst) = cores (exps440.map Prod.fst) := by decide +kernel
private theorem T_eq_440 : divProd 440 = T440 := by decide +kernel
private theorem fact_440_checked : F440*T440 = factorial 440 := by
  change F440*T440 = factFrom 1 0 (400+40)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_440 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 440) : factorial 440/Q+1 ≠ y^2 := by
  rw [T_eq_440] at hd
  exact exclude exps440 certs440 fact_440_checked (by decide +kernel) (by decide +kernel)
    sBound440 matches440 check440 hQ hd
#print axioms exclude_440
private def F441 : Nat := 0xfcfd60a8826692a968e779ff88d29f68454098199424636974019608888ba1dfcf847552b2e2665a3ca6c381cd3882b81c2427d0446e237461fb33b4d48764e323409a1ac891c07123f4a81d93fa7d509bac99f63351213610543c443a2ae25ca21047e3b6913fc8d57d1183f70ad0879fb2511d0930a00c79b36bc80b69cb8fb197dc4adcb22709a81fb489043f2be2ce8e1ea391d7a78b21938e1aae6e2f8cd5c4640af82a8924bc5ad58c81499bc535548763ae0e3abc0f70b9998dd38b031da312578de9f57b6c442db673fbb305427e7ef79912727b683965f13da78b2db920704f3ae7e5eba2ca5f0e02f8c6414936fd992698386c18cdcb71cfe2fed124f691cf54f312f8e573e15cc6cf8c6529c71d046b8745f0c08c22d62aa592c5260a83a648ddf6330a9262c9bf34be0569c5fbf14ba15b9f6b71a0247c9790f34cc1e76a5b7fc5bcd94558e7d6bb28eaa6b009ab521218075bbc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T441 : Nat := 794280046581
private def S441 : Nat := 891223
private def exps441 : List (Nat × Nat) := [(3, 9), (7, 9)]
private def certs441 : List (Nat × Gap) := [(1,⟨rootFrom (F441*1) (4269640869 <<< 1570) 16, 184219, 576819, 256490, 803111⟩), (7,⟨rootFrom (F441*7) (2824101982 <<< 1572) 16, 9039, 280411, 22687, 703804⟩), (3,⟨rootFrom (F441*3) (3697617457 <<< 1571) 16, 424232, 743795, 193867, 339902⟩), (21,⟨rootFrom (F441*21) (2445744059 <<< 1573) 16, 799547, 879299, 11439, 12580⟩)]
private theorem check441 : (certs441.all fun (r,w) => w.check (F441*r) S441) = true := by decide +kernel
private theorem sBound441 : T441 < (S441+1)^2 := by decide +kernel
private theorem matches441 : (certs441.map Prod.fst) = cores (exps441.map Prod.fst) := by decide +kernel
private theorem T_eq_441 : divProd 441 = T441 := by decide +kernel
private theorem fact_441_checked : F441*T441 = factorial 441 := by
  change F441*T441 = factFrom 1 0 (400+41)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_441 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 441) : factorial 441/Q+1 ≠ y^2 := by
  rw [T_eq_441] at hd
  exact exclude exps441 certs441 fact_441_checked (by decide +kernel) (by decide +kernel)
    sBound441 matches441 check441 hQ hd
#print axioms exclude_441
private def F442 : Nat := 0x23821fc998fc12241e835bb4dcfa9a53ecd05fa5dcfe3eca66ddade28bdfceb8c0b0e87034b2f475b2d94057bc195017d18b6db356b09fa89ceaf72fb015aadb49f8ff2cdd814ebf4958f6e1246ea8e8f258658d572ab1506e581c67ad851d53890cf1b3aa0ab9786fd7fb58c07fcf66be730b65d7de50cbd6ec5a617f9f1be6c2b80289ad2ee76e30910092335950957568c7bd1312601250c61ffaaf1d76cab6a95f615cb50e78e7dab97a9fd210966469865d81a03e4f58fd38b651ff86e19e9f581384ece4b2ae125597c2f155dfae335046bb748d7c558061c533003196b294b7d4311ac7afa4ecf9c529fd397ddace9e2505f4e72d58ea0834d2f7461a1d9cf4fc15cec9ac2d80e2986aaff6fb94ca964ebc77e8a7410ed8676dd6c90addebfc40c35b3fa85660b4a86f34af5fe01e73eb53e48729effefa2d841b8cdf07f6886c4446ea198f4c59290d4aa4830021b68f40b1cfc0e605d0fa9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T442 : Nat := 38167092496
private def S442 : Nat := 195364
private def exps442 : List (Nat × Nat) := [(2, 4), (13, 4), (17, 4)]
private def certs442 : List (Nat × Gap) := [(1,⟨rootFrom (F442*1) (3199151444 <<< 1577) 16, 72761, 140472, 33009, 63727⟩), (17,⟨rootFrom (F442*17) (3297609829 <<< 1579) 16, 39426, 149693, 34913, 132558⟩), (13,⟨rootFrom (F442*13) (2883676142 <<< 1579) 16, 3732, 87707, 7091, 166648⟩), (221,⟨rootFrom (F442*221) (2972425331 <<< 1581) 16, 128931, 195221, 212, 321⟩), (2,⟨rootFrom (F442*2) (2262141680 <<< 1578) 16, 64827, 115862, 74693, 133495⟩), (34,⟨rootFrom (F442*34) (2331762272 <<< 1580) 16, 21404, 76803, 36695, 131671⟩), (26,⟨rootFrom (F442*26) (4078133909 <<< 1579) 16, 97495, 159421, 30491, 49858⟩), (442,⟨rootFrom (F442*442) (4203644216 <<< 1581) 16, 55828, 76239, 110871, 151406⟩)]
private theorem check442 : (certs442.all fun (r,w) => w.check (F442*r) S442) = true := by decide +kernel
private theorem sBound442 : T442 < (S442+1)^2 := by decide +kernel
private theorem matches442 : (certs442.map Prod.fst) = cores (exps442.map Prod.fst) := by decide +kernel
private theorem T_eq_442 : divProd 442 = T442 := by decide +kernel
private theorem fact_442_checked : F442*T442 = factorial 442 := by
  change F442*T442 = factFrom 1 0 (400+42)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_442 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 442) : factorial 442/Q+1 ≠ y^2 := by
  rw [T_eq_442] at hd
  exact exclude exps442 certs442 fact_442_checked (by decide +kernel) (by decide +kernel)
    sBound442 matches442 check442 hQ hd
#print axioms exclude_442
private def F443 : Nat := 0x13b8b1aa173c58be5eda49a37a83803a7123c25a338926e044119394816796e281de38f963e7a29e4c3ab3c68d0cb48eca148c29e0d78b07c8d3e09d847ed8de2b4f304351687dfddd37df6fa86c77d1f0eb0e1c7ab0ba3329fab19466710c9abe3affe5914394e062d57656c78702b3bb2d4b1dec0c77e00eedf310ad2dcecbf6824942c57f1ea5b7224691e2b0700d2d4760d6895f9780dd8aa8db7308bf2c6957ec8102f7a8387539666860a8ef82335a65f0a08bd2c6e60c7f4b45231b55de5574f823ff2da62481f3f5819f6282645f6fccc9a9ab7fcb8a04f8a0a1e6245386a46b2d9525927221f2f06320b132b8a3466b8e760941c343a21bff8f25a3d42e0437b0d1d209ae28c8acc53004d22ea072e43447ac3113538b87cf1e2662bcf27a0cf603a6980e92de08789e866bba229808f46e5dc251b2b24223f589bead011eccdc4a4964f5ac146c0acd831bad90736629b7a211187dcb2dfbe9329f90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T443 : Nat := 443
private def S443 : Nat := 21
private def exps443 : List (Nat × Nat) := [(443, 1)]
private def certs443 : List (Nat × Gap) := [(1,⟨rootFrom (F443*1) (2384182063 <<< 1595) 16, 11, 16, 9, 13⟩), (443,⟨rootFrom (F443*443) (3136326710 <<< 1599) 16, 2, 13, 3, 19⟩)]
private theorem check443 : (certs443.all fun (r,w) => w.check (F443*r) S443) = true := by decide +kernel
private theorem sBound443 : T443 < (S443+1)^2 := by decide +kernel
private theorem matches443 : (certs443.map Prod.fst) = cores (exps443.map Prod.fst) := by decide +kernel
private theorem T_eq_443 : divProd 443 = T443 := by decide +kernel
private theorem fact_443_checked : F443*T443 = factorial 443 := by
  change F443*T443 = factFrom 1 0 (400+43)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_443 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 443) : factorial 443/Q+1 ≠ y^2 := by
  rw [T_eq_443] at hd
  exact exclude exps443 certs443 fact_443_checked (by decide +kernel) (by decide +kernel)
    sBound443 matches443 check443 hQ hd
#print axioms exclude_443
private def F444 : Nat := 0x22cb55ab0dfd9b1412d4ee7439a1ce9482ac7da46f3504deeb743ebffb98433e4d16f55c5fe0bece85f16954c833e8105c672e4d18c04a4275a12f94872a7476488acebf7448c73ff3b2ad7796c5d9d629fe7bfaee7b00995e09463f9fd5490cec40d3eabe40d3ee75a4845f9379cd784364d252faa5ae4ad91a1ca04f0c94b8a87ac1f4b68283a0846fdbe61b4f87ea72c43d9cd4d9b7ab45105b8482d9840d9f2e2014b7ac7dd48821ad02add7ec0b9a7bd2e63a33265c02c469922b49b32f0391a9201a5278e5656be5789bd187e302a4461dd59e6b862bc0e35cd99bb2887af5f3ca976f08559b45480091753f2b98a9af66f839fe8b78517028c672de30c52fdb8cd83641a92ea87262a8394bc3d2e10ec659c252afcb3ecbf9869adb5dc48ac49594556c39e6c03e6808190116b583a23c1ca8e26211d86aa20bbe22d71b65d42970c6e0d44346370629c4583553f0d5ff17dbe2fb10faa9a42340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T444 : Nat := 7661218005651456
private def S444 : Nat := 87528384
private def exps444 : List (Nat × Nat) := [(2, 12), (3, 6), (37, 6)]
private def certs444 : List (Nat × Gap) := [(1,⟨rootFrom (F444*1) (3166822895 <<< 1577) 16, 30104887, 43512703, 31486877, 45510190⟩), (37,⟨rootFrom (F444*37) (2407878956 <<< 1580) 16, 76559437, 85944344, 2244262, 2519371⟩), (3,⟨rootFrom (F444*3) (2742549076 <<< 1578) 16, 16768502, 23323737, 52791637, 73429234⟩), (111,⟨rootFrom (F444*111) (4170568689 <<< 1580) 16, 5980919, 7353025, 68123189, 83751596⟩), (2,⟨rootFrom (F444*2) (2239281944 <<< 1578) 16, 50621168, 59742697, 49236617, 58108661⟩), (74,⟨rootFrom (F444*74) (3405255075 <<< 1580) 16, 46527566, 52135247, 67821021, 75995071⟩), (6,⟨rootFrom (F444*6) (3878550099 <<< 1578) 16, 10703232, 10909291, 76576579, 78050834⟩), (222,⟨rootFrom (F444*222) (2949037402 <<< 1581) 16, 38089255, 47697941, 34352751, 43018838⟩)]
private theorem check444 : (certs444.all fun (r,w) => w.check (F444*r) S444) = true := by decide +kernel
private theorem sBound444 : T444 < (S444+1)^2 := by decide +kernel
private theorem matches444 : (certs444.map Prod.fst) = cores (exps444.map Prod.fst) := by decide +kernel
private theorem T_eq_444 : divProd 444 = T444 := by decide +kernel
private theorem fact_444_checked : F444*T444 = factorial 444 := by
  change F444*T444 = factFrom 1 0 (400+44)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_444 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 444) : factorial 444/Q+1 ≠ y^2 := by
  rw [T_eq_444] at hd
  exact exclude exps444 certs444 fact_444_checked (by decide +kernel) (by decide +kernel)
    sBound444 matches444 check444 hQ hd
#print axioms exclude_444
private def F445 : Nat := 0x220cf97081bc7fbb1953686ff2df9cf4b9953a8ee2c741f1efc5ef08986a8f0a5f745e40ede7a87a1ad3326351494a1ed7c8be8d4dd10f6d49a84945c164af03d5e7b5a86fc8e1a91822a29930d8b0a408ff8ca244b2970fdf0d25f7a3f73bc6ae941676e4747137ce997e988bd36aa92dbcdd07b77e7af27c7008c939887bed719726d9a8c971217b8e9f53e20c7b23436665364c3bbe58c544d85873b1c0f198cbd7f0424ac1402f49715d0b0fd567a901c06bc4833ffa2a3b3d8b8d01bab1846a9d05a39dd3848c640172cec5242487b5ee009a48038cbf4f4ca0cc7ff1ef069d3e61803d354d787e283ea260fe7588a95e404d79e01298a9b0e918a8ba53e5b5062f6f73551e7775a4c3af9b2fdfdbab3add16464889e90930e6cf0d77afed275d9b493b113f2f86d62be026a1d06adc401e58b9fd67f7499381f68dc1c16c7c559564b9e5dbbc331d2f12e74f3fe31b366b34bd07bd88f70919180f1a1c5c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T445 : Nat := 198025
private def S445 : Nat := 445
private def exps445 : List (Nat × Nat) := [(5, 2), (89, 2)]
private def certs445 : List (Nat × Gap) := [(1,⟨rootFrom (F445*1) (3132800766 <<< 1599) 16, 21, 242, 23, 265⟩), (89,⟨rootFrom (F445*89) (3694347914 <<< 1602) 16, 235, 336, 121, 173⟩), (5,⟨rootFrom (F445*5) (3502577736 <<< 1600) 16, 35, 313, 17, 152⟩), (445,⟨rootFrom (F445*445) (4130406534 <<< 1603) 16, 15, 28, 232, 433⟩)]
private theorem check445 : (certs445.all fun (r,w) => w.check (F445*r) S445) = true := by decide +kernel
private theorem sBound445 : T445 < (S445+1)^2 := by decide +kernel
private theorem matches445 : (certs445.map Prod.fst) = cores (exps445.map Prod.fst) := by decide +kernel
private theorem T_eq_445 : divProd 445 = T445 := by decide +kernel
private theorem fact_445_checked : F445*T445 = factorial 445 := by
  change F445*T445 = factFrom 1 0 (400+45)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_445 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 445) : factorial 445/Q+1 ≠ y^2 := by
  rw [T_eq_445] at hd
  exact exclude exps445 certs445 fact_445_checked (by decide +kernel) (by decide +kernel)
    sBound445 matches445 check445 hQ hd
#print axioms exclude_445
private def F446 : Nat := 0x3b0e942a9814704076960b79116088f47de61f629a8932f21fd7cf9c0dacf50f6c5b876428d0d3a0a335fef34a632fa8a30e237a0eb02997addc29810e83bd0a7881cb7e2c03180bae2193ce654b726aab98f14f588d36efcb31fa138f487b4bb7f28ef88ce3385abf8a5b7f0ffb8701ad240570d6c8f5a0b63fa5968fbba44d14b29faf142b62f576d160abf0c2f5f4298cc643398a717ecd028dd604fb34a652766763515c87317e5abae55ff7cf20d68e327cc6a0fdf20160219a028ebdca93febaa7a39fa3abde9f0db6c8339e36536b5184203f257508075ce1e43015cf5608ce5b24f712c5b61f3c49da047663579062dc2f4525c7367c0808e8021c141d90615264661bfa000262fee222c4146a3e5497946b6b220169e1562897cdd6406cee9dd6cd3a5e257e9c0af66baf39ed2ce8bd62d0684b80c37218e476ce963c51c972bd78ab5d471949be6d36da2a15c79498962a7a90e751a36689cd302bf8f4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T446 : Nat := 198916
private def S446 : Nat := 446
private def exps446 : List (Nat × Nat) := [(2, 2), (223, 2)]
private def certs446 : List (Nat × Gap) := [(1,⟨rootFrom (F446*1) (4125773435 <<< 1603) 16, 203, 282, 221, 307⟩), (223,⟨rootFrom (F446*223) (3850683501 <<< 1607) 16, 319, 357, 361, 404⟩), (2,⟨rootFrom (F446*2) (2917362374 <<< 1604) 16, 59, 443, 2, 15⟩), (446,⟨rootFrom (F446*446) (2722844416 <<< 1608) 16, 208, 335, 95, 153⟩)]
private theorem check446 : (certs446.all fun (r,w) => w.check (F446*r) S446) = true := by decide +kernel
private theorem sBound446 : T446 < (S446+1)^2 := by decide +kernel
private theorem matches446 : (certs446.map Prod.fst) = cores (exps446.map Prod.fst) := by decide +kernel
private theorem T_eq_446 : divProd 446 = T446 := by decide +kernel
private theorem fact_446_checked : F446*T446 = factorial 446 := by
  change F446*T446 = factFrom 1 0 (400+46)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_446 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 446) : factorial 446/Q+1 ≠ y^2 := by
  rw [T_eq_446] at hd
  exact exclude exps446 certs446 fact_446_checked (by decide +kernel) (by decide +kernel)
    sBound446 matches446 check446 hQ hd
#print axioms exclude_446
private def F447 : Nat := 0x66a879608e2ce7f55a7343acc03847b23b87670103324dc1f7157c9042672eacc07fffa2b6f3173e59461ebaefb91a75bd4c6f0c09715831439d76369c63b170abc4576e08e89056f3ccd1b0d323d6736dab2c8ef2426dee0e971daad2ddc536d5543b68044b82eafd944a60434a43fa62cfe9b54d203e3ac5f6d9f603c8508774d8c14383b21ca78e4c5ee394949dcfd7de2a5b23556371c245d8376ff169387d5b709f3f483924d811f4eee19142be159a992cf59679004822d1514e8ec4063299bf006aa99230ccabf1beb41daa18d511c5a2d1934766f818530eedbd4946cef528ed0582481165dc4ab909a97e38e8b42cd989664ae0a25a171824d6356883bfac2e2818e7aa393bb38bd4ab451ca688c96f5419666cbfc139089af2797b6b9afe3f73edd1d16aae06a3a0fc62cdeb40266e380dcc58a6a7ede0b16ea0dc9dbd18750ff5cfe4f668ba415c77ce2f9dee4d63e809e4e4ec2851738e84d423a1ae2c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T447 : Nat := 199809
private def S447 : Nat := 447
private def exps447 : List (Nat × Nat) := [(3, 2), (149, 2)]
private def certs447 : List (Nat × Gap) := [(1,⟨rootFrom (F447*1) (2719797023 <<< 1608) 16, 19, 151, 56, 445⟩), (149,⟨rootFrom (F447*149) (4149919203 <<< 1611) 16, 11, 194, 19, 335⟩), (3,⟨rootFrom (F447*3) (2355413315 <<< 1609) 16, 83, 443, 3, 16⟩), (447,⟨rootFrom (F447*447) (3593935453 <<< 1612) 16, 8, 131, 27, 442⟩)]
private theorem check447 : (certs447.all fun (r,w) => w.check (F447*r) S447) = true := by decide +kernel
private theorem sBound447 : T447 < (S447+1)^2 := by decide +kernel
private theorem matches447 : (certs447.map Prod.fst) = cores (exps447.map Prod.fst) := by decide +kernel
private theorem T_eq_447 : divProd 447 = T447 := by decide +kernel
private theorem fact_447_checked : F447*T447 = factorial 447 := by
  change F447*T447 = factFrom 1 0 (400+47)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_447 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 447) : factorial 447/Q+1 ≠ y^2 := by
  rw [T_eq_447] at hd
  exact exclude exps447 certs447 fact_447_checked (by decide +kernel) (by decide +kernel)
    sBound447 matches447 check447 hQ hd
#print axioms exclude_447
private def F448 : Nat := 0xae596739625a37ed773374a4305e39b11521c9dcab5eb62af08644c5a2e61bd0a8a706929bd17c2f991409d3191e6daf190dfd2d4e2e317330dab98658a30e3b7af2233c6fbf2f3ba11ccf5c921e93e152ed811cecea68a82073ace8d955d09c53b3711d71adedd5313d30e6f27599e5c69aee3490c69c5d9fef6e5c8704e34b9abe8dbea395b0f423895a3df859ce47ec52739eb2dcacea2025a4e60b8d568dba5c25f1338ea2b2fa293734fb56642e5231d89c6f2ba585e664ea550b3e062cb5ce57e010e4068902019ce38ec743ae08ffad1235b2fe8a9e8e66fee2ba582d9499fc1ac60701d1df3bba32bd98c4061e3f147a098e7fb52b152393d3c1b1e500c4db0535cf42605f22800df020e709a04a1f9e48e344af28a0429361953f76f91ee0eb64e025768f916309ee56833104e55b31efd9c2385f1b334f6e58ab0775fda910dd74e1eef04809bde6685d68e51ab63d73306d4c5f2c070017a7f343dcf06480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T448 : Nat := 3621980417894121472
private def S448 : Nat := 1903150130
private def exps448 : List (Nat × Nat) := [(2, 42), (7, 7)]
private def certs448 : List (Nat × Gap) := [(1,⟨rootFrom (F448*1) (3544458511 <<< 1590) 16, 155309672, 986604791, 252674431, 1605114485⟩), (7,⟨rootFrom (F448*7) (2344438938 <<< 1592) 16, 712804885, 1848694986, 46036996, 119399243⟩), (2,⟨rootFrom (F448*2) (2506310649 <<< 1591) 16, 160626951, 1382799485, 217306886, 1870743659⟩), (14,⟨rootFrom (F448*14) (3315537342 <<< 1592) 16, 159125608, 309360699, 960583571, 1867498316⟩)]
private theorem check448 : (certs448.all fun (r,w) => w.check (F448*r) S448) = true := by decide +kernel
private theorem sBound448 : T448 < (S448+1)^2 := by decide +kernel
private theorem matches448 : (certs448.map Prod.fst) = cores (exps448.map Prod.fst) := by decide +kernel
private theorem T_eq_448 : divProd 448 = T448 := by decide +kernel
private theorem fact_448_checked : F448*T448 = factorial 448 := by
  change F448*T448 = factFrom 1 0 (400+48)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_448 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 448) : factorial 448/Q+1 ≠ y^2 := by
  rw [T_eq_448] at hd
  exact exclude exps448 certs448 fact_448_checked (by decide +kernel) (by decide +kernel)
    sBound448 matches448 check448 hQ hd
#print axioms exclude_448
theorem band_439_449 {n Q y : Nat} (lo : 439 ≤ n) (hi : n < 449) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn439 : n=439
  · subst n; exact exclude_439 hQ hd
  by_cases hn440 : n=440
  · subst n; exact exclude_440 hQ hd
  by_cases hn441 : n=441
  · subst n; exact exclude_441 hQ hd
  by_cases hn442 : n=442
  · subst n; exact exclude_442 hQ hd
  by_cases hn443 : n=443
  · subst n; exact exclude_443 hQ hd
  by_cases hn444 : n=444
  · subst n; exact exclude_444 hQ hd
  by_cases hn445 : n=445
  · subst n; exact exclude_445 hQ hd
  by_cases hn446 : n=446
  · subst n; exact exclude_446 hQ hd
  by_cases hn447 : n=447
  · subst n; exact exclude_447 hQ hd
  by_cases hn448 : n=448
  · subst n; exact exclude_448 hQ hd
  omega
end KihelFarey
