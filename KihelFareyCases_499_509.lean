module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F499 : Nat := 0x2af4ffbcc525f8956b48082e23b386340078ba5a84e897dd41c47bc4089cbd8b1a102f8f5fdce95c271de32c9ff1762b1b56faca386597ece82723c909159e65fbc4328c222559b6eaa0ed9fe6b77afb33c6dd144c48ffb0dfec49fe57f2a90d0ad18fe3b8be8764d4cdbe91dcee6ff914068bb4d59bd099429eb860fed4be12e8380ac546e26a2058fe37d98f1eddacff2251f5310a840b12869e685b8769e2182a31958b9a419ef93c9861497c0059eae6d37309b87a225624d9fabde39f4f0d92630fb82db3a314f466d78aa70577c21e695b13888ec027144b11e9f0c8209ff8f2f83060c3b87b09d3a4bd77de13bd7a9594ab474cacd1f38f176966e2c7f83e6a3eb55c6ab3319a48749baed4ba2e52daa129383da63b4bdc254f518b8ec56955800e3dfd4e0ac251865c073da0655507edb38386d34db046793510833c478458f5db952851b338e46d5ba2d58a3825076a8ddd4e9fe31c9c00e5b07c662e68b500c73e1fca599efa13b1784e738aef446f0d31cf9012f347a7a827950c7f1d59a5871489840c637d423e619fdf78434c89df6c677000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T499 : Nat := 499
private def S499 : Nat := 22
private def exps499 : List (Nat × Nat) := [(499, 1)]
private def certs499 : List (Nat × Gap) := [(1,⟨rootFrom (F499*1) (3518738428 <<< 1843) 16, 15, 19, 4, 5⟩), (499,⟨rootFrom (F499*499) (2456333201 <<< 1848) 16, 10, 17, 13, 22⟩)]
private theorem check499 : (certs499.all fun (r,w) => w.check (F499*r) S499) = true := by decide +kernel
private theorem sBound499 : T499 < (S499+1)^2 := by decide +kernel
private theorem matches499 : (certs499.map Prod.fst) = cores (exps499.map Prod.fst) := by decide +kernel
private theorem T_eq_499 : divProd 499 = T499 := by decide +kernel
private theorem fact_499_checked : F499*T499 = factorial 499 := by
  change F499*T499 = factFrom 1 0 (400+99)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_499 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 499) : factorial 499/Q+1 ≠ y^2 := by
  rw [T_eq_499] at hd
  exact exclude exps499 certs499 fact_499_checked (by decide +kernel) (by decide +kernel)
    sBound499 matches499 check499 hQ hd
#print axioms exclude_499
private def F500 : Nat := 0x2f23254523be06ea13144e9f8190bde3ffc935e05a981fba815b07cd85de302498a2463bb8e3b1af3140b555c6ae0a578f9afa3b6ffc02a64c33f5108a8f0ea5655321823fcfeb739d7e5f39b6155d39beb3922cff8a095de1a4aa8b4ed0e3c1910bd1fc952e3ed7f7beae04da8fe3886a0f3535742faa351bc30e07f41d37373540f0660cbe8d8f338a9cda2bae73cc67605e061c1580d4afd4855198a1f91a3f1dd7419dd3018b1b562abd5928dc52e132b7dac9d0b8751f2b29e48f0f15322ce71382e898fa5dd55534427ab90f81fa77d4594b43dc6a8879763d1d91d2ae3a65782fa0620830944615f25b833b74c7e9c5f87fcef473644ad1e49daf4039da3171d69f279f00fe4106d8685f1eede611fd5abaa88022294a1e1451aa7cc821ecd7ae0df39fbc557a5b0d5338ecdf63e4d5c6846e036f3717b488f19e0f7247fc266f4c3651334c1ff6e9b17f3b67e90daa0d298cf562b70044a65744cb6586d897a21a2765d5d08176f043509c831dcd84545b0c2c5725eb078c1640d9117bcddcbcc4e717e50c690adc16a8d728b5a9d5024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T500 : Nat := 15625000000000000
private def S500 : Nat := 125000000
private def exps500 : List (Nat × Nat) := [(2, 12), (5, 18)]
private def certs500 : List (Nat × Gap) := [(1,⟨rootFrom (F500*1) (3685973154 <<< 1825) 16, 93708944, 104731951, 83840607, 93702799⟩), (5,⟨rootFrom (F500*5) (4121043268 <<< 1826) 16, 5633117, 26206610, 24161975, 112407297⟩), (2,⟨rootFrom (F500*2) (2606376613 <<< 1826) 16, 27590954, 116109643, 3571321, 15029013⟩), (10,⟨rootFrom (F500*10) (2914017641 <<< 1827) 16, 1491879, 6531686, 28135502, 123181749⟩)]
private theorem check500 : (certs500.all fun (r,w) => w.check (F500*r) S500) = true := by decide +kernel
private theorem sBound500 : T500 < (S500+1)^2 := by decide +kernel
private theorem matches500 : (certs500.map Prod.fst) = cores (exps500.map Prod.fst) := by decide +kernel
private theorem T_eq_500 : divProd 500 = T500 := by decide +kernel
private theorem fact_500_checked : F500*T500 = factorial 500 := by
  change F500*T500 = factFrom 1 0 (500+0)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_500 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 500) : factorial 500/Q+1 ≠ y^2 := by
  rw [T_eq_500] at hd
  exact exclude exps500 certs500 fact_500_checked (by decide +kernel) (by decide +kernel)
    sBound500 matches500 check500 hQ hd
#print axioms exclude_500
private def F501 : Nat := 0x5390c563aaba4e23c143abb29a49fbe9540c11ac2d64a13af1b846d536ca241bf8cf2eea458af16d416574449510f088f35f57faff6313e5657f6ddc94bae8eb534f253cc9fe6c6060246956f4e232f393b57b4f2cc45477f5a5ca9bbd5ef5cf458c792e8bd5d5b5779e21f2401b7ee2d2825ab67f3007762640a08fc926af2b4fbbe70739b1a1da0e76442aceffd21f50499b3407274a7f06401cfc350e4c532838d9dcd6c01c71dcd0b22b6f539421e3a6c3c91686cbee262837155f2d58d2725c9a5e1bc1b81c95c50de7d99cd8f3b93fdefabf034d5458cbe466254b730bcb2086f677367d81de8d374d084e716d0f4c1040c974d52a8a056b38db5b4cea8c2f63c66d7825f424bfbb5e6f13f3af42c90cee51437fa8202427c2bc4df82a062d8209de6366762e3d41320312b7617fe3028b9abf021a9f99cfbc9a30a0205a5b86f5138d2fabe6486407cd8f43cbe24818ed0e25059f08710d463f9673e9cf5fe39f8ed57983f5ed5581f3564a7f71716ffe114ef963f7c550ab74fbf24ee177a278cccda4e710a8a93bf8b28ef30ca4322f9ff9261f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T501 : Nat := 251001
private def S501 : Nat := 501
private def exps501 : List (Nat × Nat) := [(3, 2), (167, 2)]
private def certs501 : List (Nat × Gap) := [(1,⟨rootFrom (F501*1) (2453880546 <<< 1848) 16, 46, 453, 13, 128⟩), (167,⟨rootFrom (F501*167) (3963890659 <<< 1851) 16, 59, 302, 76, 389⟩), (3,⟨rootFrom (F501*3) (4250245782 <<< 1848) 16, 362, 499, 37, 51⟩), (501,⟨rootFrom (F501*501) (3432830008 <<< 1852) 16, 366, 451, 211, 260⟩)]
private theorem check501 : (certs501.all fun (r,w) => w.check (F501*r) S501) = true := by decide +kernel
private theorem sBound501 : T501 < (S501+1)^2 := by decide +kernel
private theorem matches501 : (certs501.map Prod.fst) = cores (exps501.map Prod.fst) := by decide +kernel
private theorem T_eq_501 : divProd 501 = T501 := by decide +kernel
private theorem fact_501_checked : F501*T501 = factorial 501 := by
  change F501*T501 = factFrom 1 0 (500+1)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_501 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 501) : factorial 501/Q+1 ≠ y^2 := by
  rw [T_eq_501] at hd
  exact exclude exps501 certs501 fact_501_checked (by decide +kernel) (by decide +kernel)
    sBound501 matches501 check501 hQ hd
#print axioms exclude_501
private def F502 : Nat := 0xa336ec241f73b5218f2a87c8db4fa0cca2b0eb461a985075372cb734e0a597da56898c81871cf22c09ae8dca32843c135af8dec8a2d31e984142b261932ed218f5e00dbf6475011685676f685fa40929109cd69a32e453b6212ecd7ffa28cf7d44f3917d2d08819e708a248f81fec123542d231f5c60e189989ed7d03a21bda1739c0c59ae0950da63a916df69628025d53d90482c5aaab5c9ed5446fa0a1a7ca3d7058beb55207b10e49b6229278e923ae5fd9c3737ecd11c5ed828b8536b52eb39655546c01a31b1e60fff8d950e1a499d9c725fbd28139a694de05f632a5d147c3075f32d5b64322622e7894908d0a0b12a69ea7db092aa0e44daf1842d2e8660b9cde77211e3b92771285207969578189632b35e3e0180421719a21d4ffd8970c47e97f7245182fe22f25e09bda11ad97b6e788a600b2ca65f55417ae98b7e0ed51c0881e598c6c8658e5b13ae886ef7d0d3c3ec521cca30d64fa71361d5151886790fe96b2173aa37561f97201d1bcc6dd0565c0cc317d6ed2b986972929c40886b359a065b882706eb619a0e166eccc4b48b2c0d9d65e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T502 : Nat := 252004
private def S502 : Nat := 502
private def exps502 : List (Nat × Nat) := [(2, 2), (251, 2)]
private def certs502 : List (Nat × Gap) := [(1,⟨rootFrom (F502*1) (3429409150 <<< 1852) 16, 288, 371, 347, 447⟩), (251,⟨rootFrom (F502*251) (3395753683 <<< 1856) 16, 16, 475, 3, 89⟩), (2,⟨rootFrom (F502*2) (2424958466 <<< 1853) 16, 62, 457, 27, 199⟩), (502,⟨rootFrom (F502*502) (2401160457 <<< 1857) 16, 7, 8, 435, 497⟩)]
private theorem check502 : (certs502.all fun (r,w) => w.check (F502*r) S502) = true := by decide +kernel
private theorem sBound502 : T502 < (S502+1)^2 := by decide +kernel
private theorem matches502 : (certs502.map Prod.fst) = cores (exps502.map Prod.fst) := by decide +kernel
private theorem T_eq_502 : divProd 502 = T502 := by decide +kernel
private theorem fact_502_checked : F502*T502 = factorial 502 := by
  change F502*T502 = factFrom 1 0 (500+2)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_502 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 502) : factorial 502/Q+1 ≠ y^2 := by
  rw [T_eq_502] at hd
  exact exclude exps502 certs502 fact_502_checked (by decide +kernel) (by decide +kernel)
    sBound502 matches502 check502 hQ hd
#print axioms exclude_502
private def F503 : Nat := 0x2739add1f1701096bbf676689156fbd2d614795715d9bd8c1f9dd6daad024405e8dea81ccc1f00a27de6ab93095280291dd3c218a383b18112e51dbb4bbd975da02d5405d08e4f9e2fd91b0a0b463df496be5562487d982f4c2b0dc2c2f8a957a8df7265df9fe498ba276f27de3b9fde33d5a60a2435478c0fc622b94acc86612a770f86d87fbca6b0460ddf7ac57c70b7a6beea1c6add3956f2b1ca5bcd081c16e727d4ffb372219b9014e8e00881f75c38308a78544881c46bba3e8f468a51ca4887feb5d4207b93f35cb5c88083c6e8d3a92e8bcac77ef012d1478da4a6d9253195ac84cc95500d3e62d0f9a225a695b27c03baeb2b7ccb6f1463c75da654c7ab047f8060cdd524ca3ee5b2f0d35c558016aed8d404f25fd94229b8d23fee9c7532353599150237f58019940222cb152226f64d67af73877fcef6cf0fe05b3670640eeffa69d40ebbfeca2d9af3a8c97d3e37b8bcce3eebc6ab2d5e14fc39d40528275dc736af66da77330a7113a786e38a1f3b1538d02dfd76f9436dcd99449dd15915fe8f89a4f1731d7731a4653baa65c12cd77b18a5110cb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T503 : Nat := 503
private def S503 : Nat := 22
private def exps503 : List (Nat × Nat) := [(503, 1)]
private def certs503 : List (Nat × Gap) := [(1,⟨rootFrom (F503*1) (3362428503 <<< 1861) 16, 9, 13, 7, 10⟩), (503,⟨rootFrom (F503*503) (2356606508 <<< 1866) 16, 6, 11, 11, 20⟩)]
private theorem check503 : (certs503.all fun (r,w) => w.check (F503*r) S503) = true := by decide +kernel
private theorem sBound503 : T503 < (S503+1)^2 := by decide +kernel
private theorem matches503 : (certs503.map Prod.fst) = cores (exps503.map Prod.fst) := by decide +kernel
private theorem T_eq_503 : divProd 503 = T503 := by decide +kernel
private theorem fact_503_checked : F503*T503 = factorial 503 := by
  change F503*T503 = factFrom 1 0 (500+3)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_503 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 503) : factorial 503/Q+1 ≠ y^2 := by
  rw [T_eq_503] at hd
  exact exclude exps503 certs503 fact_503_checked (by decide +kernel) (by decide +kernel)
    sBound503 matches503 check503 hQ hd
#print axioms exclude_503
private def F504 : Nat := 0xb74c52c76cb2f96b577b3e17b8262967a400700d703acbf75d7c071cbe0326fa4691565db2d1bb06983d1c4f8e3b838176c5ea75db88b49d9adf83d0139588a7317ecc428f264d315126f9b2f2dba85fd18a64ba0a7f43bcc75e93c9fe26e9ef5c3e2ebfe852e7a343af2a51a7e682449ace40ae4851560615d8d505f98773dab88e9a183d6bf41e4fdd6b76a117c405af04018000b15c542829b38ac146fb2a268aa2c6cbaf3e20642ee42a7c633f222f34d6d962cba37fb2d94e32fdb6f61c7c5b853f4da8ea5d067348c4e5c12917f5164288ab94ff27a07f7f7930c56b5a0ca417f01512f32dd043d69624995bfde5133b2d1bb390e8cb8296e5a422b2155cb9214b8b12873af787f3ba5e4cc3c5a5a959b4c00b37f4983f5b5009ca4c02c397422f48810c251343fdb041dd4358fe38f5b4b2ab97cb06c4aa1b0ddd25b08efcc7b18bc8e456a22e62e9120c6f78807d40ac9a1c25092e23ae5b75cd32f87eb3e8121710f2c747a1b663cdab3f721099d110ee7ffb093893fc8b13ef44198c9fa231954496dfc69c425320e8b919bcafae63c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T504 : Nat := 268637376395543538746286686601216
private def S504 : Nat := 16390160963076096
private def exps504 : List (Nat × Nat) := [(2, 36), (3, 24), (7, 12)]
private def certs504 : List (Nat × Gap) := [(1,⟨rootFrom (F504*1) (3634284362 <<< 1816) 16, 517661019737235, 10454391826431739, 311943249738229, 6299831040068018⟩), (7,⟨rootFrom (F504*7) (2403853154 <<< 1818) 16, 480682747543159, 688781298165763, 11302949388769657, 16196254583486310⟩), (3,⟨rootFrom (F504*3) (3147382583 <<< 1817) 16, 119223409577001, 13025877211235987, 48687705139223, 5319425699118100⟩), (21,⟨rootFrom (F504*21) (4163595797 <<< 1818) 16, 803333767106935, 13033457521082186, 722763736984601, 11726272253800911⟩), (2,⟨rootFrom (F504*2) (2569827118 <<< 1817) 16, 73721687051689, 13863731988422672, 14167070217282, 2664188414677127⟩), (14,⟨rootFrom (F504*14) (3399561733 <<< 1818) 16, 9233928769566845, 9534799341291827, 8976683363146853, 9269172066824694⟩), (6,⟨rootFrom (F504*6) (2225535567 <<< 1818) 16, 5366548832472112, 8503300441683607, 6538200883166839, 10359783949275681⟩), (42,⟨rootFrom (F504*42) (2944106822 <<< 1819) 16, 8073991916019927, 14828747271969949, 3350635721168044, 6153799858413565⟩)]
private theorem check504 : (certs504.all fun (r,w) => w.check (F504*r) S504) = true := by decide +kernel
private theorem sBound504 : T504 < (S504+1)^2 := by decide +kernel
private theorem matches504 : (certs504.map Prod.fst) = cores (exps504.map Prod.fst) := by decide +kernel
private theorem T_eq_504 : divProd 504 = T504 := by decide +kernel
private theorem fact_504_checked : F504*T504 = factorial 504 := by
  change F504*T504 = factFrom 1 0 (500+4)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_504 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 504) : factorial 504/Q+1 ≠ y^2 := by
  rw [T_eq_504] at hd
  exact exclude exps504 certs504 fact_504_checked (by decide +kernel) (by decide +kernel)
    sBound504 matches504 check504 hQ hd
#print axioms exclude_504
private def F505 : Nat := 0x4ceb429e8e4fbae3e8511975f493a5ecd27856afdafd8f9729e9554d9ae5da552827d1bd69ae89776a3e953bc0d6c51b665ae433a461f9a75353504e6836fed3351c0e082bad5ec1b6c330fbaa09890c50faa7261139539157a0a7f56136791007f7b088f1052fa63b3bbe94c0f3e0115e4351b6f5cc6842cbfc47fd1f9ea7e4662bc90377b8755788a6858052f373779580805ac38b0762d519589d6efac943e1d28f7ca8ae51069fb4703a050179a962f3f397231ecfe4bda3a914f12180a1cffa9e52c31179cdd4dd655f55ed6fe7cf8042ce9e01c679281a8216163f26cd237023df2e2bdaf931091dc01869115717b421595fc229ba778ac9ce1deee1dfe1954c4a2ecd093c67869311bb5c969c65b2a31a214d00e47912519993c1ad0d0bbdb487cd6d88840caff91f66b05ad16f7211608c3926dd1508cdf93d6bca500321f00f292f16a73383e1aea5e19c919f0208069514d646a1f526f5254e60fab696d956726de35c9caf48b2e684ee2941c72921c5d6c79101b99a4cc1128ce9765905902aa38bc076ea4376479855046c1528c5883bc688d58ea131c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T505 : Nat := 255025
private def S505 : Nat := 505
private def exps505 : List (Nat × Nat) := [(5, 2), (101, 2)]
private def certs505 : List (Nat × Gap) := [(1,⟨rootFrom (F505*1) (2354272078 <<< 1866) 16, 415, 476, 381, 437⟩), (101,⟨rootFrom (F505*101) (2957517695 <<< 1869) 16, 51, 82, 283, 455⟩), (5,⟨rootFrom (F505*5) (2632156202 <<< 1867) 16, 487, 504, 86, 89⟩), (505,⟨rootFrom (F505*505) (3306605306 <<< 1870) 16, 19, 303, 18, 287⟩)]
private theorem check505 : (certs505.all fun (r,w) => w.check (F505*r) S505) = true := by decide +kernel
private theorem sBound505 : T505 < (S505+1)^2 := by decide +kernel
private theorem matches505 : (certs505.map Prod.fst) = cores (exps505.map Prod.fst) := by decide +kernel
private theorem T_eq_505 : divProd 505 = T505 := by decide +kernel
private theorem fact_505_checked : F505*T505 = factorial 505 := by
  change F505*T505 = factFrom 1 0 (500+5)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_505 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 505) : factorial 505/Q+1 ≠ y^2 := by
  rw [T_eq_505] at hd
  exact exclude exps505 certs505 fact_505_checked (by decide +kernel) (by decide +kernel)
    sBound505 matches505 check505 hQ hd
#print axioms exclude_505
private def F506 : Nat := 0x26c309e4a4fb7c4b3e8ebaf0633e5c5d20b7e568785e0ef2f5f94d0d085bd627c28c91414fca1d486316d6ebea5cddb723e38eb52467df7fd9e67e06ae45c429b2b4b1236dfffea9307c88855ccfa86ff7752a85d717cf17d0a20ed5e6a2e79701f36d89a87291ba5fbcec798916e24e7cbbd88ecd073b2975cf910de7ca2af4bd67b895156dc4f6578bca84e88ddc07d3403fdf1854fe564a3552f2333e95b2ac10f90eda4441b50b2e5e60bd39ddfc7ae7f4221ecdc8d2630c4e2aa890e05ed8ccd2887bc214d886266d8b4fdcf0d0c840e5c9c90eff6b35270cd667fe970f03e09471eeb37528cee2af63ac2134f5f583344c443405b8d0270454722d9be705f9e6aeb2348ff5b8ad75f2c84b4364873588a3566add88767c103ad5287f5b2759445955f6957369a21d7197c711c61cf53a4b7d37de669df4acf0aad246688e14daea99a38cab298c59832f3df8dcbd70ae0a8ac8791517944cfd337bc2e4880804b95afdce05d98d20c2e66328008511b2d96e7640418b732f5443758bba5f95110b301ebe2551ce560e1138b5112c21b7e5e8cff5be61230a58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T506 : Nat := 65554433296
private def S506 : Nat := 256036
private def exps506 : List (Nat × Nat) := [(2, 4), (11, 4), (23, 4)]
private def certs506 : List (Nat × Gap) := [(1,⟨rootFrom (F506*1) (3342506289 <<< 1861) 16, 66353, 77447, 178933, 208850⟩), (23,⟨rootFrom (F506*23) (4007524256 <<< 1863) 16, 71354, 256035, 17, 61⟩), (11,⟨rootFrom (F506*11) (2771459805 <<< 1863) 16, 76231, 148846, 59176, 115545⟩), (253,⟨rootFrom (F506*253) (3322863574 <<< 1865) 16, 147491, 208463, 56694, 80131⟩), (2,⟨rootFrom (F506*2) (2363508863 <<< 1862) 16, 9754, 34781, 71385, 254546⟩), (46,⟨rootFrom (F506*46) (2833747578 <<< 1864) 16, 115101, 238747, 61477, 127518⟩), (22,⟨rootFrom (F506*22) (3919436043 <<< 1863) 16, 129646, 236497, 14395, 26259⟩), (506,⟨rootFrom (F506*506) (2349619366 <<< 1866) 16, 17176, 26077, 162733, 247065⟩)]
private theorem check506 : (certs506.all fun (r,w) => w.check (F506*r) S506) = true := by decide +kernel
private theorem sBound506 : T506 < (S506+1)^2 := by decide +kernel
private theorem matches506 : (certs506.map Prod.fst) = cores (exps506.map Prod.fst) := by decide +kernel
private theorem T_eq_506 : divProd 506 = T506 := by decide +kernel
private theorem fact_506_checked : F506*T506 = factorial 506 := by
  change F506*T506 = factFrom 1 0 (500+6)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_506 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 506) : factorial 506/Q+1 ≠ y^2 := by
  rw [T_eq_506] at hd
  exact exclude exps506 certs506 fact_506_checked (by decide +kernel) (by decide +kernel)
    sBound506 matches506 check506 hQ hd
#print axioms exclude_506
private def F507 : Nat := 0x96d68b0a4a84f40d788dda9af6ea7ab15226f5c85a49705b4ee6c128e59916cd15034fa20ca1dc8bb14af9dc56dada28280aa2350210b221191c6a2ff94be6817876b39dfe65b8bb066bb02eb603df5066c71a407bd86c219853749c0b42841cf54d854ae2f3fbaee2bfb08df38ba4a37d4c0e235ef359b6e740c8675da8b70216a0b371a5fe45f7e24a94adc1766d54e97921963fdd317be85d98e8dfee4b7edfe041aeb4e30f544056fe0add05b156d60e791f5b97eda5f52e4a98d84fca3007ca7d6c487608688ac113e53b9eaac9add99a98114924354d454b6999d1e6b86ad6eabbfcc21217379f36e6b5b01ea8c46aa09cda9e1f64a8ca960f5776a19245e4825a199cd9bf8bce8e5f0644f75c61bd2400aedba918d38da96c52a7c4b77309857d5d432ac8ed37e1a500b8ef8847d6fcf90105e24dd2ea97d77c92a0beadf6202636cd850654af30e0dc2f99375a2095eea71bd8b9821a068bf283560133ad3ba4ccb318c3767317699fec74d23ed9b8b11c6a9cff01ffb759d56c6cee761f88bd0f7c4c898ed7d5c578bd674d14bbe2a9adadf6cb96f3a0b8f980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T507 : Nat := 130323843
private def S507 : Nat := 11415
private def exps507 : List (Nat × Nat) := [(3, 3), (13, 6)]
private def certs507 : List (Nat × Gap) := [(1,⟨rootFrom (F507*1) (3296820837 <<< 1870) 16, 496, 9053, 373, 6808⟩), (13,⟨rootFrom (F507*13) (2971714143 <<< 1872) 16, 635, 2639, 2354, 9783⟩), (3,⟨rootFrom (F507*3) (2855130597 <<< 1871) 16, 3890, 5089, 4899, 6409⟩), (39,⟨rootFrom (F507*39) (2573579941 <<< 1873) 16, 7841, 10039, 1245, 1594⟩)]
private theorem check507 : (certs507.all fun (r,w) => w.check (F507*r) S507) = true := by decide +kernel
private theorem sBound507 : T507 < (S507+1)^2 := by decide +kernel
private theorem matches507 : (certs507.map Prod.fst) = cores (exps507.map Prod.fst) := by decide +kernel
private theorem T_eq_507 : divProd 507 = T507 := by decide +kernel
private theorem fact_507_checked : F507*T507 = factorial 507 := by
  change F507*T507 = factFrom 1 0 (500+7)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_507 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 507) : factorial 507/Q+1 ≠ y^2 := by
  rw [T_eq_507] at hd
  exact exclude exps507 certs507 fact_507_checked (by decide +kernel) (by decide +kernel)
    sBound507 matches507 check507 hQ hd
#print axioms exclude_507
private def F508 : Nat := 0x1298e1c2ae315d19e5f3d61c8a9a4e5eb2f0c7c5721cbbfad79c81fcab1c3e1a10a731b6648d4be7d3a71d7c3a6f2a3c1291ceacbe3d913ae3a0a0d8dfac019560dd158402ccdb9ec8677712f517c2507e02e3fdc2c2cf21779fcc6eceec30d849006c0970c63e428adf04d1d4d0efb4c7d1d0cca2a4b8d8259ea52f5eb57d750eaccd3c2899d253268f212b50abb4d860a6d4b6b94ca059ae298b7f17a1261e187993476b539cec46ecab6c6efd01b50f4729325a49cab6d3c47f5a37a15ddefe799ad02760895fa59a79fd946dbddd03a5ddc01233ee6028d51e9bf2fe6c08ba057bec3afc736afeda4445eab45472bf677b25fbcbfe80cca921b8bca34eaf8a0024c2953ac257bb754d1493f0d6f584e6eff6d7b239d03c26f6f58365ffddbf4d4f1b595e23307b8c3603f4e020fffd60a558539e763454d1f1e238978160fbc3c086d2d92f1a683cda71dabea2fa26323f86b9b540b4b3e58da6a394087f8a902219a2ac63f369a6086b32295215a90658eedcdd112b7a23c86127d8ac0660266fc804871a5f9a6d45e1943a61405efd6bf6be070b7c5a1f27fbee6bac8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T508 : Nat := 131096512
private def S508 : Nat := 11449
private def exps508 : List (Nat × Nat) := [(2, 6), (127, 3)]
private def certs508 : List (Nat × Gap) := [(1,⟨rootFrom (F508*1) (2315227087 <<< 1875) 16, 4137, 7423, 2980, 5347⟩), (127,⟨rootFrom (F508*127) (3261410524 <<< 1878) 16, 8209, 11236, 1478, 2023⟩), (2,⟨rootFrom (F508*2) (3274225546 <<< 1875) 16, 1281, 1352, 9815, 10359⟩), (254,⟨rootFrom (F508*254) (2306165498 <<< 1879) 16, 2087, 5000, 3747, 8977⟩)]
private theorem check508 : (certs508.all fun (r,w) => w.check (F508*r) S508) = true := by decide +kernel
private theorem sBound508 : T508 < (S508+1)^2 := by decide +kernel
private theorem matches508 : (certs508.map Prod.fst) = cores (exps508.map Prod.fst) := by decide +kernel
private theorem T_eq_508 : divProd 508 = T508 := by decide +kernel
private theorem fact_508_checked : F508*T508 = factorial 508 := by
  change F508*T508 = factFrom 1 0 (500+8)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_508 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 508) : factorial 508/Q+1 ≠ y^2 := by
  rw [T_eq_508] at hd
  exact exclude exps508 certs508 fact_508_checked (by decide +kernel) (by decide +kernel)
    sBound508 matches508 check508 hQ hd
#print axioms exclude_508
theorem band_499_509 {n Q y : Nat} (lo : 499 ≤ n) (hi : n < 509) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn499 : n=499
  · subst n; exact exclude_499 hQ hd
  by_cases hn500 : n=500
  · subst n; exact exclude_500 hQ hd
  by_cases hn501 : n=501
  · subst n; exact exclude_501 hQ hd
  by_cases hn502 : n=502
  · subst n; exact exclude_502 hQ hd
  by_cases hn503 : n=503
  · subst n; exact exclude_503 hQ hd
  by_cases hn504 : n=504
  · subst n; exact exclude_504 hQ hd
  by_cases hn505 : n=505
  · subst n; exact exclude_505 hQ hd
  by_cases hn506 : n=506
  · subst n; exact exclude_506 hQ hd
  by_cases hn507 : n=507
  · subst n; exact exclude_507 hQ hd
  by_cases hn508 : n=508
  · subst n; exact exclude_508 hQ hd
  omega
end KihelFarey
