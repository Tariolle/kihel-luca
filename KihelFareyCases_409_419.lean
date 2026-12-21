module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F409 : Nat := 0xa7fd0b2556d712a2aada8f685e333e490aa3fbb3fabe9666120de4053285c73ae7a8abe8ee0ce6ea9ada98b93e036c06f263ac76c21472fe246f14436530cca13dc9305b3e550ba9d83080a998a02cdd8a7e7ea310a172b58607387afb9d31b1efd7ed447d8efd61fe08716c99beef39c6cd06b88535ec913ca345ff127d03187e8296d9f37e068817b9e1253b8f72c2fd33ea7cff3a1776a5ff091ddcf8678074ebc035d68974fddb99e8b53eff22bfad4940ae3834dea38ea22c1ec57fa5a29bf78e05486015936cc8267de1098cfb5eb89892d0394725e47cdc1ee269c1135abaeee87fae6fc89ca97c7210e734270b88006ac1e8bee5d7de925ce3707082aa82ce90918db1d65c749a6bd1f2c301de9be5f7b6318249adb288c4e32b2b2b2ab5ca6d774ea85300b9bf8a9335bf841075fcf60e497fda7efaeb7a40dc3900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T409 : Nat := 409
private def S409 : Nat := 20
private def exps409 : List (Nat × Nat) := [(409, 1)]
private def certs409 : List (Nat × Gap) := [(1,⟨rootFrom (F409*1) (3479201580 <<< 1446) 16, 3, 4, 13, 17⟩), (409,⟨rootFrom (F409*409) (2198828045 <<< 1451) 16, 5, 17, 3, 10⟩)]
private theorem check409 : (certs409.all fun (r,w) => w.check (F409*r) S409) = true := by decide +kernel
private theorem sBound409 : T409 < (S409+1)^2 := by decide +kernel
private theorem matches409 : (certs409.map Prod.fst) = cores (exps409.map Prod.fst) := by decide +kernel
private theorem T_eq_409 : divProd 409 = T409 := by decide +kernel
private theorem fact_409_checked : F409*T409 = factorial 409 := by
  change F409*T409 = factFrom 1 0 (400+9)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_409 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 409) : factorial 409/Q+1 ≠ y^2 := by
  rw [T_eq_409] at hd
  exact exclude exps409 certs409 fact_409_checked (by decide +kernel) (by decide +kernel)
    sBound409 matches409 check409 hQ hd
#print axioms exclude_409
private def F410 : Nat := 0x415530a3fa8465f11de420891e811f1ee171a3519d79421614416ad46c9a67bddf1868d71cfe73ace5c923feb02e4cf53c95ce38ecb7204e2a760bed1dbcca69569c2ae83e50a34e90444ba799d2bc8ca385aad4682f7eaf0ef9a738ce697930d520d1371a720730f9842767938364287782ae8a517fc3be8ace818ad6b688919baa4b9cf79fbae933e3922af5219f771f93adf354f73cfe7acd898c364803a9eb1ab7c5dca5501dfe7eb4a3ff35f451f0812bc844022db58602b27e169093de64d339ea24bb138026b4632abb01735a54c768b1c3c3159b09d30728babb58c527ab20140f15dc13990163bf5da52a151e79769970e4383f143bf05609b56fbc963d55694eb9e7609080e7f519e2947ee79ef55d210c11eff6889f54e835056869b55001f444ee335fdab4ce7689fd7e3041dd1c9f951bf9b040f88ce9a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T410 : Nat := 28257610000
private def S410 : Nat := 168100
private def exps410 : List (Nat × Nat) := [(2, 4), (5, 4), (41, 4)]
private def certs410 : List (Nat × Gap) := [(1,⟨rootFrom (F410*1) (2169728662 <<< 1438) 16, 73188, 108601, 68881, 102210⟩), (41,⟨rootFrom (F410*41) (3473260546 <<< 1440) 16, 10337, 60576, 28559, 167359⟩), (5,⟨rootFrom (F410*5) (2425830391 <<< 1439) 16, 56733, 128161, 39217, 88592⟩), (205,⟨rootFrom (F410*205) (3883223343 <<< 1441) 16, 154649, 166403, 116217, 125050⟩), (2,⟨rootFrom (F410*2) (3068459701 <<< 1438) 16, 6559, 138944, 2346, 49697⟩), (82,⟨rootFrom (F410*82) (2455966085 <<< 1441) 16, 39094, 68637, 61013, 107120⟩), (10,⟨rootFrom (F410*10) (3430642239 <<< 1439) 16, 1679, 108760, 1876, 121521⟩), (410,⟨rootFrom (F410*410) (2745853559 <<< 1442) 16, 98359, 104938, 66679, 71139⟩)]
private theorem check410 : (certs410.all fun (r,w) => w.check (F410*r) S410) = true := by decide +kernel
private theorem sBound410 : T410 < (S410+1)^2 := by decide +kernel
private theorem matches410 : (certs410.map Prod.fst) = cores (exps410.map Prod.fst) := by decide +kernel
private theorem T_eq_410 : divProd 410 = T410 := by decide +kernel
private theorem fact_410_checked : F410*T410 = factorial 410 := by
  change F410*T410 = factFrom 1 0 (400+10)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_410 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 410) : factorial 410/Q+1 ≠ y^2 := by
  rw [T_eq_410] at hd
  exact exclude exps410 certs410 fact_410_checked (by decide +kernel) (by decide +kernel)
    sBound410 matches410 check410 hQ hd
#print axioms exclude_410
private def F411 : Nat := 0x10bbc1b08b3ca3b394255e1c3fa7458acbb8865c8c49165afab66ed4900ea5c2b49832efcb100d0dd4af9fd12044cb952d68bd47f6f008fe50dcb72b92297dcca263be772d28f47bb7eed0787c1cb8b8dc1b72914a820388e975ddf7b3f45c6e05d307ba4c10baef52cb813052abd0f48fb9514aea3378b24075ce1c5acb3bf19686bcc58296d999f1e88bb0efc2a93245d181e836934b2546480526600f588bbed6b9b17d468b0b5ef0cafe8d84cc4bfb52a79adf52be4695f813fab92b2f546160e0145cd2a25f7edfdba6d5c9e59bfa20db4ff20131cd2fc51377bb6d0ed659110b63bebec414a86f543e8c5e37b9ecb12f327f77842f8db700e6fbb34ad520ad21ee8edf949d725540ebc0b736fc295e3157a9106b88c857b1162796977ad3da44fbf3685dcf6000fbf6da6589da7c9fb58581904bdf92bddb7edef031c4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T411 : Nat := 168921
private def S411 : Nat := 411
private def exps411 : List (Nat × Nat) := [(3, 2), (137, 2)]
private def certs411 : List (Nat × Gap) := [(1,⟨rootFrom (F411*1) (2196151443 <<< 1451) 16, 19, 20, 381, 401⟩), (137,⟨rootFrom (F411*137) (3213161699 <<< 1454) 16, 10, 89, 39, 347⟩), (3,⟨rootFrom (F411*3) (3803845879 <<< 1451) 16, 95, 404, 4, 17⟩), (411,⟨rootFrom (F411*411) (2782679658 <<< 1455) 16, 61, 172, 133, 375⟩)]
private theorem check411 : (certs411.all fun (r,w) => w.check (F411*r) S411) = true := by decide +kernel
private theorem sBound411 : T411 < (S411+1)^2 := by decide +kernel
private theorem matches411 : (certs411.map Prod.fst) = cores (exps411.map Prod.fst) := by decide +kernel
private theorem T_eq_411 : divProd 411 = T411 := by decide +kernel
private theorem fact_411_checked : F411*T411 = factorial 411 := by
  change F411*T411 = factFrom 1 0 (400+11)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_411 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 411) : factorial 411/Q+1 ≠ y^2 := by
  rw [T_eq_411] at hd
  exact exclude exps411 certs411 fact_411_checked (by decide +kernel) (by decide +kernel)
    sBound411 matches411 check411 hQ hd
#print axioms exclude_411
private def F412 : Nat := 0x10a6fca5974120b7cac053c18c0ca9e65e798c0b57fbf7cbbe45992231c343ece0c603c49f5a8a71e9a52cc54feda3ebaa849dd388170ebdba72b3b7deace697bebeef5d297d25ef87ad719d0fc182089e9af561fe63fbc65a36510d05f1cb15937686205538127da23a44e46dd9f7dbc6ad8bf8aa9b5c22e8c6373b8f4406b0f5452879fbbcec63fe0e9871458a3a45937f24b3c680964d52e4e3d01651adb197994e8e3e91e7e8b16bd26854009a3b204eafeaaadb8ef40d5f54da909d9292056f0ad0628833bf383819bf268a0dbc8a5ab8da3741295e884c2db8209c9a0170b3acce0b141ab875373a9b21137b361d28835791befa127811a68d4df4cf781fc3eab58d93099d06efc2c2e41a277769b5d67d8515b9195d79850e9abfb9f5f286192e84ebcc57df58049caaeb77c8520c372c70b71ca4e4f3f51434f71c4afe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T412 : Nat := 69934528
private def S412 : Nat := 8362
private def exps412 : List (Nat × Nat) := [(2, 6), (103, 3)]
private def certs412 : List (Nat × Gap) := [(1,⟨rootFrom (F412*1) (2190820978 <<< 1451) 16, 2945, 7753, 362, 953⟩), (103,⟨rootFrom (F412*103) (2779300568 <<< 1454) 16, 52, 301, 1437, 8318⟩), (2,⟨rootFrom (F412*2) (3098288740 <<< 1451) 16, 3958, 6963, 2467, 4340⟩), (206,⟨rootFrom (F412*206) (3930524557 <<< 1454) 16, 6526, 8231, 111, 140⟩)]
private theorem check412 : (certs412.all fun (r,w) => w.check (F412*r) S412) = true := by decide +kernel
private theorem sBound412 : T412 < (S412+1)^2 := by decide +kernel
private theorem matches412 : (certs412.map Prod.fst) = cores (exps412.map Prod.fst) := by decide +kernel
private theorem T_eq_412 : divProd 412 = T412 := by decide +kernel
private theorem fact_412_checked : F412*T412 = factorial 412 := by
  change F412*T412 = factFrom 1 0 (400+12)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_412 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 412) : factorial 412/Q+1 ≠ y^2 := by
  rw [T_eq_412] at hd
  exact exclude exps412 certs412 fact_412_checked (by decide +kernel) (by decide +kernel)
    sBound412 matches412 check412 hQ hd
#print axioms exclude_412
private def F413 : Nat := 0x2b06c69eb4ca8e0fdcedab0b6cc322783301e9445f7a86b7a086c8bc7a31ad482da34b7255b6c9f3d5945c140c708375cd63ad63cba77716281423e21761cbbe75deab4c009ecc2f6d25c3d6d4683521572108d6211e65f8b52f572b836f185be94ccb592a6d7914529a035add89c3585fffcc97860848429bbd7e99d2ef87c68f661f4c2a67c881b238c8913fd8ec976859c47e55b0d2afe23cfca9b36bdf1c98a33c6cf0645b2589784319bf603f29c0caac8addb0f2e2498357b50c7ddea8d866ddbd15f096a12b42b3a72cff764423874165586d69877a9e96e0da3bd0f24d1cf6c7a9ea0bc01af4ba3a0a2878988dfd5ce899a816761b54501b4f3e1782090dcd5829f303a920cbda43ad7abe01bba525bb18a873252e0db36aaabaf1a7f4f1a6c412144c4da2770cd4ef0346bbe0b2cbdbd2e1320087654ae5efcb60798e2e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T413 : Nat := 170569
private def S413 : Nat := 413
private def exps413 : List (Nat × Nat) := [(7, 2), (59, 2)]
private def certs413 : List (Nat × Gap) := [(1,⟨rootFrom (F413*1) (3521581338 <<< 1459) 16, 13, 249, 20, 383⟩), (59,⟨rootFrom (F413*59) (3381222440 <<< 1462) 16, 349, 358, 194, 199⟩), (7,⟨rootFrom (F413*7) (2329307110 <<< 1461) 16, 41, 59, 262, 377⟩), (413,⟨rootFrom (F413*413) (2236468426 <<< 1464) 16, 118, 335, 31, 88⟩)]
private theorem check413 : (certs413.all fun (r,w) => w.check (F413*r) S413) = true := by decide +kernel
private theorem sBound413 : T413 < (S413+1)^2 := by decide +kernel
private theorem matches413 : (certs413.map Prod.fst) = cores (exps413.map Prod.fst) := by decide +kernel
private theorem T_eq_413 : divProd 413 = T413 := by decide +kernel
private theorem fact_413_checked : F413*T413 = factorial 413 := by
  change F413*T413 = factFrom 1 0 (400+13)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_413 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 413) : factorial 413/Q+1 ≠ y^2 := by
  rw [T_eq_413] at hd
  exact exclude exps413 certs413 fact_413_checked (by decide +kernel) (by decide +kernel)
    sBound413 matches413 check413 hQ hd
#print axioms exclude_413
private def F414 : Nat := 0xa1fc14ca291ae3e61af97355c372d68f5dc9585130f17405761350ddbc06d57e1275e5f1a2ac5700515d68287ac235aafd66b056c0d09552874e97a18ba2a2a4e63ef76afabb1581f9f893e1df20662f5ecd79c2c1f2395b79dcaaa6c9255add7f469007f5aac3adbef872cb4e4debec9ac68834cb97e35a469215f8521d554700318f3ef95dc781b946755e6ab86a7533a1ea6a0f29ed5afb32271495910498dd5c208464d6941e83da69fe0eb5c2603ccbcc92c3f2c01a998934c8b9ddd1ec524a51b15938c12f8ec94f54084bb0acc12111cc69dbb9c17b681c8696cc4d76c6ec4dce68dcb578b8a31e205b5e61462f0aae1895a0b2ad8226f0149276cfc3c84d30dc4f4b102226efcc430fab3e725014acd5acc814b666241ca4dc71e8f357e78ab65bda716f036536587a7dfc931adcd7f60eb1c6fbd60947da87ea0ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T414 : Nat := 5035029816707136
private def S414 : Nat := 70957944
private def exps414 : List (Nat × Nat) := [(2, 6), (3, 12), (23, 6)]
private def certs414 : List (Nat × Gap) := [(1,⟨rootFrom (F414*1) (3416464137 <<< 1446) 16, 17917859, 30530893, 32590685, 55532456⟩), (23,⟨rootFrom (F414*23) (4096196601 <<< 1448) 16, 11424301, 61257144, 4622116, 24783803⟩), (3,⟨rootFrom (F414*3) (2958744733 <<< 1447) 16, 716135, 4873857, 10076343, 68577370⟩), (69,⟨rootFrom (F414*69) (3547410315 <<< 1449) 16, 49075711, 60751554, 10545157, 13054007⟩), (2,⟨rootFrom (F414*2) (2415804959 <<< 1447) 16, 15872593, 24692325, 30437214, 47349893⟩), (46,⟨rootFrom (F414*46) (2896448394 <<< 1449) 16, 2830697, 5414129, 36478665, 69770872⟩), (6,⟨rootFrom (F414*6) (4184296929 <<< 1447) 16, 5919166, 8661127, 47687349, 69777767⟩), (138,⟨rootFrom (F414*138) (2508397890 <<< 1450) 16, 5671128, 38365247, 7817111, 52882847⟩)]
private theorem check414 : (certs414.all fun (r,w) => w.check (F414*r) S414) = true := by decide +kernel
private theorem sBound414 : T414 < (S414+1)^2 := by decide +kernel
private theorem matches414 : (certs414.map Prod.fst) = cores (exps414.map Prod.fst) := by decide +kernel
private theorem T_eq_414 : divProd 414 = T414 := by decide +kernel
private theorem fact_414_checked : F414*T414 = factorial 414 := by
  change F414*T414 = factFrom 1 0 (400+14)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_414 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 414) : factorial 414/Q+1 ≠ y^2 := by
  rw [T_eq_414] at hd
  exact exclude exps414 certs414 fact_414_checked (by decide +kernel) (by decide +kernel)
    sBound414 matches414 check414 hQ hd
#print axioms exclude_414
private def F415 : Nat := 0x6fb6d15c7a2b93ae8b953de92085bb8fa46755d1dcefc6238dda1fe8b498953a365d36cb1b02f28262f265690056d4bdb118ba7b95dc790438fbdd12cff9028725785188457137f121949a3f1ca065332a3024d6241e7b8655344b0ec0f670f008f2c8a298eb0344743f88d8c46041f0e797966fde1479da99967a5c674b67deef0f9ce9bca1d0d899fa218acf79818a2b13b19fe205c05e238cb1d8428386004f7f93b5ed786ec4975ee11592bbd6b696f87fe91fd70a5d27c4545423f4c323572e31ecb3c8e1343e5a4efc6abbfa49373bb5346a230174eb4b2d0652ffdb34e4c9e09fb3f42e9f2072987f271ae4860493a61e97866a424c9a3e806bb86a927123a3b68e2d55ce7364407f82dc549f74671e23f87b052023bb90863c9ad73d670336192752d817baf7bb1c47c85c1b74557c6fb7cc7fd87a85328bfb7c94d3e4f5ce95000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T415 : Nat := 172225
private def S415 : Nat := 415
private def exps415 : List (Nat × Nat) := [(5, 2), (83, 2)]
private def certs415 : List (Nat × Gap) := [(1,⟨rootFrom (F415*1) (2837226036 <<< 1468) 16, 140, 151, 331, 357⟩), (83,⟨rootFrom (F415*83) (3231044919 <<< 1471) 16, 3, 322, 1, 107⟩), (5,⟨rootFrom (F415*5) (3172115142 <<< 1469) 16, 14, 29, 197, 408⟩), (415,⟨rootFrom (F415*415) (3612418039 <<< 1472) 16, 16, 225, 17, 239⟩)]
private theorem check415 : (certs415.all fun (r,w) => w.check (F415*r) S415) = true := by decide +kernel
private theorem sBound415 : T415 < (S415+1)^2 := by decide +kernel
private theorem matches415 : (certs415.map Prod.fst) = cores (exps415.map Prod.fst) := by decide +kernel
private theorem T_eq_415 : divProd 415 = T415 := by decide +kernel
private theorem fact_415_checked : F415*T415 = factorial 415 := by
  change F415*T415 = factFrom 1 0 (400+15)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_415 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 415) : factorial 415/Q+1 ≠ y^2 := by
  rw [T_eq_415] at hd
  exact exclude exps415 certs415 fact_415_checked (by decide +kernel) (by decide +kernel)
    sBound415 matches415 check415 hQ hd
#print axioms exclude_415
private def F416 : Nat := 0x19e8cf349dc3f5f2eb633823628d80bce76c959096c937ac9a1bc46aa7a30907d59e686e7c181809ad765d7ab7c7d392976d3ba80c0bd388e203857100712e2e1704cc77eef3cffbad617e81f21474da03e06dfc4a6981769d7662fee2ff6c1bf4b693b09eb0ceadfda59de834a13c12c0e04114b9c0e6dabe80bd7309a470e862518c2175da9a1356fd7b5c8427505698d58cf8f42affa6f6e7e0863c201b54201d433c799b594ecd2e16c3f400200e8e11bc3958b01d570ae42499c3739b2b2e009458075d5a059b5d52f20aa5cc1dccd8da67ae6a364b2c2740623afdffcd70a7f34574e7b2c51e01ceb01296e9e30f038aaa004a94c07283d5ad75b879f9a7e6a70552456bf5b01d260572bb06eac16e3f72f073b0bdb04e244834f34278afd8bf0644ffd258a9834623c8197bb3dfa3030f2b945dd5ab2129c158078fe60925fa2c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T416 : Nat := 5182746699759616
private def S416 : Nat := 71991296
private def exps416 : List (Nat × Nat) := [(2, 30), (13, 6)]
private def certs416 : List (Nat × Gap) := [(1,⟨rootFrom (F416*1) (2732742118 <<< 1455) 16, 8185227, 41629481, 13999058, 71198211⟩), (13,⟨rootFrom (F416*13) (2463260457 <<< 1457) 16, 34467117, 37701730, 33715921, 36880037⟩), (2,⟨rootFrom (F416*2) (3864680966 <<< 1455) 16, 9311689, 36206783, 12505923, 48626972⟩), (26,⟨rootFrom (F416*26) (3483576346 <<< 1457) 16, 42953331, 59073370, 12840742, 17659769⟩)]
private theorem check416 : (certs416.all fun (r,w) => w.check (F416*r) S416) = true := by decide +kernel
private theorem sBound416 : T416 < (S416+1)^2 := by decide +kernel
private theorem matches416 : (certs416.map Prod.fst) = cores (exps416.map Prod.fst) := by decide +kernel
private theorem T_eq_416 : divProd 416 = T416 := by decide +kernel
private theorem fact_416_checked : F416*T416 = factorial 416 := by
  change F416*T416 = factFrom 1 0 (400+16)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_416 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 416) : factorial 416/Q+1 ≠ y^2 := by
  rw [T_eq_416] at hd
  exact exclude exps416 certs416 fact_416_checked (by decide +kernel) (by decide +kernel)
    sBound416 matches416 check416 hQ hd
#print axioms exclude_416
private def F417 : Nat := 0x124dfe36480f3c1215cc5e6b4bcc01af37e8c52fb863cd37346d78a6993d6ef690ef0f073cc4e4c166cb24dd5e034721844f4120a355a329bca828ec77ea71e3760c872fe42c8c2e398e1167da7664bedb941a422bb3083d6ece7907cdc6d81541c6295f555a21cc325d2871acfa405f530e4950d6b802d31e10bd80c29c9ca7c0ee0d3b26d92b3a11a80100bf1b0a32d3e668a8c4486f12ee00f02fb9df36ca5fa9f5d28bec0032b263c91f2d0b5300aea28f43753fa6c10d8195c7650650ece7720fc45bcc74b45379f11fe9b7cafae3be322ab8e797615ba580d8673fa5d297814d32c3a7c454e34dc5ca12047d3419de6ef6abf47ac155304f0154032b86af5b9f1094d59d2c28a4abed06140caadf2b9eac1d57b6c66ad12f15b2fddebf12e0ce81a0eebda543bebd62f6aa5d12d6623058ad0f6b54167e0db3136531dad8bd1471d5620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T417 : Nat := 173889
private def S417 : Nat := 417
private def exps417 : List (Nat × Nat) := [(3, 2), (139, 2)]
private def certs417 : List (Nat × Gap) := [(1,⟨rootFrom (F417*1) (2296945603 <<< 1477) 16, 131, 283, 156, 337⟩), (139,⟨rootFrom (F417*139) (3385073659 <<< 1480) 16, 95, 326, 51, 175⟩), (3,⟨rootFrom (F417*3) (3978426486 <<< 1477) 16, 51, 226, 58, 257⟩), (417,⟨rootFrom (F417*417) (2931559782 <<< 1481) 16, 41, 390, 43, 409⟩)]
private theorem check417 : (certs417.all fun (r,w) => w.check (F417*r) S417) = true := by decide +kernel
private theorem sBound417 : T417 < (S417+1)^2 := by decide +kernel
private theorem matches417 : (certs417.map Prod.fst) = cores (exps417.map Prod.fst) := by decide +kernel
private theorem T_eq_417 : divProd 417 = T417 := by decide +kernel
private theorem fact_417_checked : F417*T417 = factorial 417 := by
  change F417*T417 = factFrom 1 0 (400+17)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_417 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 417) : factorial 417/Q+1 ≠ y^2 := by
  rw [T_eq_417] at hd
  exact exclude exps417 certs417 fact_417_checked (by decide +kernel) (by decide +kernel)
    sBound417 matches417 check417 hQ hd
#print axioms exclude_417
private def F418 : Nat := 0xb282ce3d44cbd347aef4cc0a7c08bdfb166dbe436b020a03f241cc366e76b34f26d4023a8398b1a0bb646141470399e649160e6ce7da163f2c75191d5716d91bbb055cadf5d4a1a59a02a35ce915d7a5eeb859a79d53f87db73ca8faf224489f8d2f5209811e44118cf43969dd40960a878b220f7692b9eeca38cd2eebd93cf1a7a8d27ca18e0fbcddbc10ee4075bda1b1ca98726961169cd94dccede119586db4dda1be2236c9536afc2b42a6ec5369a600d1f34301372d5d56dedbeb144e7da6e09225d53f43ae2514afbf10818f541b86c5188e20d5ac51dca221915ee2fe795a44fc200465b1ae23534578b479563217df61ddba997869313ba6a93571b412e608cf47494cd30fe4ca3a9ddb54388e9c497c5173b34c2afb1e5fd6284b44a64ecf309f351444fb91ae4a6f455c91009bb30f67da8034964cc1d8caaef65a10a2a62204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T418 : Nat := 30528476176
private def S418 : Nat := 174724
private def exps418 : List (Nat × Nat) := [(2, 4), (11, 4), (19, 4)]
private def certs418 : List (Nat × Gap) := [(1,⟨rootFrom (F418*1) (3586512268 <<< 1472) 16, 49359, 111578, 54506, 123213⟩), (19,⟨rootFrom (F418*19) (3908311134 <<< 1474) 16, 36165, 113906, 22751, 71657⟩), (11,⟨rootFrom (F418*11) (2973778875 <<< 1474) 16, 7825, 21192, 61678, 167039⟩), (209,⟨rootFrom (F418*209) (3240600399 <<< 1476) 16, 11829, 98093, 9563, 79302⟩), (2,⟨rootFrom (F418*2) (2536047146 <<< 1473) 16, 76673, 167480, 8251, 18023⟩), (38,⟨rootFrom (F418*38) (2763593306 <<< 1475) 16, 162, 50701, 421, 131760⟩), (22,⟨rootFrom (F418*22) (4205558417 <<< 1474) 16, 52211, 100208, 48779, 93621⟩), (418,⟨rootFrom (F418*418) (2291450518 <<< 1477) 16, 4225, 10266, 71711, 174245⟩)]
private theorem check418 : (certs418.all fun (r,w) => w.check (F418*r) S418) = true := by decide +kernel
private theorem sBound418 : T418 < (S418+1)^2 := by decide +kernel
private theorem matches418 : (certs418.map Prod.fst) = cores (exps418.map Prod.fst) := by decide +kernel
private theorem T_eq_418 : divProd 418 = T418 := by decide +kernel
private theorem fact_418_checked : F418*T418 = factorial 418 := by
  change F418*T418 = factFrom 1 0 (400+18)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_418 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 418) : factorial 418/Q+1 ≠ y^2 := by
  rw [T_eq_418] at hd
  exact exclude exps418 certs418 fact_418_checked (by decide +kernel) (by decide +kernel)
    sBound418 matches418 check418 hQ hd
#print axioms exclude_418
theorem band_409_419 {n Q y : Nat} (lo : 409 ≤ n) (hi : n < 419) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn409 : n=409
  · subst n; exact exclude_409 hQ hd
  by_cases hn410 : n=410
  · subst n; exact exclude_410 hQ hd
  by_cases hn411 : n=411
  · subst n; exact exclude_411 hQ hd
  by_cases hn412 : n=412
  · subst n; exact exclude_412 hQ hd
  by_cases hn413 : n=413
  · subst n; exact exclude_413 hQ hd
  by_cases hn414 : n=414
  · subst n; exact exclude_414 hQ hd
  by_cases hn415 : n=415
  · subst n; exact exclude_415 hQ hd
  by_cases hn416 : n=416
  · subst n; exact exclude_416 hQ hd
  by_cases hn417 : n=417
  · subst n; exact exclude_417 hQ hd
  by_cases hn418 : n=418
  · subst n; exact exclude_418 hQ hd
  omega
end KihelFarey
