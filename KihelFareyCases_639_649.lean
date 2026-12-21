module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F639 : Nat := 0xaaacdd41dffbffb1b1e463903a0800623e144789c1f42ff18ee7454003d448f9bf23fae8408ad25375f1d22b65b547d53779e282dd1a9bff6ac9a6e5c57af01ea1a82d304c835c7849a99ba196a5bf6bb39f902d3ddcb38dbdcca57a2fff09ca21bcaa53be48467e7c71595b7c18c7e5762af96cef44254f8f7f51a170f633e4bca33b2a16e6e5723b69fed2d74893653a7bc312ace8ac3786496923c815c9f04a571621264902fc657effbec44a96cde57fe7b8da1bb26a67373ce6bef2d45249b96e589a8aed33387768fbec3523b34dbfeaa2fda6d49082689ccf6a2ef2336fd7e18b3619d7f9f344b26fe8ad0db4f05a63e97dd30f19cde7485035d851bc59a2665a5dbc7653ad31c3677f90c3ea934ec2a24cc611dc562086b4c0f6e8b6e1f689a7c28527b0b36abdfa2c921943d1b5f2faaa7e2ed5820fabefaebb4f1fc413533bf14446cacb7568b8357b007aced6c697ab58a1174e0764002771113850f0822cb108038ab559c8018bf9fd7dbc003b62b4240b52e807a7586cd138d80681e72db2ae286d817129ee57f288a8c18c2ee71a1de45cdd7ebd3707020eb7704a8a8c94f2f556c0c2324939a22f4e2fbc20ba4ae96c545501626af5824120bc35e77072457b40320ddfa6cb0be8dcb719a759c9dcc056a6dd6f95b64865292830af72a11e52d0c75ae681e462368866f9c1c40440e958b675361aeef3dfb4a79815ae20eaefbe420184353da6294b0970ce187e08c2888eaaeb028a63720c705ce3f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T639 : Nat := 260917119
private def S639 : Nat := 16152
private def exps639 : List (Nat × Nat) := [(3, 6), (71, 3)]
private def certs639 : List (Nat × Gap) := [(1,⟨rootFrom (F639*1) (3506914308 <<< 2474) 16, 13346, 15063, 2635, 2974⟩), (71,⟨rootFrom (F639*71) (3693723150 <<< 2477) 16, 1994, 3753, 7119, 13399⟩), (3,⟨rootFrom (F639*3) (3037076879 <<< 2475) 16, 5442, 8083, 8197, 12175⟩), (213,⟨rootFrom (F639*213) (3198858082 <<< 2478) 16, 2300, 3107, 11443, 15458⟩)]
private theorem check639 : (certs639.all fun (r,w) => w.check (F639*r) S639) = true := by decide +kernel
private theorem sBound639 : T639 < (S639+1)^2 := by decide +kernel
private theorem matches639 : (certs639.map Prod.fst) = cores (exps639.map Prod.fst) := by decide +kernel
private theorem T_eq_639 : divProd 639 = T639 := by decide +kernel
private theorem fact_639_checked : F639*T639 = factorial 639 := by
  change F639*T639 = factFrom 1 0 (600+39)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_639 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 639) : factorial 639/Q+1 ≠ y^2 := by
  rw [T_eq_639] at hd
  exact exclude exps639 certs639 fact_639_checked (by decide +kernel) (by decide +kernel)
    sBound639 matches639 check639 hQ hd
#print axioms exclude_639
private def F640 : Nat := 0x4594d68218a3abf339f334316bb85f0017247d286c49879a99528e7780b85712e6197f8855bc6c5d27ace3f1b3ff105e62d224950ce4f1c98e81f4b3e1c64f482811a67c652a54e95b8481f3ad16de1496cd2641318e9b9774d35647d2580c001b257a3a8f2b9768c75726b3c6bf7461b0641c262b25f70291b89dc1929fedde2051d1c665e80434e064ce70c13157d446ada01c6a0bb27b59583481cd056cd4209ed5d779962d8199db89761e72cca0c7113c09034937b3080060aafc3e8cf509f97d21612635d8cbb62404854a9952e37ecd2cfa7e775345a4389db3af4879d3d04484837fe6f4790150735d884a2cf62196be3b687d824968e19f658e7d40b1767dff62125500b151e3535fe124de996313067a0bf223bd69171e61ce0624ae35ac8b09112d102467e231181ec96632676a7fe9770bdcb93113446a4fe63bb15ff8ca6c47aaebd246e62b0c28b299f97cb7aed1c080ad9123ed51773ba2c2c86ca5246498aed3bd62c7a538a153ae0e608148e62ab1f99abfec17a3cc0bc862569b8b20d96f918bbde691d7a9ff13cb9f14e3e0db75c544888c49207e0b89ce10b6a8f91d889cdb97dfb75c18318cf9e6a8aa2b0f3c95c1c63dd8d97bd015e88cd781662aeb2dbef378de4a2257587bff13306eada275138fb45b3cd592727203eaab49dbbde10a0022cde7fdfbb8e4c77b72d18ab4ca30e04ca29ee92202635a9a978bf289b07a306b2acb6463d51ec6736d28f1569ff6a4092e9af802ab06d413c4a940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T640 : Nat := 28147497671065600000000
private def S640 : Nat := 167772160000
private def exps640 : List (Nat × Nat) := [(2, 56), (5, 8)]
private def certs640 : List (Nat × Gap) := [(1,⟨rootFrom (F640*1) (2239166841 <<< 2456) 16, 81189997408, 131207420835, 28681813515, 46351359728⟩), (5,⟨rootFrom (F640*5) (2503464635 <<< 2457) 16, 130472848090, 151782108107, 30879368323, 35922689584⟩), (2,⟨rootFrom (F640*2) (3166660115 <<< 2456) 16, 119924623089, 166936081666, 3071923162, 4276142819⟩), (10,⟨rootFrom (F640*10) (3540433639 <<< 2457) 16, 94869965656, 103749482327, 126753586719, 138617305427⟩)]
private theorem check640 : (certs640.all fun (r,w) => w.check (F640*r) S640) = true := by decide +kernel
private theorem sBound640 : T640 < (S640+1)^2 := by decide +kernel
private theorem matches640 : (certs640.map Prod.fst) = cores (exps640.map Prod.fst) := by decide +kernel
private theorem T_eq_640 : divProd 640 = T640 := by decide +kernel
private theorem fact_640_checked : F640*T640 = factorial 640 := by
  change F640*T640 = factFrom 1 0 (600+40)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_640 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 640) : factorial 640/Q+1 ≠ y^2 := by
  rw [T_eq_640] at hd
  exact exclude exps640 certs640 fact_640_checked (by decide +kernel) (by decide +kernel)
    sBound640 matches640 check640 hQ hd
#print axioms exclude_640
private def F641 : Nat := 0x19ebcc9a5851ea72a08fbb4ab4620faf708f0b4a3cd99316c22398c3d18d240b81c5221203d8ecc222b38c8d32cad9fafa5a2ae9e0cd0298e301266eba20bc594851c5c4659fa1606bf45c996cd445a09d66c9f30fb831333fb0c9eb8ad265edf2dce1d0f445682433e915d25f2f42e8f39a063ac1c9514d06752d704c594928c46c1ce8c3c6eb1faaf31ba5f1ff4bc91ba9a6962fcb0e280a9a3f74f606683104cc2db7689ad7a13087103d074329fdf9b28a0c7747f0c277304482f86e850a997c8faaed20f0159c90f0fa495fe89eb870c4eaf44bb85f9ee0b7a9931fe17cc6ddad2359bd07e3851b32e66f19216a707ba6a80b517aa7f6ed04d38d512125e7702d5b710ac6679d5e8a828766f75836f6000694dba6deeb8bc80154e5440abe802da04e3364989c40ed5bc41d598cccd145a50942e5b4b48301be87c6f66baf2179a6780f0182c04e4296ebb441fb4348838d1d82618bb0a279549dfe00bfc61215b3ef03df3a4ff46e31cb28fcd46679f84f8e42ea1ba533a4c17538578870cec5ab27ff724b9145e106a6fe638ea1c609e42d6c3f572a3a2a7b2ead469840ca7accd1e7fe1c379fcb82ae7c410705992ae77f0119c4c5af13da92325b4646590638f3e5876b035b533016afdba80df6b787f60e19f5f366d3eb10594b91977c78a5f9f85ec3f735c99732df4e2bea85965b67a2971e15add1da81790727f1df40d8aa3ddce634bfdd2f41e39c9f04ea43a04b7d6a5240ad6f0deb31d9bdf27fe5a27e413014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T641 : Nat := 641
private def S641 : Nat := 25
private def exps641 : List (Nat × Nat) := [(641, 1)]
private def certs641 : List (Nat × Gap) := [(1,⟨rootFrom (F641*1) (2733357960 <<< 2493) 16, 1, 3, 8, 23⟩), (641,⟨rootFrom (F641*641) (2162596755 <<< 2498) 16, 20, 23, 7, 8⟩)]
private theorem check641 : (certs641.all fun (r,w) => w.check (F641*r) S641) = true := by decide +kernel
private theorem sBound641 : T641 < (S641+1)^2 := by decide +kernel
private theorem matches641 : (certs641.map Prod.fst) = cores (exps641.map Prod.fst) := by decide +kernel
private theorem T_eq_641 : divProd 641 = T641 := by decide +kernel
private theorem fact_641_checked : F641*T641 = factorial 641 := by
  change F641*T641 = factFrom 1 0 (600+41)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_641 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 641) : factorial 641/Q+1 ≠ y^2 := by
  rw [T_eq_641] at hd
  exact exclude exps641 certs641 fact_641_checked (by decide +kernel) (by decide +kernel)
    sBound641 matches641 check641 hQ hd
#print axioms exclude_641
private def F642 : Nat := 0x41d7ac470c0dd479ec81c60888aa330d7d559a82a38062d2d57af15366acc4b8cc5cf2918a7a4b8bc5207a2ccaa1b8c46fc7c409ecb62cc89edc28014bb24cf0b4bfd2478de42f8d806b4ca2f80268a540e98930df0b7a843a7a48eeea3cd0ed8b7b2f853c13df274127aae194e146415473d20dbdb3e3ba5993a5799398844b01c25a2f44c2c240fb058d5f7c34a49b9832368b3b5c2265976e351bae8dcc34362128199ed457ad9ebd32f90fa3e17a3c6f135979ffbf6e50f95c49526a711c5089b6123410ab5f683353f9626b68f28818bf188cc6bb0840f11f9683eb24bce625fb6a768e761a1b100d58256ac8df05096dd0127d94910e49724ec9dd5354ab29453405dd46d28f78118811a1624bde02483534baeac5b90d7b402a56edbbf4ff6ed224a335dab03dfd2c158b030d4a34dee903c1e28033152ce9073014d20246f7cda668820cb9f2f1fc26eadce1e9e1ab0182f1e462c94b629b693d142ac70097fea742c520ef9ed2dc0766b4b032abf458d7ea3b55031c9fd9a02bb9ea50b89349a3f252f6363f2ea2938634111ce871e26fe39fd6ed0b6e3d8c7f08041ab0e0152a611c48cbd9ce4e351d881a47234af1eb5b34bdd89d09cf65713693828a53d271cd502621e40257825dbb8478da7b89073d143cafdb8b41274769163cdefc20e6f79d1b579411414299a7053b5c34b0f4963ea358f3dda0b855dad5fdc94260f3a8cdf72316551f230e25978fe5b9ac8ce7d86e1cd0f1f0423e92a65a2aadca2e2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T642 : Nat := 169879162896
private def S642 : Nat := 412164
private def exps642 : List (Nat × Nat) := [(2, 4), (3, 4), (107, 4)]
private def certs642 : List (Nat × Gap) := [(1,⟨rootFrom (F642*1) (2178175878 <<< 2484) 16, 26587, 406774, 25089, 383855⟩), (107,⟨rootFrom (F642*107) (2816403310 <<< 2487) 16, 53183, 205181, 73249, 282596⟩), (3,⟨rootFrom (F642*3) (3772711288 <<< 2484) 16, 120589, 133811, 293173, 325318⟩), (321,⟨rootFrom (F642*321) (2439076814 <<< 2488) 16, 4685, 32217, 57833, 397696⟩), (2,⟨rootFrom (F642*2) (3080405868 <<< 2484) 16, 350990, 408427, 50543, 58814⟩), (214,⟨rootFrom (F642*214) (3982995758 <<< 2487) 16, 163135, 400287, 11073, 27170⟩), (6,⟨rootFrom (F642*6) (2667709736 <<< 2485) 16, 15601, 350427, 4231, 95036⟩), (642,⟨rootFrom (F642*642) (3449375509 <<< 2488) 16, 131547, 249217, 103573, 196220⟩)]
private theorem check642 : (certs642.all fun (r,w) => w.check (F642*r) S642) = true := by decide +kernel
private theorem sBound642 : T642 < (S642+1)^2 := by decide +kernel
private theorem matches642 : (certs642.map Prod.fst) = cores (exps642.map Prod.fst) := by decide +kernel
private theorem T_eq_642 : divProd 642 = T642 := by decide +kernel
private theorem fact_642_checked : F642*T642 = factorial 642 := by
  change F642*T642 = factFrom 1 0 (600+42)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_642 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 642) : factorial 642/Q+1 ≠ y^2 := by
  rw [T_eq_642] at hd
  exact exclude exps642 certs642 fact_642_checked (by decide +kernel) (by decide +kernel)
    sBound642 matches642 check642 hQ hd
#print axioms exclude_642
private def F643 : Nat := 0xa2c45b1ac6cb104e9c1bc9af0e432a4242a91882bfacb0d08e3c0a08cbdd66f089745efa634caa5ee26ab677b98b29592aff252beceb13690a9f7ed6969e02f41a5009fa47a8a91438a1c35e2011c4de97a02be7551b3861b0d51b4c1e0b3cb0725de1b1597bbbfa243e8458a85603044b779152004d2595cca6d7bd024b3f960fb6685fd32918f73030e202bc5e785fe8c600df5e47eafa8ae3a6ab6dc7274c9e0222a988c71e36577a7b8557944cb49d688d3e5b192adcfcf08494efffed4518dedb1aeb562dd194cb5a4d81b24ff078658d62e2d760d3dee34f06bea9d6a6c5b6866ad4452e833a1754545c6b2b86202551f380623854a8553da86f860a47c510b3b00b0a0aed2d7a617bb6401cf45bce231553c66c0c15ce117bec984a8bff4b5b80764c5293125aeaf394add40a5335ae745af1a3e9fee60a79e912e7e71b0a11a3c22f2a1a8990ebbf323c3bb9c4f45c9da1e66e896abb9a23c8bdb1b035be1b6b86c0ae3e6783f9da879775e9b323afab7e6c498e6c11137411123415ef6b43d5c8fed630674d6d0d07a7b022e7f04ea85f01929454569234d48f6a239807efae15a9e3f22b8055a6adaa974c19b5541af7ce67514ada688920b858887d488f44abf1af9f8669fb931cd571297afed15fac9d782019d0168030fed6b74ddd468f286f0b0044562dc47f1f991b5f79aaae21f8432e975d229733b47b616199436f02b0c91342072ee1f89b41bfc09b0d7991469c1a51c58c32c4775d27efb5ff71a30f51e7f628000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T643 : Nat := 643
private def S643 : Nat := 25
private def exps643 : List (Nat × Nat) := [(643, 1)]
private def certs643 : List (Nat × Gap) := [(1,⟨rootFrom (F643*1) (3424704294 <<< 2502) 16, 7, 24, 5, 17⟩), (643,⟨rootFrom (F643*643) (2713804676 <<< 2507) 16, 1, 5, 5, 24⟩)]
private theorem check643 : (certs643.all fun (r,w) => w.check (F643*r) S643) = true := by decide +kernel
private theorem sBound643 : T643 < (S643+1)^2 := by decide +kernel
private theorem matches643 : (certs643.map Prod.fst) = cores (exps643.map Prod.fst) := by decide +kernel
private theorem T_eq_643 : divProd 643 = T643 := by decide +kernel
private theorem fact_643_checked : F643*T643 = factorial 643 := by
  change F643*T643 = factFrom 1 0 (600+43)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_643 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 643) : factorial 643/Q+1 ≠ y^2 := by
  rw [T_eq_643] at hd
  exact exclude exps643 certs643 fact_643_checked (by decide +kernel) (by decide +kernel)
    sBound643 matches643 check643 hQ hd
#print axioms exclude_643
private def F644 : Nat := 0x40ed68c97ff29b67be01a5469c398a43c7284759b6fd831be6a69ed48ffd66c02e413e950f27c71a2ee3a12866f5ee8b62576007107f5b260faa384b9667b516aecfd6cfb45041333c9de525255e28d98409bc78bfec8f037f8cb77ddc7f38a6e68a643d7b0f6de8739a44cb2b779f18d09e212a8b483bf55a22703f0228442cff7827b8b0088425514045d9d259594bed053a262197b3006b1a13d2459fb4e4ab0e070758672b6b5111358cb4261e4bbb69f646c7b4e18830e7f9212bcef76afaec7eb6e59396e47bbfc1b6986dc2f438026cf30a63b2e928e38ae810ff4d0ecf9c9f6e936a583462c9d974305279d13ca5a7351247e4bb447b3cff1c3e436ac30e9a7a41b3c723da92fc363af82027fcfdd5d1c6f112987333c592e5c6190892b73dd5c1e029280a16d190ff10669acaff1c3278d81a48c78b2fc6410ba2657971a6349337ba9b48bc3f006ad3b83d98afc8c217d39961336a79e14257bcd1405f0871c6cf299162de06dc2c1b83fac1c7f86693a0ed7f8e3549a54900e782dfdbeac9932a804f6b85b3f88e3df6bb0ca6623e9ef34076d9f3a15fea435f27f98f2312173c50a8eab66da8d63db2771ccd11cc135d3ed71f13bbb27c04cf1de9b9d4bf02bd8058d57095b2f29bbda4cd6309d86c31ece0cddc9fe9d1e6018564306548903316621504f4c419c289cd982c174d9298abd6a4ab706e90a36c063c0fb13352a29a468a376bd53c72fe095b9a70542c700aeaa805ed7a25fc15cfec21a27d98bde0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T644 : Nat := 71337059553120256
private def S644 : Nat := 267089984
private def exps644 : List (Nat × Nat) := [(2, 12), (7, 6), (23, 6)]
private def certs644 : List (Nat × Gap) := [(1,⟨rootFrom (F644*1) (2162986548 <<< 2484) 16, 109116434, 235977753, 46123751, 99748303⟩), (23,⟨rootFrom (F644*23) (2593329767 <<< 2486) 16, 54317669, 55325821, 217776002, 221817989⟩), (7,⟨rootFrom (F644*7) (2861362247 <<< 2485) 16, 70487716, 88012837, 207531489, 259129337⟩), (161,⟨rootFrom (F644*161) (3430652816 <<< 2487) 16, 51677477, 117790749, 81326730, 185371597⟩), (2,⟨rootFrom (F644*2) (3058924911 <<< 2484) 16, 60256045, 158626506, 94689501, 249273989⟩), (46,⟨rootFrom (F644*46) (3667522128 <<< 2486) 16, 83073398, 86264935, 250202643, 259814998⟩), (14,⟨rootFrom (F644*14) (4046577296 <<< 2485) 16, 20313919, 82341787, 47266257, 191592182⟩), (322,⟨rootFrom (F644*322) (2425837870 <<< 2488) 16, 20466877, 199406792, 9350862, 91104539⟩)]
private theorem check644 : (certs644.all fun (r,w) => w.check (F644*r) S644) = true := by decide +kernel
private theorem sBound644 : T644 < (S644+1)^2 := by decide +kernel
private theorem matches644 : (certs644.map Prod.fst) = cores (exps644.map Prod.fst) := by decide +kernel
private theorem T_eq_644 : divProd 644 = T644 := by decide +kernel
private theorem fact_644_checked : F644*T644 = factorial 644 := by
  change F644*T644 = factFrom 1 0 (600+44)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_644 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 644) : factorial 644/Q+1 ≠ y^2 := by
  rw [T_eq_644] at hd
  exact exclude exps644 certs644 fact_644_checked (by decide +kernel) (by decide +kernel)
    sBound644 matches644 check644 hQ hd
#print axioms exclude_644
private def F645 : Nat := 0x404d4bcbdbd29e7d92135c22ae3767eabc94819956e1f15bc7965976d67aa6ab1ab0bacbaad04d4c4188314154408ee1c2530486c9cd5d5c801d5815ca3c533de567b5dab2a17d10ea2dedbd73cf684ef2b5668afbdecd8a70599ad1669955d15902de64cbc93895eeaa22fcd6561290eece9262cb632df4b900806dc7ebed8b56a47b4551bafc0862c3ce83c2c6e7abf170eeac96d0c6cbec7b2b2b2d519294e8e5aa0ec3d0776fa3adedfb8862044c2727fb6629a4d19cbea8b56e837024b2922f4e73e50c68d07dcaeeda45637f20e78579299205344fc8f412bc013290e5bfdf3866b628a5a5ddb0611572f88f9988cc7718ac5e1241e4fa44a119382c0ab5bbdd4f9da43543bbd3f591f66ecd7c60a6e326720c06e8c092f221a0500b058b0a2662fc1f20f727358a2600d8b01d2a37fe8a4cba9f23e094039f0fcfab510aa0370e054ff51fc1970647de2dd834747ac5a134a79bbdc70c63f50f71f3efb3cfb8517f7a2e7a455d5c9aa68700b2e44767503b723299bda162b093b153b70feb2bbc07dfab55c2bf5b775cf75ac3d44f9cc670fc67596aa90a54b4b02f4fea46e4872db98d4789a49db4c99f432b1171057e8fce0af7102d7e7df92135c476b610df4d042f6b996e3bde0d4d3b7b6f359cb66f6f8122e7c042407ae1574922deff51468dc63ead41b09cea150ba017eced8ff10bdb9ea078c21538ab7698f54f2098e65d30eb1d682ce4b3a078c86158e98ce4160cab712e30eeb0b0ffd05fdc464fe9f0a71360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T645 : Nat := 173076800625
private def S645 : Nat := 416025
private def exps645 : List (Nat × Nat) := [(3, 4), (5, 4), (43, 4)]
private def certs645 : List (Nat × Gap) := [(1,⟨rootFrom (F645*1) (2152543364 <<< 2498) 16, 268281, 314615, 324266, 380269⟩), (43,⟨rootFrom (F645*43) (3528792694 <<< 2500) 16, 73027, 184758, 103648, 262229⟩), (5,⟨rootFrom (F645*5) (2406616643 <<< 2499) 16, 353897, 372302, 147808, 155495⟩), (215,⟨rootFrom (F645*215) (3945310171 <<< 2501) 16, 58501, 157451, 123357, 332006⟩), (3,⟨rootFrom (F645*3) (3728314471 <<< 2498) 16, 238777, 290865, 224470, 273437⟩), (129,⟨rootFrom (F645*129) (3056024118 <<< 2501) 16, 6743, 107983, 23636, 378509⟩), (15,⟨rootFrom (F645*15) (4168382299 <<< 2499) 16, 85300, 240189, 121709, 342710⟩), (645,⟨rootFrom (F645*645) (3416738834 <<< 2502) 16, 38281, 101636, 121785, 323339⟩)]
private theorem check645 : (certs645.all fun (r,w) => w.check (F645*r) S645) = true := by decide +kernel
private theorem sBound645 : T645 < (S645+1)^2 := by decide +kernel
private theorem matches645 : (certs645.map Prod.fst) = cores (exps645.map Prod.fst) := by decide +kernel
private theorem T_eq_645 : divProd 645 = T645 := by decide +kernel
private theorem fact_645_checked : F645*T645 = factorial 645 := by
  change F645*T645 = factFrom 1 0 (600+45)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_645 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 645) : factorial 645/Q+1 ≠ y^2 := by
  rw [T_eq_645] at hd
  exact exclude exps645 certs645 fact_645_checked (by decide +kernel) (by decide +kernel)
    sBound645 matches645 check645 hQ hd
#print axioms exclude_645
private def F646 : Nat := 0xa14270d108bcf1d225fb5549dd68227fae3ea3ebf308015a0ed2ba9d4ef8bda4a7f07cd99eb3d086c32ebbc7bae8e3a0a09b69729562e5b3dc02bdcf18f0f13219993b333c2038fb68668d4063679483eb4c579b6b46fb7d515c1cd1ef668c40f075e400b269432193e36f0908efcabf06ff7e4436008d5809ef3a8b13482d1f0021d772458e79b746d588f0e9cfa1f6ca7851a5498092470ff0177e626b9cf0bf7604d6f835af188fe9583b42cfbb9091269c66ac2f9bda89ee0bce7e4da745260b2560fb8410202d37af2f90a711952a8ad73365510bb1a4e81fa82d4173a493467087523faabd6ec54e591ad49ef87860272a83bb396083ede8d4de92e7d20140f6e20de845077fd727d3600f50c21670209cacd2467f67beb522844d2abb71ee6d6cbeca846121e35c524f2b990bc75103c3dd76875ced74249e17c4e57b6fbd2a936259be6f48e92627e17dd142feb3d6ea47626f482914ce2d1e9eafa08734a25c425b1ef0a75882c8521c9ee05f815aad164c8f06bd5526f41506ac01733c0d736023b4b9ad1ce9d7cac6c9148a70c3ae04f0f87673ee2724b41b223df689ac6a990a68826623c7eafe2963bd0fd09defd53368d8ddf0a74ece0b78657470fccff80759ff6fb6ff7f8f21f7ff4932f791dbfc3e6367c1b6b1911bde2a58d0f960e725ab640548a12a6898279ab4781cfc800a37d66d3ba70fcfc0539e5de0e2228f598332a9b6da1f15e47660f81aac23cc4499239f5c0b1c192df609c0994addbad8ab94c2c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T646 : Nat := 174152643856
private def S646 : Nat := 417316
private def exps646 : List (Nat × Nat) := [(2, 4), (17, 4), (19, 4)]
private def certs646 : List (Nat × Gap) := [(1,⟨rootFrom (F646*1) (3408808301 <<< 2502) 16, 9007, 399464, 9261, 410729⟩), (19,⟨rootFrom (F646*19) (3714662726 <<< 2504) 16, 153472, 259671, 213607, 361418⟩), (17,⟨rootFrom (F646*17) (3513719171 <<< 2504) 16, 25105, 407991, 12101, 196658⟩), (323,⟨rootFrom (F646*323) (3828986695 <<< 2506) 16, 16859, 40610, 161342, 388641⟩), (2,⟨rootFrom (F646*2) (2410391466 <<< 2503) 16, 311135, 400608, 14167, 18241⟩), (38,⟨rootFrom (F646*38) (2626663203 <<< 2505) 16, 156262, 288933, 220281, 407306⟩), (34,⟨rootFrom (F646*34) (2484574653 <<< 2505) 16, 42660, 406001, 8141, 77479⟩), (646,⟨rootFrom (F646*646) (2707502458 <<< 2507) 16, 285145, 369042, 79993, 103529⟩)]
private theorem check646 : (certs646.all fun (r,w) => w.check (F646*r) S646) = true := by decide +kernel
private theorem sBound646 : T646 < (S646+1)^2 := by decide +kernel
private theorem matches646 : (certs646.map Prod.fst) = cores (exps646.map Prod.fst) := by decide +kernel
private theorem T_eq_646 : divProd 646 = T646 := by decide +kernel
private theorem fact_646_checked : F646*T646 = factorial 646 := by
  change F646*T646 = factFrom 1 0 (600+46)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_646 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 646) : factorial 646/Q+1 ≠ y^2 := by
  rw [T_eq_646] at hd
  exact exclude exps646 certs646 fact_646_checked (by decide +kernel) (by decide +kernel)
    sBound646 matches646 check646 hQ hd
#print axioms exclude_646
private def F647 : Nat := 0x198ac362577fb45cb570668141378be359fe41783678e1b811d397293e76714826afce4c9941488903d4a4fdc43433e57269a50a5d32f7734a42b5bfc9fd4e907c907fd1e61528f5f1a5c66cfb2d2164d8b626b43d0bec4e7c0471a8a52dd6afa0a637ceaca2ccfb9d2ee7541e5b119b6f7c998fb16b13e82a644512addce79e03e9f032fc7ab2d18ad87a206c06a4c25074b82918657b353246c5727960e3971cb9f378beb936e4d3510669ea5ef5ddb2012a92b66cc78cff126aabf2ac6532921bea95b332830918a6db50e1443fdfe8f9e2c9c99ec2f55cd9fd0dc915317e17fda26bbd89fd6f6b2a232459e42ee95ffa80dfe73c285e5dada761681bd03760b9f3f3d3c9aaca2d21e194420ffa5b4541cb00dd45044f4e44b6d6ef61a148cade068a43b6071b453acfc12e8a97442616eb922d5918331e2d9784723fed51855b75e7bb60fed2096fda7169c822d1caca4e3b86de4379643cb70b6d5ad10f4add42b111cc213260f981bf5023b738b63f347bb7db6bc89b3b0d5c566308eb3091df776fdd35a0dffb974021fa6226e7a7e9611dbfdadef1095158173ab149487f8fce711234254e6f980dc7dfaa8d8b0e053973ecebf0510b2f0a1f1ffd56487afca9bc6ec280b96e1b676f96a83440143e081e707ddb299d936d4f766abd0588678c6e26daae886865ef8f2a17b8a4f235620d194e8974048c7f5519903602a2f78663d8510e9d116024960e41f272a5c6cb4fa3accccf28a97a91b657c957f8920bed5c643f58c46c3e07c040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T647 : Nat := 647
private def S647 : Nat := 25
private def exps647 : List (Nat × Nat) := [(647, 1)]
private def certs647 : List (Nat × Gap) := [(1,⟨rootFrom (F647*1) (2713299265 <<< 2521) 16, 12, 23, 11, 21⟩), (647,⟨rootFrom (F647*647) (2156750261 <<< 2526) 16, 3, 13, 4, 17⟩)]
private theorem check647 : (certs647.all fun (r,w) => w.check (F647*r) S647) = true := by decide +kernel
private theorem sBound647 : T647 < (S647+1)^2 := by decide +kernel
private theorem matches647 : (certs647.map Prod.fst) = cores (exps647.map Prod.fst) := by decide +kernel
private theorem T_eq_647 : divProd 647 = T647 := by decide +kernel
private theorem fact_647_checked : F647*T647 = factorial 647 := by
  change F647*T647 = factFrom 1 0 (600+47)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_647 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 647) : factorial 647/Q+1 ≠ y^2 := by
  rw [T_eq_647] at hd
  exact exclude exps647 certs647 fact_647_checked (by decide +kernel) (by decide +kernel)
    sBound647 matches647 check647 hQ hd
#print axioms exclude_647
private def F648 : Nat := 0x3dfb5a9bea5f4ba8494d36cec76dad71866122a593371052e512dec78a59dfc199bf3c915cf723669bab9e09f3c186829effbf2b22dfdf34187b5c1ce8ad482b9d7d9116178128171f2d98498145439ec976e80b9af45c91281f3ffc4eab4fbbc7b4be220b6eafe03c0766322788d1826f4ef7dcc44c9576e9c76029e19b5dbcd6648c55447a13b130f5acc84b6c92a09ba303db5998e7e5905ad2edcdb7683e51598cc186556694da87e88389bea10b3b841da3fb8506c2bc8e0c37a23a1ce4f7b58f1d7dcfd6a274249aff48f5fd06608bf69bd14d64ebb1d326a6cdc126079e84a8cf7710f57a07b91aee0803fca2ef93c74a7a089c48cab5f58ac6d5ae3385b384f58a0d2e74110e27571526aa7416872f4b3286c735b1fce8d8f5aa42de8ba60c57d7f5967636fbb82e475e9bb041f445bf96f8eb14e7b30f4ed3a74b6f2ae9c8739807096b5eaf53de436b7c215ea9dcd986cb886d83cf67a0bdc84d7c7dca60b58d9fd88300e53d80a071a631c786e23a08a43ce7d5d367f0b41deeadb9d031c33273c8730e9f6ab51b01f498b6c4f37e95cab8f3c38d08cf6175679c86cf70450a50c06b95e129af461f920080e709664baf669aa6c7adff61ce37bb449a003b90a64c3d41dc57e3b72344ad2be9312899bdcbad3e74a4533eb7c04fc6f3c2b70506e28f593432bc358cd2629e497283456bd331bf0a555c9fc79f204775a601d2ab39c6ef88b6213fbb937126a1d1e7ac25a80c0e49ed7ca50e5e2dfb4a9957bf4f616b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T648 : Nat := 13054193885589584050623873024
private def S648 : Nat := 114254951251968
private def exps648 : List (Nat × Nat) := [(2, 30), (3, 40)]
private def certs648 : List (Nat × Gap) := [(1,⟨rootFrom (F648*1) (4226707031 <<< 2483) 16, 21274969747817, 113046544662271, 6703306412331, 35618646546100⟩), (3,⟨rootFrom (F648*3) (3660435664 <<< 2484) 16, 265892269076, 1977006467609, 15214267142805, 113123652093319⟩), (2,⟨rootFrom (F648*2) (2988733204 <<< 2484) 16, 18000177747319, 76223908116808, 12058916314013, 51064925136337⟩), (6,⟨rootFrom (F648*6) (2588318880 <<< 2485) 16, 66280277308129, 98451236875948, 36039659066510, 53532501006151⟩)]
private theorem check648 : (certs648.all fun (r,w) => w.check (F648*r) S648) = true := by decide +kernel
private theorem sBound648 : T648 < (S648+1)^2 := by decide +kernel
private theorem matches648 : (certs648.map Prod.fst) = cores (exps648.map Prod.fst) := by decide +kernel
private theorem T_eq_648 : divProd 648 = T648 := by decide +kernel
private theorem fact_648_checked : F648*T648 = factorial 648 := by
  change F648*T648 = factFrom 1 0 (600+48)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_648 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 648) : factorial 648/Q+1 ≠ y^2 := by
  rw [T_eq_648] at hd
  exact exclude exps648 certs648 fact_648_checked (by decide +kernel) (by decide +kernel)
    sBound648 matches648 check648 hQ hd
#print axioms exclude_648
theorem band_639_649 {n Q y : Nat} (lo : 639 ≤ n) (hi : n < 649) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn639 : n=639
  · subst n; exact exclude_639 hQ hd
  by_cases hn640 : n=640
  · subst n; exact exclude_640 hQ hd
  by_cases hn641 : n=641
  · subst n; exact exclude_641 hQ hd
  by_cases hn642 : n=642
  · subst n; exact exclude_642 hQ hd
  by_cases hn643 : n=643
  · subst n; exact exclude_643 hQ hd
  by_cases hn644 : n=644
  · subst n; exact exclude_644 hQ hd
  by_cases hn645 : n=645
  · subst n; exact exclude_645 hQ hd
  by_cases hn646 : n=646
  · subst n; exact exclude_646 hQ hd
  by_cases hn647 : n=647
  · subst n; exact exclude_647 hQ hd
  by_cases hn648 : n=648
  · subst n; exact exclude_648 hQ hd
  omega
end KihelFarey
