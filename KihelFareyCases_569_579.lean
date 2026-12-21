module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F569 : Nat := 0xb5d36e76bc19b6ddbede324594a343f2486bf78a79b808358c21dd22256d5c5c060be88c3f4317099f865497cb233048b8778461ba103df9039d28266a0da27b20e6ea263556a1e9b020ff0346db7c4b899789150bb1b3361e423380174299526376ee097715d3b23ac0d2488c2b5c9da3effb30e87bf18c656db6341a7c68681c723444f1f5120b9299a8880bfb44a179cefe37093a58915712d82bfc72cf14c5afdb29569b1db80cbbb00ca2531ead5ed0088e0c7edb5a49a853e9ad2efd5408606d8cc1ed7d04982dbaaec2fa3eafa52e23089c533a435126a21d835d42299321a8fe65e39819900d49728f6fbadda340359ca7bb9df5de85a8da86c6e4b2f6f6e5b68b6a752bf853309372cced834f62a61e2709c56bfde8d8f9f367a06ef3bfffd9ecc0089184e23459036776c07670491ae0aaac53f0c87dff14b8f3e97da692d0f9d7c3e540402f0b7eb4031a8ee8b504a1e6fb22560f8212ccfd9b7b8b78293734f0d767e8200440093b13646aab52042b7e8f1e35f74a7dbf89a7a40ed2b0f7ffc2ff37febd2415f43d98ab5499049158bc2122e5e3bd101e2e909cb367f6db7435c68636b05a4b897b30624352e99d7084d20eb45db33d80f1008c7da23aa6de35fa00fa2ca3a176c23234943869d211fcb8e37f66f99afc5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T569 : Nat := 569
private def S569 : Nat := 23
private def exps569 : List (Nat × Nat) := [(569, 1)]
private def certs569 : List (Nat × Gap) := [(1,⟨rootFrom (F569*1) (3619659818 <<< 2160) 16, 1, 13, 1, 12⟩), (569,⟨rootFrom (F569*569) (2698198594 <<< 2165) 16, 8, 11, 11, 15⟩)]
private theorem check569 : (certs569.all fun (r,w) => w.check (F569*r) S569) = true := by decide +kernel
private theorem sBound569 : T569 < (S569+1)^2 := by decide +kernel
private theorem matches569 : (certs569.map Prod.fst) = cores (exps569.map Prod.fst) := by decide +kernel
private theorem T_eq_569 : divProd 569 = T569 := by decide +kernel
private theorem fact_569_checked : F569*T569 = factorial 569 := by
  change F569*T569 = factFrom 1 0 (500+69)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_569 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 569) : factorial 569/Q+1 ≠ y^2 := by
  rw [T_eq_569] at hd
  exact exclude exps569 certs569 fact_569_checked (by decide +kernel) (by decide +kernel)
    sBound569 matches569 check569 hQ hd
#print axioms exclude_569
private def F570 : Nat := 0x17d599bdcd176977a47ddc45f0459de3902006b3d2e6b21723aea6a68eb07c9490d411be18b4bf462c84fcfc467d86a867f34449a29d97526d0a614a2e7c4d3cb80ca23382ae0b82475827840c5c4500d69cb2655b7ea08a7ff348a9a08e8e33db3aff5978c89552f67ed59150eeba8c300802bb08b589241058b93b4fc3b466d41418d00ebefc897a6fa18b1d165ae6884c572d12700d99b183141cf3031a111b0aa9189565fb20849f7b417be37ad3a6365476532267e92c8ce9a2fa928c584f62fd51a8e61b682fda6b58221ba85617771a27cdca6708d3b180e03efdc9dbe3e2ce06567396722c245b916cd7675ca22fdc84fbf7e9643a981ce5340b6260c9697e7fbc7412f120abeac76d53469f2e32a4718709ab784e08e37581bea6893cdfb0cfb40ea429379aaf2751afa1a5e0d6b12b08ffbeaa1555ff91a62498604247676e5aa1c7c7364cdd932e97b8f23b73a5f30b9e22436eef2920ca9ff506fb8eea8f11aae2156729fa98321db1e7d091ef397e33cf83de0cb89c56983269a279f39257f04d3cab3baf4c9964245853bbc1f327cbada3c1ba2dc55c4504669ab086e3cdbd07d61beb191b7e704ea13c5e279a661cf6b7f7a995a1b5ec9ae1335d17108bb28a76497af7bf6382ed1cac5cad95d48cb4d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T570 : Nat := 11142915711200100000000
private def S570 : Nat := 105560010000
private def exps570 : List (Nat × Nat) := [(2, 8), (3, 8), (5, 8), (19, 8)]
private def certs570 : List (Nat × Gap) := [(1,⟨rootFrom (F570*1) (2621028710 <<< 2133) 16, 53109491903, 87582685793, 35730436555, 58922943638⟩), (19,⟨rootFrom (F570*19) (2856199818 <<< 2135) 16, 46853415488, 95347997429, 6373455389, 12970158135⟩), (5,⟨rootFrom (F570*5) (2930399183 <<< 2134) 16, 11919217646, 88962765593, 4477978747, 33422778695⟩), (95,⟨rootFrom (F570*95) (3193328475 <<< 2136) 16, 5385465500, 38163675429, 11661228169, 82636371349⟩), (3,⟨rootFrom (F570*3) (2269877447 <<< 2134) 16, 53899696072, 93679738361, 39403458257, 68484721233⟩), (57,⟨rootFrom (F570*57) (2473541601 <<< 2136) 16, 30399691807, 80801514375, 14253871734, 37886384807⟩), (15,⟨rootFrom (F570*15) (2537800135 <<< 2135) 16, 22199901943, 61418139788, 28001143615, 77467826533⟩), (285,⟨rootFrom (F570*285) (2765503582 <<< 2137) 16, 21842640099, 63000850295, 26069764829, 75193170046⟩), (2,⟨rootFrom (F570*2) (3706694348 <<< 2133) 16, 35581735207, 63815993913, 55828255998, 100128215339⟩), (38,⟨rootFrom (F570*38) (4039276520 <<< 2135) 16, 14251759819, 45179975298, 22387250300, 70970562821⟩), (10,⟨rootFrom (F570*10) (4144210267 <<< 2134) 16, 14753955681, 17524336658, 80277910751, 95351861197⟩), (190,⟨rootFrom (F570*190) (2258024220 <<< 2137) 16, 77799280882, 99830126227, 4769352075, 6119915432⟩), (6,⟨rootFrom (F570*6) (3210091470 <<< 2134) 16, 17098985186, 23857401791, 62497253781, 87199449445⟩), (114,⟨rootFrom (F570*114) (3498116079 <<< 2136) 16, 15721688459, 32422199884, 49057872823, 101170059609⟩), (30,⟨rootFrom (F570*30) (3588991370 <<< 2135) 16, 2715738221, 70038789715, 3219061054, 83019467229⟩), (570,⟨rootFrom (F570*570) (3911012673 <<< 2137) 16, 15085980334, 41367339271, 29526456103, 80964637368⟩)]
private theorem check570 : (certs570.all fun (r,w) => w.check (F570*r) S570) = true := by decide +kernel
private theorem sBound570 : T570 < (S570+1)^2 := by decide +kernel
private theorem matches570 : (certs570.map Prod.fst) = cores (exps570.map Prod.fst) := by decide +kernel
private theorem T_eq_570 : divProd 570 = T570 := by decide +kernel
private theorem fact_570_checked : F570*T570 = factorial 570 := by
  change F570*T570 = factFrom 1 0 (500+70)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_570 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 570) : factorial 570/Q+1 ≠ y^2 := by
  rw [T_eq_570] at hd
  exact exclude exps570 certs570 fact_570_checked (by decide +kernel) (by decide +kernel)
    sBound570 matches570 check570 hQ hd
#print axioms exclude_570
private def F571 : Nat := 0x383d5cb8a26bf19d5c0974bb60ca94340459c20db12835ad04ff18e86fe4d08b582046ae8210b9b40a5b21f1ffd53b2f1c2b7a9ea4b786552197c7e34ab945dfb6d420502fab32de5a89e2b474d68314d2b7b286d611178af711b0b32861c9d1995310fe06390cadae777442afb7e8fa63cd0a193786971d317ed4556369b720a4bd6c6e0bb931d3fb98fe3e4d79b8d1347fafc6089f0f953b574c8431ea48506029c5c90c21442c15933d02d664b6daf695974764ba2c4b900c9c2d64e0aadbd203c85e639b1b754fec53f00e3f7c2bdeb6b256c9af27a3428d93b06229d4470139cf27e8c68a83771bf615dac0da63cdfeac1d1b6af24a8492e63350642c8ca14e6b9aeb64fe6c28c3c624394805de4789c69acf49e013e825f97da6a2ef41d56d64cc3920011e7782a1da40c32c5d655a38c29bd9d6438a179965a9fa39747a2ce9c4fa69165fcc74a2351d91807e42d016fe65ee443115afb5b6ddeed8ab916a5b7a8b0456d64bee88248902e95e6514cbc3196e7a172387e426bf427d2dc8d437bc031821a6032f235578de9dd4cd4f80c74f5ad77d4dec65f2485fdddb71e741fd0e94a28eb31221bbc16eedfe02ac191162059b034b9683e0bfddfb10145b71c56d36e0baf5a156e020ee2e9c9e90e76e196f83b560bfdb2809b6e412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T571 : Nat := 571
private def S571 : Nat := 23
private def exps571 : List (Nat × Nat) := [(571, 1)]
private def certs571 : List (Nat × Gap) := [(1,⟨rootFrom (F571*1) (4026163031 <<< 2169) 16, 1, 2, 12, 23⟩), (571,⟨rootFrom (F571*571) (3006487708 <<< 2174) 16, 7, 8, 15, 17⟩)]
private theorem check571 : (certs571.all fun (r,w) => w.check (F571*r) S571) = true := by decide +kernel
private theorem sBound571 : T571 < (S571+1)^2 := by decide +kernel
private theorem matches571 : (certs571.map Prod.fst) = cores (exps571.map Prod.fst) := by decide +kernel
private theorem T_eq_571 : divProd 571 = T571 := by decide +kernel
private theorem fact_571_checked : F571*T571 = factorial 571 := by
  change F571*T571 = factFrom 1 0 (500+71)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_571 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 571) : factorial 571/Q+1 ≠ y^2 := by
  rw [T_eq_571] at hd
  exact exclude exps571 certs571 fact_571_checked (by decide +kernel) (by decide +kernel)
    sBound571 matches571 check571 hQ hd
#print axioms exclude_571
private def F572 : Nat := 0x240a1cc26118a0b6e7ac1d0bcf7ca4ac4b4ac78a752a29ae38f53bf3699ad3e2ef0dac92dbd5ba183860f64e5a862bc9b5bf9c7b651c307ee5d895dadce24f77dc1473767eb2cd0f388cc6bffc6bbae93858ca3c5052068161c60818236828d3414742cf01b18900d966d5e48a39d94fe2d83e8671ac6a6b9d2120f201d101b80fd0e95bf5c1d26b1a7bd15a371f692f2f31845f2f6ed0c55f7121f1b48c6123163aa83a7ecafeb91859073f89ada857321cc367df159327b23e37b0e0faa0ac8e83ca7f349127b5a48ab4524937c81929b27a5bc28170aa3b6808564aa0338e1f0a5386f3d373786afcc4b694ccc29ea1098b23843fd636c7e18be1d1030bcdde7b506c70f9ed47f7894f9ce0f68b7a423b6694af1e8cce23755b15cf613ce7ee49b7a269f5b0b1191631d9622917aaaff3f7e45aded6f2b9807f0ce452e0081672c20ca17a0ba89174e5f194c4dc3df3860365bc648b3b52f7062dcaa1b58ac14be4ce9cc8e96549d7284519b47515922d9b0d1de04c63b530f6164569ceb701eb51e5e45390e04e21d38a526c2f525b13f2ed4c190eaef98837d16fb105f97f5107ca156448de7d2aa2e0af50a0bb2109acaefc746f9bbd826e2da750533d80be91bda55d0e4c9348d4e2a53e83a3a53ca5c6054da73c2e78709be8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T572 : Nat := 35024841026965504
private def S572 : Nat := 187149248
private def exps572 : List (Nat × Nat) := [(2, 12), (11, 6), (13, 6)]
private def certs572 : List (Nat × Gap) := [(1,⟨rootFrom (F572*1) (3222992248 <<< 2151) 16, 22043488, 61515843, 59541227, 166159220⟩), (13,⟨rootFrom (F572*13) (2905165952 <<< 2153) 16, 125682332, 145432855, 75483287, 87345212⟩), (11,⟨rootFrom (F572*11) (2672363997 <<< 2153) 16, 153678901, 174739923, 16116756, 18325487⟩), (143,⟨rootFrom (F572*143) (2408836355 <<< 2155) 16, 128817107, 159037727, 34588248, 42702685⟩), (2,⟨rootFrom (F572*2) (2278999674 <<< 2152) 16, 129333983, 165170635, 120304101, 153638698⟩), (26,⟨rootFrom (F572*26) (4108525091 <<< 2153) 16, 107148319, 113368617, 134286775, 142082546⟩), (22,⟨rootFrom (F572*22) (3779293408 <<< 2153) 16, 87247228, 96650401, 103445733, 114594719⟩), (286,⟨rootFrom (F572*286) (3406609042 <<< 2155) 16, 91363323, 165228560, 91480025, 165439613⟩)]
private theorem check572 : (certs572.all fun (r,w) => w.check (F572*r) S572) = true := by decide +kernel
private theorem sBound572 : T572 < (S572+1)^2 := by decide +kernel
private theorem matches572 : (certs572.map Prod.fst) = cores (exps572.map Prod.fst) := by decide +kernel
private theorem T_eq_572 : divProd 572 = T572 := by decide +kernel
private theorem fact_572_checked : F572*T572 = factorial 572 := by
  change F572*T572 = factFrom 1 0 (500+72)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_572 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 572) : factorial 572/Q+1 ≠ y^2 := by
  rw [T_eq_572] at hd
  exact exclude exps572 certs572 fact_572_checked (by decide +kernel) (by decide +kernel)
    sBound572 matches572 check572 hQ hd
#print axioms exclude_572
private def F573 : Nat := 0x7d38d2b3c245bf8d18704793d61c3032d7ad2fb805a86b81a397be03b228c66d533c317b9b2a0054a67ffb52d2af83f3c6f3e17d6468be5570801d96cf06fb478346fd243e775811ab966eed02d60f68a9331c4487bc44fc4028146a9bb1946332934acc47322a9df0b3578c05887a4139d104826fe233dc0d434f53265948337b89fb7c97b00e88ba94ec51b03b98791230e22505550987e29210411edc55db737d669aa0cb9b108996a4c46d11eff70cb427756f27281d0c8364a5f05e0a479e29710fa6c1e548d3dc5a23c962bac0b3d8d71fb0a1e5d91a35b7890f2cf454a1b071c040f3c193a473ab036941854ff0a1b89087aa602f42907e0f47e07f415c690f215dac6c7774dfbec13a353aea8468bca5145efb2ba766ed3f9fefafd2e248a27388fe86f593301035a0f75efa25236b683554e24da7d9879c163af904546ab7d5d70625498fb090f537f558a96fd5e035a41d86e60f096a91c1cb708c4007a765e6053e23637820e0982fc9ce22abaf9ac6057d582b642d7f4ae6c5b376e718457e09b76e3635cb49b2289484f0b4ef90e387e2b8c07f497f608c042c86ef110cf3923fc126e1e2f86cf4aec4365ad8d947bf426cea31b2052b34ec72d16755f107c9d56d1fcd0ca39ca5184d21413acedadaad0ae8cb92b63c8e0a6f08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T573 : Nat := 328329
private def S573 : Nat := 573
private def exps573 : List (Nat × Nat) := [(3, 2), (191, 2)]
private def certs573 : List (Nat × Gap) := [(1,⟨rootFrom (F573*1) (3003863100 <<< 2174) 16, 109, 275, 153, 386⟩), (191,⟨rootFrom (F573*191) (2594638375 <<< 2178) 16, 95, 176, 251, 465⟩), (3,⟨rootFrom (F573*3) (2601421755 <<< 2175) 16, 113, 274, 186, 451⟩), (573,⟨rootFrom (F573*573) (2247022746 <<< 2179) 16, 346, 437, 327, 413⟩)]
private theorem check573 : (certs573.all fun (r,w) => w.check (F573*r) S573) = true := by decide +kernel
private theorem sBound573 : T573 < (S573+1)^2 := by decide +kernel
private theorem matches573 : (certs573.map Prod.fst) = cores (exps573.map Prod.fst) := by decide +kernel
private theorem T_eq_573 : divProd 573 = T573 := by decide +kernel
private theorem fact_573_checked : F573*T573 = factorial 573 := by
  change F573*T573 = factFrom 1 0 (500+73)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_573 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 573) : factorial 573/Q+1 ≠ y^2 := by
  rw [T_eq_573] at hd
  exact exclude exps573 certs573 fact_573_checked (by decide +kernel) (by decide +kernel)
    sBound573 matches573 check573 hQ hd
#print axioms exclude_573
private def F574 : Nat := 0x37a758eafd9f4efc65118478ce3d91f64d47f5a98fe52b5b10033f421d89025689bbc5015eb5bfdfc13bcb5470b3116e523bd2440cc2837670d7fc5125cea26a29e6c06a458859d77883d92cb3428bd2102c1f9b298878aa0a19ff61590e12b0c19aa52db71d8c53561c188a6d4230a7f051c1d13368520156c3065895b2ce1446cbd36a9c71374c74fd4c8ebbcc17e3f1b9a408ff4bd2e84c6c2e3989b313ff5ed8bbd06c7cd8217000334c14433da7805899183cbe829468dfc3acd8fd611ecd52fb0bb8b93fa9477497f2e05212a509d4cbee630147540b8f535e570d5d22563c2e4d59b83e0805a58620fdc88c90a91681f73e4f1098ef007adfa22c1f2b09f6bd470b5b169012844da332696a944f780db678e69dc4753a5893b7aad87c9da9889b1c616f85111b84c6c690bc295043dfc48c3970f8a898df17132a0e26810dcd20491f8a45af5f23cb981438487323967b52e5062e0bfa2249012ca06d1ff1f35e78f2af8f8e7aead863e0fe21c795373d14fe67f3031ff66f41470933a5512bee8ee7ca7cb59cc3205177f98e6408e61a70db68d3cb3da2b234ab84da55bcb43c17e852384f5ffdf29a9a3f07447dc1f5a7319446d4408aebbdbd5a6c4a85805aa32a4990213f026640309e2c6369868f6d9908fb83e075e95f7a3637000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T574 : Nat := 108554434576
private def S574 : Nat := 329476
private def exps574 : List (Nat × Nat) := [(2, 4), (7, 4), (41, 4)]
private def certs574 : List (Nat × Gap) := [(1,⟨rootFrom (F574*1) (4005132587 <<< 2169) 16, 80719, 147885, 129366, 237011⟩), (41,⟨rootFrom (F574*41) (3205670193 <<< 2172) 16, 37489, 222515, 30670, 182041⟩), (7,⟨rootFrom (F574*7) (2649146199 <<< 2171) 16, 33791, 56220, 172735, 287389⟩), (287,⟨rootFrom (F574*287) (4240703058 <<< 2173) 16, 11798, 46243, 80025, 313663⟩), (2,⟨rootFrom (F574*2) (2832056412 <<< 2170) 16, 80986, 326035, 1007, 4054⟩), (82,⟨rootFrom (F574*82) (2266751132 <<< 2173) 16, 188663, 259759, 191107, 263124⟩), (14,⟨rootFrom (F574*14) (3746458483 <<< 2171) 16, 35583, 140219, 53585, 211158⟩), (574,⟨rootFrom (F574*574) (2998629889 <<< 2174) 16, 129550, 225259, 80239, 139518⟩)]
private theorem check574 : (certs574.all fun (r,w) => w.check (F574*r) S574) = true := by decide +kernel
private theorem sBound574 : T574 < (S574+1)^2 := by decide +kernel
private theorem matches574 : (certs574.map Prod.fst) = cores (exps574.map Prod.fst) := by decide +kernel
private theorem T_eq_574 : divProd 574 = T574 := by decide +kernel
private theorem fact_574_checked : F574*T574 = factorial 574 := by
  change F574*T574 = factFrom 1 0 (500+74)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_574 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 574) : factorial 574/Q+1 ≠ y^2 := by
  rw [T_eq_574] at hd
  exact exclude exps574 certs574 fact_574_checked (by decide +kernel) (by decide +kernel)
    sBound574 matches574 check574 hQ hd
#print axioms exclude_574
private def F575 : Nat := 0x116d242c3000cc46291e0c4dac195e6b791f54a0d7fec26f6e234ffe00546241586e720646e84ea0dfa98e532da2cd4ff095a9e783b5926854398afb87c39648b1a06af6bf5f697d0ec4bea383b94d22c50bdb9a4e675da36840a10e20a24d6cea6d4de64de0e408c446fbee7e234488f936f813c29148a2bc66bfb02b4ba5a003df4e9ad2665839ad3798f93678d0a0c9a7e2e2a68fd1ae2b6348496ae51c850169faf8d2375df1bbd0ccd5e399135dbd4f2e8d556b01dd747ce444dd816dff45ff44f317eadcf003aba64c06a5b7858d11026246cfd2a769397dbeddcc045b45601c6588fe63531a8114dd2bebf9bb93f632bef6354aef874635be2bd94d512a396607bff69d5dcafc9c63480387469149dbf0d5ebe128e1cd3515fd16686f10bcf7c8feec7328b17ff7d3e70997c651e60882006698a64ff2f352674dd6d1f9ecc3ca1930f22b1eb2f8fdcf343d5a0016820ae3b57280099e466b1058ce85fac1d95de9e331a5fe345968984e96a0a87ae65e42f3e44ef2b253dc33ab1b56dc9e86ba2aa02fe5f5183a700d11024fe71f0bbcccd77ca2edf21e0a86f609cb445be8c38fdbe3f6dacb1e2ffa96c98a760193b621db4db36d2f62d42ff3497ab8f9c708d7b37c457987a9bde90315bd209a933e72ea95d29ac4f37aa38c1ae36e370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T575 : Nat := 190109375
private def S575 : Nat := 13788
private def exps575 : List (Nat × Nat) := [(5, 6), (23, 3)]
private def certs575 : List (Nat × Gap) := [(1,⟨rootFrom (F575*1) (2241160096 <<< 2179) 16, 1904, 2491, 9267, 12124⟩), (23,⟨rootFrom (F575*23) (2687056559 <<< 2181) 16, 10759, 12715, 5374, 6351⟩), (5,⟨rootFrom (F575*5) (2505693161 <<< 2180) 16, 850, 11287, 373, 4953⟩), (115,⟨rootFrom (F575*115) (3004220563 <<< 2182) 16, 3596, 9843, 1583, 4333⟩)]
private theorem check575 : (certs575.all fun (r,w) => w.check (F575*r) S575) = true := by decide +kernel
private theorem sBound575 : T575 < (S575+1)^2 := by decide +kernel
private theorem matches575 : (certs575.map Prod.fst) = cores (exps575.map Prod.fst) := by decide +kernel
private theorem T_eq_575 : divProd 575 = T575 := by decide +kernel
private theorem fact_575_checked : F575*T575 = factorial 575 := by
  change F575*T575 = factFrom 1 0 (500+75)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_575 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 575) : factorial 575/Q+1 ≠ y^2 := by
  rw [T_eq_575] at hd
  exact exclude exps575 certs575 fact_575_checked (by decide +kernel) (by decide +kernel)
    sBound575 matches575 check575 hQ hd
#print axioms exclude_575
private def F576 : Nat := 0x16cd9e2ab48d8f2ec17cc9f9e762897799ec5295ef56cec6fff4b1102ca324badc2626446264847d66a8a9e1debace1a1e8d604e5fd3f71957b366e6dbfb13e0f54ae6c20319400539865477c49fd7cba19c164f8008aa8584cfd5caeb046bf1ebfa296aa9025d2045cfd20f169d748ad323d942cc21f5f0c4a7b066ad15e13f8546af9a45da4517c20149a2f3759021d027bf8b927ad31b2b3eaccf2debc2b75c54a4231fd7be53b33a7c26afd27548afdc553cfe4291669b5273c55e735ae1c98ea14393c522a3c8625bdb823e1f7e7d2903e2346b69f16afcfe564848dbe2c1b920564c756e2e8f5b04ebf7f14282ea360fdab8205a0fb41a41295a941e14707e5ffe3d3e90dd1a4497b82c001fdc2dac3b0d64b0802bbd501ebbc556e2be0601dde278bafe0d6b9574b2c2bd47d7c0568398cde1770f078a63415e8c784b10b92132cce2e8a5abcc5699bee48e3094f3c1abe5b76a38e3d134292750197e4742a00616701fc66ae45cb7d699a9250f85f97fce3a8b3a24a449dd0517fd19d154e0f0000e429541e2acd280d748b479c7b5834712529e65bd94f6e6d12463b0370087928d15c2aad7f8ff1c962168839a3b11554a0470bcbad728ec8d167ac94c5c85d22fa5becaeaf31e2d7f8160a16010b05073da0ad9820e350108dbd60f580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T576 : Nat := 96479729228174488169059713024
private def S576 : Nat := 310611862664925
private def exps576 : List (Nat × Nat) := [(2, 63), (3, 21)]
private def certs576 : List (Nat × Gap) := [(1,⟨rootFrom (F576*1) (2563703061 <<< 2149) 16, 9602242872213, 180335377063636, 13402673423425, 251709543034823⟩), (3,⟨rootFrom (F576*3) (2220231978 <<< 2150) 16, 21840332327909, 81337936354825, 71995408540306, 268125863186061⟩), (2,⟨rootFrom (F576*2) (3625623638 <<< 2149) 16, 24254674951669, 69273815687234, 108720322496518, 310516285915519⟩), (6,⟨rootFrom (F576*6) (3139882175 <<< 2150) 16, 72857911019540, 85787377077231, 254158501545791, 299261822146468⟩)]
private theorem check576 : (certs576.all fun (r,w) => w.check (F576*r) S576) = true := by decide +kernel
private theorem sBound576 : T576 < (S576+1)^2 := by decide +kernel
private theorem matches576 : (certs576.map Prod.fst) = cores (exps576.map Prod.fst) := by decide +kernel
private theorem T_eq_576 : divProd 576 = T576 := by decide +kernel
private theorem fact_576_checked : F576*T576 = factorial 576 := by
  change F576*T576 = factFrom 1 0 (500+76)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_576 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 576) : factorial 576/Q+1 ≠ y^2 := by
  rw [T_eq_576] at hd
  exact exclude exps576 certs576 fact_576_checked (by decide +kernel) (by decide +kernel)
    sBound576 matches576 check576 hQ hd
#print axioms exclude_576
private def F577 : Nat := 0x1bc4bb702c419cdadd2e3fd2210c130f7fb98cb09a62fa614c9b6446bca2d102000d01638dc078392c257ed7e264d029fbd1a9f3036f5940a187fb90b948bc70296a865bb666b8d6fd579a5a50bfd42761e81f86233015e369c80eed68038a7fe28f87da6112debeca010264ec786c56c53fbbe4f464ea87d5dcb6ed445aa87f5c4735d829b21b8e8531834a24f2dacffea8155b5c1cbf60117364609aa41750955d4b1cd3a1bcb820438432ab23c45d8673d628215625971e67b616341852a6be524cfc97dd5d2f69f60df2273d677805b0fced03077b6771abf4c90208e5f19c53de7c3756086ce06972c5037420113a3139aa047487e0792f90fb455891f00b6ece92aca6bd9d8d95e1bb036c58bb880b885ba66ef1033baea7697087d5318a856e5634f11d6e03b8619dd3b16871d27805cfe6d82fdeb5b53f406127fde3866764a759a5f71ce7419d4c56d23cb164b02b08aee30d8f229efb02dc4bd01a66e0f6e9bf32c98a6e68a51d17d5ce2bb22cd97ad2b060ccf16ec45c727e24de55e3994fc96471630b7774ebd52e4b55bbccd254c229fdbf074c1358704a81b74e01ca8a01f89003f8d674b40a7402c74d4875579b5ba58c6d09a9b24f86bdb7259a313dd8ada92a6952086dabbf7f24bd8faeb3625a8665b0b6e569ced6fc567d516f1b754400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T577 : Nat := 577
private def S577 : Nat := 24
private def exps577 : List (Nat × Nat) := [(577, 1)]
private def certs577 : List (Nat × Gap) := [(1,⟨rootFrom (F577*1) (2829084817 <<< 2197) 16, 9, 20, 5, 11⟩), (577,⟨rootFrom (F577*577) (4247309332 <<< 2201) 16, 5, 7, 13, 18⟩)]
private theorem check577 : (certs577.all fun (r,w) => w.check (F577*r) S577) = true := by decide +kernel
private theorem sBound577 : T577 < (S577+1)^2 := by decide +kernel
private theorem matches577 : (certs577.map Prod.fst) = cores (exps577.map Prod.fst) := by decide +kernel
private theorem T_eq_577 : divProd 577 = T577 := by decide +kernel
private theorem fact_577_checked : F577*T577 = factorial 577 := by
  change F577*T577 = factFrom 1 0 (500+77)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_577 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 577) : factorial 577/Q+1 ≠ y^2 := by
  rw [T_eq_577] at hd
  exact exclude exps577 certs577 fact_577_checked (by decide +kernel) (by decide +kernel)
    sBound577 matches577 check577 hQ hd
#print axioms exclude_577
private def F578 : Nat := 0xc470e962fbf7cdeb835d24b3247af8a23d81bff87f0e346603bc784de46ea38778320c6b19bf5e77b904c3d15d63166f5cafae02eee6421f55157d4ced1736f6c6775be422303bd66ff937ff3d6855c22f6b57ea055b37e4942426cb01bb46c2beee5ce1906b280892dbbabc0e46b9f1243294876d236cb7c896bb9fc7ffa76b5dfc2f7022e600088f6dea99d411c7a162e00473123e76f9a4dd0883c1c08a73b726f219756bdb1eeb9a9b29f14d1c1862ee1c8139e7a10cfcb86cfed336b34038faea4e5da671c1a2a9a56c7e9b0db76f4d44d76cd960e162a064a56ca30de3878de9142fb761afbc259f8ac051c17397005bb5d019b9b44fed9506b1dcf0c8422447987cbc270cf9dd5198993877ddaa99a52d07e7d01d4be26e972f3b62f0b46890a6db0b23bab8a4760a28ce97b2c6c403a2e5f71a922820e08377c9ec213cb2d733ed31842a6c7c14eabeef7617d0a9d7d5f93c437d1bc54e780ab3a87dd6d2f6fa3d6fba9e5c07e8e8905d6555c3fe1a11d4c85966dd17f2d63b8be53346ede3927d3d0f825daa8ec5d561869e70389e8a208a74a2426d27cf7c9de7f3feb047a9a4ab4c17287aa4222a10abd4f7e58c460ecfb2e0485242c661da406207f1f630bee95fb57302a6b9a77b3d3dcadaff8da4b737e04938ccdd604295436c225595100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T578 : Nat := 193100552
private def S578 : Nat := 13896
private def exps578 : List (Nat × Nat) := [(2, 3), (17, 6)]
private def certs578 : List (Nat × Gap) := [(1,⟨rootFrom (F578*1) (3762322453 <<< 2192) 16, 12451, 13874, 35, 39⟩), (17,⟨rootFrom (F578*17) (3878113218 <<< 2194) 16, 380, 5763, 567, 8599⟩), (2,⟨rootFrom (F578*2) (2660363720 <<< 2193) 16, 2055, 11087, 863, 4656⟩), (34,⟨rootFrom (F578*34) (2742240155 <<< 2195) 16, 3701, 5072, 8992, 12323⟩)]
private theorem check578 : (certs578.all fun (r,w) => w.check (F578*r) S578) = true := by decide +kernel
private theorem sBound578 : T578 < (S578+1)^2 := by decide +kernel
private theorem matches578 : (certs578.map Prod.fst) = cores (exps578.map Prod.fst) := by decide +kernel
private theorem T_eq_578 : divProd 578 = T578 := by decide +kernel
private theorem fact_578_checked : F578*T578 = factorial 578 := by
  change F578*T578 = factFrom 1 0 (500+78)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_578 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 578) : factorial 578/Q+1 ≠ y^2 := by
  rw [T_eq_578] at hd
  exact exclude exps578 certs578 fact_578_checked (by decide +kernel) (by decide +kernel)
    sBound578 matches578 check578 hQ hd
#print axioms exclude_578
theorem band_569_579 {n Q y : Nat} (lo : 569 ≤ n) (hi : n < 579) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn569 : n=569
  · subst n; exact exclude_569 hQ hd
  by_cases hn570 : n=570
  · subst n; exact exclude_570 hQ hd
  by_cases hn571 : n=571
  · subst n; exact exclude_571 hQ hd
  by_cases hn572 : n=572
  · subst n; exact exclude_572 hQ hd
  by_cases hn573 : n=573
  · subst n; exact exclude_573 hQ hd
  by_cases hn574 : n=574
  · subst n; exact exclude_574 hQ hd
  by_cases hn575 : n=575
  · subst n; exact exclude_575 hQ hd
  by_cases hn576 : n=576
  · subst n; exact exclude_576 hQ hd
  by_cases hn577 : n=577
  · subst n; exact exclude_577 hQ hd
  by_cases hn578 : n=578
  · subst n; exact exclude_578 hQ hd
  omega
end KihelFarey
