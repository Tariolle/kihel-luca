module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F469 : Nat := 0x20d5b41041a55218ce0e74555d82efc7e3866c2b1503de77ff898e9afbef06eee37dd06f70eb5bae9eddd26e5d729eae9493d60b1ec34f77e7aaee1e7d010d6544f2e9cca2e076e2db71d724796f064bcdb8980a23e29af3dfbbf6f6cbf331bcb9184c53a075aa945158261d2fafd41867166f17d410b96dc00610fb44a87862e8cca443914f5a3014528b62d17e246cf9bca526665380d67b46314b7eef722ed130440481e92d902fd69e9735a614ddf4d435f5fb4874b041bf17716a2bac8cb214adb6ef45d8354edc97ca6e501d67a84471f52ec353c96b3284ecb08be8f7778b51b26daa1edd8625d9572ef5100d2e81c66e3620da9e34fddcc3a6474e9ffbb86c533641c186a3063291a2515e42a746df29277cfb3a34d8a2f13b0db1e875da845c642c0d2c8b8a4445786e38679574cd979e2e2ccad74e7774a9f682f122772b9dafc0291585c8308caf259d1f39277afb8c29ee76cce672dfa054b23fdb51edc3d898e117f27ba0f2822518be7f8747aa4eaa7cfa980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T469 : Nat := 219961
private def S469 : Nat := 469
private def exps469 : List (Nat × Nat) := [(7, 2), (67, 2)]
private def certs469 : List (Nat × Gap) := [(1,⟨rootFrom (F469*1) (3076358342 <<< 1705) 16, 20, 467, 3, 70⟩), (67,⟨rootFrom (F469*67) (3147634785 <<< 1708) 16, 319, 416, 148, 193⟩), (7,⟨rootFrom (F469*7) (4069639558 <<< 1706) 16, 196, 277, 317, 448⟩), (469,⟨rootFrom (F469*469) (4163929430 <<< 1709) 16, 293, 347, 331, 392⟩)]
private theorem check469 : (certs469.all fun (r,w) => w.check (F469*r) S469) = true := by decide +kernel
private theorem sBound469 : T469 < (S469+1)^2 := by decide +kernel
private theorem matches469 : (certs469.map Prod.fst) = cores (exps469.map Prod.fst) := by decide +kernel
private theorem T_eq_469 : divProd 469 = T469 := by decide +kernel
private theorem fact_469_checked : F469*T469 = factorial 469 := by
  change F469*T469 = factFrom 1 0 (400+69)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_469 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 469) : factorial 469/Q+1 ≠ y^2 := by
  rw [T_eq_469] at hd
  exact exclude exps469 certs469 fact_469_checked (by decide +kernel) (by decide +kernel)
    sBound469 matches469 check469 hQ hd
#print axioms exclude_469
private def F470 : Nat := 0x11cef6b7109cca8fa062251d213a7be7cc338e81ef5e106290e998895c7f0aca6947fd0b82ea404e7f1087af794d5aee39b9c7dda84963d6349ed82185a156459facff3d46e340241394bc296ba8497159514d96d3855d09b28b7dea23183ee20c226b528268e5d215870c7c0e88b53af1577c9bb5fd0257e45643a5668239125109c87ee66f4c9adaf2f80dbe05ed210204c796932c5e3f8a06a5eda1f446bfed8d7d442cf46d04d267862b238b02318586776183f539f49e5bd45568a20132992114f20316ff1611ad3d517ecee8a8502b854eb9d146544503097ad3f81a21097e761d8f3f1bcfa72227277f9443f18693e1b78704fc110903d0d46af13ae13d8ab117368d528e25a80a62948b5cbca8eeef02fd45a6959dde78f0d3c22c2c7285ce26e0a950f4549c9f49a689d35ea910b38c9034921474c7588d417089cdf6272a420b9b3174f9cd795820100509e32d283fdc6feafd87452480d6f002611f8dce2064116ee85c239fbc136c3b76736691d92c0944b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T470 : Nat := 48796810000
private def S470 : Nat := 220900
private def exps470 : List (Nat × Nat) := [(2, 4), (5, 4), (47, 4)]
private def certs470 : List (Nat × Gap) := [(1,⟨rootFrom (F470*1) (2265598562 <<< 1701) 16, 25449, 187852, 26563, 196075⟩), (47,⟨rootFrom (F470*47) (3883040300 <<< 1703) 16, 67, 1165, 12645, 219872⟩), (5,⟨rootFrom (F470*5) (2533016197 <<< 1702) 16, 5263, 220066, 145, 6063⟩), (235,⟨rootFrom (F470*235) (2170685518 <<< 1705) 16, 14739, 15731, 194534, 207627⟩), (2,⟨rootFrom (F470*2) (3204040212 <<< 1701) 16, 192, 689, 61457, 220541⟩), (94,⟨rootFrom (F470*94) (2745724128 <<< 1704) 16, 112993, 131691, 116081, 135290⟩), (10,⟨rootFrom (F470*10) (3582225859 <<< 1702) 16, 4661, 17190, 57865, 213409⟩), (470,⟨rootFrom (F470*470) (3069812899 <<< 1705) 16, 28344, 102397, 43093, 155680⟩)]
private theorem check470 : (certs470.all fun (r,w) => w.check (F470*r) S470) = true := by decide +kernel
private theorem sBound470 : T470 < (S470+1)^2 := by decide +kernel
private theorem matches470 : (certs470.map Prod.fst) = cores (exps470.map Prod.fst) := by decide +kernel
private theorem T_eq_470 : divProd 470 = T470 := by decide +kernel
private theorem fact_470_checked : F470*T470 = factorial 470 := by
  change F470*T470 = factFrom 1 0 (400+70)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_470 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 470) : factorial 470/Q+1 ≠ y^2 := by
  rw [T_eq_470] at hd
  exact exclude exps470 certs470 fact_470_checked (by decide +kernel) (by decide +kernel)
    sBound470 matches470 check470 hQ hd
#print axioms exclude_470
private def F471 : Nat := 0x6df87ca8c76aa7734bc3d8657693924665d1dc16e2b82348254844e0f4bd2609b9311bf9282600a16cdf9ae9b55fc158430bcc0149b35ee119f87384257e0095f58038ea0041cb3f6ba050e8a5bdef6370c5792e893a7bcfac433542ca4168a5c12ba0393981a6d164c3194c27e288051e001497cb242a4277d0320331d77b99c4e877c70ac995cd3dbc3fad36e32d4ce32d86e5ae53bbf47832ab3cea3242bf5d7a7efe1606a7f875eb02d9878b8682f2add906da0a1b5587b3c92a404978fbcab42b2d2ad1bf7df100051083c609287f32065fb08a562cc37d7ff5361ae4f7f217307858e5df8fd73634a78138462d865937a36711be7e22906656730f6bb266a6bd5f0354b9b495f64f735c73c97a71c7c1777a9a9557afa8bba80748400171ac4c0cfff6c4449e5c7815d1643bd4c25f1282d48285fb02bc5543a7faabec41d72d8f2ec9823dd59d07bb4a2b27e4114ea4661055fe49312b178ca2e82baf2473056592a1f515b2e04a408c09ac062aa025d8dccb5d05dfd3f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T471 : Nat := 221841
private def S471 : Nat := 471
private def exps471 : List (Nat × Nat) := [(3, 2), (157, 2)]
private def certs471 : List (Nat × Gap) := [(1,⟨rootFrom (F471*1) (2814999221 <<< 1714) 16, 396, 457, 13, 15⟩), (157,⟨rootFrom (F471*157) (2204489946 <<< 1718) 16, 260, 317, 333, 406⟩), (3,⟨rootFrom (F471*3) (2437860837 <<< 1715) 16, 413, 419, 69, 70⟩), (471,⟨rootFrom (F471*471) (3818288591 <<< 1718) 16, 17, 127, 49, 366⟩)]
private theorem check471 : (certs471.all fun (r,w) => w.check (F471*r) S471) = true := by decide +kernel
private theorem sBound471 : T471 < (S471+1)^2 := by decide +kernel
private theorem matches471 : (certs471.map Prod.fst) = cores (exps471.map Prod.fst) := by decide +kernel
private theorem T_eq_471 : divProd 471 = T471 := by decide +kernel
private theorem fact_471_checked : F471*T471 = factorial 471 := by
  change F471*T471 = factFrom 1 0 (400+71)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_471 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 471) : factorial 471/Q+1 ≠ y^2 := by
  rw [T_eq_471] at hd
  exact exclude exps471 certs471 fact_471_checked (by decide +kernel) (by decide +kernel)
    sBound471 matches471 check471 hQ hd
#print axioms exclude_471
private def F472 : Nat := 0x3b6483a4cfc99291e62e97df02d9ad14f88d530ef05fae3709c36d96c3bc551aa2cc6b00e84b1ff93f6767830e9379a16c6acb5084223635480dcc7dfde1c4f9b28c810e165989e307afebcc31b9d567a002bc110441a6661280ad260f7f50d2c84d1c4e49694b45f91c5ad9eb17471025044a9b77aabc2e5461ac34d3c0b0e30c06cdc5d1817ee8039d3051d4e653d8e052e009c09754e9a82ed5c70c0f0f61da3ca9d9c88706e956e6830c1c4ff36ca5b428e8f7c8c6b7fcd6c65ecef77b1b44a302ad9f0d037990979a4cec2fb57e979d0869298d997f066952a4a9ee6463e4b9459afe5da8733cfec6efc5fbff6b946bc3b99683edde562ec109cb2ec2a548e71b76ca5bdcbef77afde8c0adff0db27265f0e6acc9c9083eb7f2a8d304c932c25729b95c5d43bf0f668cca88678b65d5ede23db20d66768d05a1de9df0a946b181edabb9a91a6712b6500addbc38977a576733e0e097270c7a572652edc8e5e16c1d896ec2d89d871deca5bb41fa0e7dd094683a7c0cde492800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T472 : Nat := 49632710656
private def S472 : Nat := 222784
private def exps472 : List (Nat × Nat) := [(2, 12), (59, 4)]
private def certs472 : List (Nat × Gap) := [(1,⟨rootFrom (F472*1) (4137482467 <<< 1709) 16, 12908, 213809, 757, 12539⟩), (59,⟨rootFrom (F472*59) (3972575732 <<< 1712) 16, 24634, 174111, 21321, 150695⟩), (2,⟨rootFrom (F472*2) (2925641909 <<< 1710) 16, 5429, 23705, 48528, 211891⟩), (118,⟨rootFrom (F472*118) (2809035239 <<< 1713) 16, 21263, 42602, 108833, 218055⟩)]
private theorem check472 : (certs472.all fun (r,w) => w.check (F472*r) S472) = true := by decide +kernel
private theorem sBound472 : T472 < (S472+1)^2 := by decide +kernel
private theorem matches472 : (certs472.map Prod.fst) = cores (exps472.map Prod.fst) := by decide +kernel
private theorem T_eq_472 : divProd 472 = T472 := by decide +kernel
private theorem fact_472_checked : F472*T472 = factorial 472 := by
  change F472*T472 = factFrom 1 0 (400+72)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_472 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 472) : factorial 472/Q+1 ≠ y^2 := by
  rw [T_eq_472] at hd
  exact exclude exps472 certs472 fact_472_checked (by decide +kernel) (by decide +kernel)
    sBound472 matches472 check472 hQ hd
#print axioms exclude_472
private def F473 : Nat := 0x1737766471985b2187a8c05fa3c314c589e847598732007de84475edf40cfddadfbeae12ba2f308ed5979326a99f0f089e0b5cd4a34f32464c848a9f6e1c2380fd196559145df0572963dfa7f799ce83bcd5b2bd40063a058416c81a8ae2ddce349a987bbd0b507a5fb9b26684105abf4b7489e7d909f372326b3c49ace73afad8652356bc00f9caa86840e97f7c8b3e8a2552e7a5188bdc1d6e006cc50d3eb38bbbd0327790cf6f386ad85ac0b10e0f39c4d48adc0916a00003a7f22454e623b32e53e9581de9747c97866895343d5d4ea7704581b46cf7664956d6335ebc077bf9f84584b4ea6c2a5dee0a26359db5df56fae8355c376eda8fe0f07f3114cab81bc1078e401f79ec0d07720ab33b006f007c242bfed9422c492b462a8afc9a450bda0f03cd75299d8c1d20ddc872a740ba64498473d66669f60f705ff426b5ab473174950b58fd667a7b8c1c14cbbbc327bbdf2ea564ee08e206ac6d0f58c3c3de158e0ac8920443a70bdb779ebe0401be62f7c3c8225c068392d6e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T473 : Nat := 223729
private def S473 : Nat := 473
private def exps473 : List (Nat × Nat) := [(11, 2), (43, 2)]
private def certs473 : List (Nat × Gap) := [(1,⟨rootFrom (F473*1) (2586840514 <<< 1723) 16, 237, 377, 215, 342⟩), (43,⟨rootFrom (F473*43) (4240761910 <<< 1725) 16, 56, 81, 289, 418⟩), (11,⟨rootFrom (F473*11) (4289789688 <<< 1724) 16, 167, 189, 372, 421⟩), (473,⟨rootFrom (F473*473) (3516254020 <<< 1727) 16, 315, 377, 188, 225⟩)]
private theorem check473 : (certs473.all fun (r,w) => w.check (F473*r) S473) = true := by decide +kernel
private theorem sBound473 : T473 < (S473+1)^2 := by decide +kernel
private theorem matches473 : (certs473.map Prod.fst) = cores (exps473.map Prod.fst) := by decide +kernel
private theorem T_eq_473 : divProd 473 = T473 := by decide +kernel
private theorem fact_473_checked : F473*T473 = factorial 473 := by
  change F473*T473 = factFrom 1 0 (400+73)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_473 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 473) : factorial 473/Q+1 ≠ y^2 := by
  rw [T_eq_473] at hd
  exact exclude exps473 certs473 fact_473_checked (by decide +kernel) (by decide +kernel)
    sBound473 matches473 check473 hQ hd
#print axioms exclude_473
private def F474 : Nat := 0xc7c70ff59c347c375428d6b211ffa958a32234dbc13b2d854f95ae10a83c1104052632f4e56eff909d44880ac9f6d0844eba6d9e91dc23ab9ce05a2420c44b6bda24c290511940776c9d6177b55f83e6d9e583ec29cff1dff1203ff388e0cf6fa55a5b77aac739eb673dec28089ff0ca334b3122526505959395ef571112388338d795ba5109ff53e17ed3328e9c962ccb5c052dc2a84b5efbcf77bb8de3fa962f328000ef7392c9930c649c98311776d149b66cadc892c0eba22265ee240867c431983a3aaeb144fbe85e5510dacb170041edf373c499086acfaf9f7ac91c077a36d25329ae740e7784fffc0e21a1fdac0d82cd8db34184929760d44a0b606e269f46758497aa3f37ed5d662694485118f01b02f76e44d8d578dd732c2a755c736b873233a0e973ee693c7b2695478a63f49e7786fbfadec3210b6b7bdb930f3c5dc11b5b987828a691204e5813846bf1aa190c0c2e785e5fe53978f7bd28d0220cc2d95b65ef6b28f5211fde3aa99fd58d3c03105e7a45fa7de7900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T474 : Nat := 50479304976
private def S474 : Nat := 224676
private def exps474 : List (Nat × Nat) := [(2, 4), (3, 4), (79, 4)]
private def certs474 : List (Nat × Gap) := [(1,⟨rootFrom (F474*1) (3794139202 <<< 1718) 16, 148239, 181787, 144461, 177154⟩), (79,⟨rootFrom (F474*79) (4215380859 <<< 1721) 16, 24572, 200749, 5853, 47818⟩), (3,⟨rootFrom (F474*3) (3285820935 <<< 1719) 16, 34616, 40843, 160411, 189267⟩), (237,⟨rootFrom (F474*237) (3650626911 <<< 1722) 16, 43397, 99459, 69771, 159904⟩), (2,⟨rootFrom (F474*2) (2682861559 <<< 1719) 16, 6549, 212183, 854, 27669⟩), (158,⟨rootFrom (F474*158) (2980724391 <<< 1722) 16, 68677, 144730, 62597, 131917⟩), (6,⟨rootFrom (F474*6) (2323426265 <<< 1720) 16, 103711, 158543, 116272, 177745⟩), (474,⟨rootFrom (F474*474) (2581383044 <<< 1723) 16, 9040, 53999, 32559, 194486⟩)]
private theorem check474 : (certs474.all fun (r,w) => w.check (F474*r) S474) = true := by decide +kernel
private theorem sBound474 : T474 < (S474+1)^2 := by decide +kernel
private theorem matches474 : (certs474.map Prod.fst) = cores (exps474.map Prod.fst) := by decide +kernel
private theorem T_eq_474 : divProd 474 = T474 := by decide +kernel
private theorem fact_474_checked : F474*T474 = factorial 474 := by
  change F474*T474 = factFrom 1 0 (400+74)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_474 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 474) : factorial 474/Q+1 ≠ y^2 := by
  rw [T_eq_474] at hd
  exact exclude exps474 certs474 fact_474_checked (by decide +kernel) (by decide +kernel)
    sBound474 matches474 check474 hQ hd
#print axioms exclude_474
private def F475 : Nat := 0x2aa0375b2442c92aee176a4cf293958513726064925ad25f526c0db02001760cc3193ebcdcae04a3235387243cf9b69fec40e4e68e762e81000aa08ac21bce0a9e200d9349ec5a69db0ee7691c4529efc6082da048a4c0a1169ef332beceac4bf804e21ad2c747c32969c160148caa0656ecf56726c09d08d9d048968edb87a0f18e0fa19df67dc440eb891a1de3fbf9cb4a17599a614544bae5c57ea16a5c1f40f5d1eb1948cf9ae05b9f409380da0bd6523b7300bea0660449301ebacae0c4a183d8df2b8826e20fae1578428ae8e75ab5a85dedd08b1f6f4316b50fa7559fed9e2cd6cce93eba19e2e1bef365904610ab74a3031cae50142c0e0e3393825b9e6933482c22d50459f56ab74bab70aaf9c535418eb06f769af1e7d8405ad688fb1759600f8363512c55c701fc7322a1f6620ae943c7502b0d757810c16f6229f8c362ac6d1b74f0b66a640656ee15a5d7fb5f7017e902b4ab43cd21560e951572d530df9580e37a5eaafabfac6c51b65be8e85ea9024a1893d7ea82531000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T475 : Nat := 107171875
private def S475 : Nat := 10352
private def exps475 : List (Nat × Nat) := [(5, 6), (19, 3)]
private def certs475 : List (Nat × Gap) := [(1,⟨rootFrom (F475*1) (3505148106 <<< 1727) 16, 779, 5361, 906, 6235⟩), (19,⟨rootFrom (F475*19) (3819646594 <<< 1729) 16, 1319, 9059, 1084, 7445⟩), (5,⟨rootFrom (F475*5) (3918874718 <<< 1728) 16, 198, 10183, 7, 360⟩), (95,⟨rootFrom (F475*95) (4270494717 <<< 1730) 16, 4435, 7009, 3079, 4866⟩)]
private theorem check475 : (certs475.all fun (r,w) => w.check (F475*r) S475) = true := by decide +kernel
private theorem sBound475 : T475 < (S475+1)^2 := by decide +kernel
private theorem matches475 : (certs475.map Prod.fst) = cores (exps475.map Prod.fst) := by decide +kernel
private theorem T_eq_475 : divProd 475 = T475 := by decide +kernel
private theorem fact_475_checked : F475*T475 = factorial 475 := by
  change F475*T475 = factFrom 1 0 (400+75)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_475 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 475) : factorial 475/Q+1 ≠ y^2 := by
  rw [T_eq_475] at hd
  exact exclude exps475 certs475 fact_475_checked (by decide +kernel) (by decide +kernel)
    sBound475 matches475 check475 hQ hd
#print axioms exclude_475
private def F476 : Nat := 0xc40744abbd3dbf23ccbae16f7677f8a63d57585b83e56ba4cd7e06d282deeaa2ac0eae4224d258deda137058f455e1307df1ef55f5d5a4c083cb32e69599eb5ac9751a3745c0ccc0b40a212fee44ae48fa4a48559185bdd7ef2a6dff12f061cfef18986253d1eb8bcb45a1f7be55d9b3f3aeda78a5a5ddb5c5a44060b0a71f3e8eb285cc4a8d58960a57e2942b1e83c049f0768103474ac5871ebd0d136f53b3f874092b9d1b470e9aa15fdfd345e2fbb6a6ddc04fbc55b041ee420592134ebd96dd52028e69729770f8c1a9859cbec1890cedfefe47f55c0fd4321c0c24618cfc233bcac4d2c7e1f95524796df45b6869d6f900ed6d7372f43a88eb47affefb76dede584608044319729762ef487c04f802081b752ee5641ab85668e596f8af977965a434e65cc624d839dbdff0cc2f996d2c38e73f9854a89c605672872cd3d114512cec814dd146bd60dcb402bb26524bf0d92855c520732af351a320a2c5bfab8f602c94ca263b5209837ebeb02c2469c7f3046a2554a387be614000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T476 : Nat := 11631660463230976
private def S476 : Nat := 107850176
private def exps476 : List (Nat × Nat) := [(2, 12), (7, 6), (17, 6)]
private def certs476 : List (Nat × Gap) := [(1,⟨rootFrom (F476*1) (3758368564 <<< 1718) 16, 33841697, 75035895, 30481393, 67585222⟩), (17,⟨rootFrom (F476*17) (3874037643 <<< 1720) 16, 58299829, 74977173, 47757328, 61418867⟩), (7,⟨rootFrom (F476*7) (2485927139 <<< 1720) 16, 8429960, 39328563, 15867587, 74027563⟩), (119,⟨rootFrom (F476*119) (2562435043 <<< 1722) 16, 2082666, 5423627, 39627275, 103196364⟩), (2,⟨rootFrom (F476*2) (2657567898 <<< 1719) 16, 71956855, 97303899, 31954094, 43210031⟩), (34,⟨rootFrom (F476*34) (2739358288 <<< 1721) 16, 13719519, 21684274, 63670846, 100634437⟩), (14,⟨rootFrom (F476*14) (3515631875 <<< 1720) 16, 7484095, 55794261, 12077556, 90038717⟩), (238,⟨rootFrom (F476*238) (3623830390 <<< 1722) 16, 33513035, 45756153, 48702812, 66495121⟩)]
private theorem check476 : (certs476.all fun (r,w) => w.check (F476*r) S476) = true := by decide +kernel
private theorem sBound476 : T476 < (S476+1)^2 := by decide +kernel
private theorem matches476 : (certs476.map Prod.fst) = cores (exps476.map Prod.fst) := by decide +kernel
private theorem T_eq_476 : divProd 476 = T476 := by decide +kernel
private theorem fact_476_checked : F476*T476 = factorial 476 := by
  change F476*T476 = factFrom 1 0 (400+76)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_476 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 476) : factorial 476/Q+1 ≠ y^2 := by
  rw [T_eq_476] at hd
  exact exclude exps476 certs476 fact_476_checked (by decide +kernel) (by decide +kernel)
    sBound476 matches476 check476 hQ hd
#print axioms exclude_476
private def F477 : Nat := 0x91d43d98582ed609b27836ae52f5ab8b7aebbf4addf2f700c5c40ee8447579366f01ee1a64404f4cae030d62eac7c5b07b064ed8ba2861c34a038800938075dcc82e1f053aac6a1f73b23ad191c3c13be4beb101bbf0267b717d6a6938d18688591f47a856b72525c3fb950d53e4c697919b75ba01a53b81f7ed341e2f79b7b77fcda42b41ee418ccadd731c53923b678ffc267e629cc1d10e45e0e9cedc90de0cc9e183459880e4fa4b5dcfa04952480d9d3a65395a4e072bdb82fdd30b6f5695c737eb1c7cd3609c1227e1f99cb9f4b49f862f90e1ca977ba49fe07002024646344abd135f7a5f314abc1998c3cd18fa8ca54af176b7c3c55e1b837a8dbca838177263b62aaca625d53cb1b4a7800f7eb86b924c87687e813336a25ca068953394feafb34613388ac2986179af89f881f0c8e539401d9d1da09381b5984925491ac52ddc931b273300d1d8915697aa2f1632ec646c0f449e6115fa6daaacaa2f89c29d7fc07898bcd4244a27d562947430d0445753cf77aa7cb8c3f601034000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T477 : Nat := 108531333
private def S477 : Nat := 10417
private def exps477 : List (Nat × Nat) := [(3, 6), (53, 3)]
private def certs477 : List (Nat × Gap) := [(1,⟨rootFrom (F477*1) (3241618663 <<< 1736) 16, 3634, 9791, 1485, 4001⟩), (53,⟨rootFrom (F477*53) (2949917511 <<< 1739) 16, 40, 671, 591, 9914⟩), (3,⟨rootFrom (F477*3) (2807324112 <<< 1737) 16, 5361, 8756, 2975, 4859⟩), (159,⟨rootFrom (F477*159) (2554703504 <<< 1740) 16, 367, 6143, 302, 5055⟩)]
private theorem check477 : (certs477.all fun (r,w) => w.check (F477*r) S477) = true := by decide +kernel
private theorem sBound477 : T477 < (S477+1)^2 := by decide +kernel
private theorem matches477 : (certs477.map Prod.fst) = cores (exps477.map Prod.fst) := by decide +kernel
private theorem T_eq_477 : divProd 477 = T477 := by decide +kernel
private theorem fact_477_checked : F477*T477 = factorial 477 := by
  change F477*T477 = factFrom 1 0 (400+77)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_477 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 477) : factorial 477/Q+1 ≠ y^2 := by
  rw [T_eq_477] at hd
  exact exclude exps477 certs477 fact_477_checked (by decide +kernel) (by decide +kernel)
    sBound477 matches477 check477 hQ hd
#print axioms exclude_477
private def F478 : Nat := 0x1f93b8e5c2d65b9ce113f6d4300507c5ddf4640e5e21ee8a5e1d455a2e4d77803181de75e1f688a7b0e7a2953a6141655cd36bed23b75d2a6e22411e4af948925afc8d5ca2ad0fe9ab0579d19f4b7c5d8beda98c95aed9a9ebcfda7b892856e73cbf99a000f324cc8056c976f6f519f7562339878bbf8cf2c5c8b82a1ed2aa6f4e91530874dbc24957c457c51b7ac9293e41ccce840b37483f251a14853f62103b1e0ecf8b4c5e5e8b10be0667d4af14b58c5c18fe4155c5fa3269becca836ad6d4540371c5b965be50b381a4a08a1bee9c992295e8b6bf44b535c21c706849615761cd0364f29089addd81524ff8a1a2052cb59bcb7bc45fee45c34d114616ebb6a83d421d110a1157929e7da9b2ba983d1bd25b14da0929fbb2eb4b724fd4d767fcdd6dbc4e65ebc34faa8c4e0181c6d7bcf11efe8668def0ce2db6ebdf8dd5db02f767053e62297f0622cd9014240e8b9e4ec66a9260daf789d1d0a7e90d83c0034b981e96f4388fcb7fb4f6abeff6201a5f78696b57d636b7da4b426f4bfd29e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T478 : Nat := 228484
private def S478 : Nat := 478
private def exps478 : List (Nat × Nat) := [(2, 2), (239, 2)]
private def certs478 : List (Nat × Gap) := [(1,⟨rootFrom (F478*1) (3016862963 <<< 1745) 16, 104, 237, 165, 376⟩), (239,⟨rootFrom (F478*239) (2914973099 <<< 1749) 16, 49, 396, 37, 299⟩), (2,⟨rootFrom (F478*2) (4266488518 <<< 1745) 16, 35, 239, 64, 437⟩), (478,⟨rootFrom (F478*478) (4122394490 <<< 1749) 16, 70, 229, 129, 422⟩)]
private theorem check478 : (certs478.all fun (r,w) => w.check (F478*r) S478) = true := by decide +kernel
private theorem sBound478 : T478 < (S478+1)^2 := by decide +kernel
private theorem matches478 : (certs478.map Prod.fst) = cores (exps478.map Prod.fst) := by decide +kernel
private theorem T_eq_478 : divProd 478 = T478 := by decide +kernel
private theorem fact_478_checked : F478*T478 = factorial 478 := by
  change F478*T478 = factFrom 1 0 (400+78)
  rw [factFrom_add, anchor_400]
  decide +kernel
theorem exclude_478 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 478) : factorial 478/Q+1 ≠ y^2 := by
  rw [T_eq_478] at hd
  exact exclude exps478 certs478 fact_478_checked (by decide +kernel) (by decide +kernel)
    sBound478 matches478 check478 hQ hd
#print axioms exclude_478
theorem band_469_479 {n Q y : Nat} (lo : 469 ≤ n) (hi : n < 479) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn469 : n=469
  · subst n; exact exclude_469 hQ hd
  by_cases hn470 : n=470
  · subst n; exact exclude_470 hQ hd
  by_cases hn471 : n=471
  · subst n; exact exclude_471 hQ hd
  by_cases hn472 : n=472
  · subst n; exact exclude_472 hQ hd
  by_cases hn473 : n=473
  · subst n; exact exclude_473 hQ hd
  by_cases hn474 : n=474
  · subst n; exact exclude_474 hQ hd
  by_cases hn475 : n=475
  · subst n; exact exclude_475 hQ hd
  by_cases hn476 : n=476
  · subst n; exact exclude_476 hQ hd
  by_cases hn477 : n=477
  · subst n; exact exclude_477 hQ hd
  by_cases hn478 : n=478
  · subst n; exact exclude_478 hQ hd
  omega
end KihelFarey
