module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F259 : Nat := 0xff59881c919a7da8006cae835345a351a6fc678e01195e28dbba89dc677feb69b7ff3b575b700056644bffe5b8d44705f8de95b4444e4c4bbbdc3887c4ae27a6156a415048a74c7adf383df89ca3a1de09e0f6da63ca6adf0f190b866a8e30a9b482e8157581978efadee7fdd916e66098ee7d1b100c0d5c0eafcd9fc0bdcea9d290b03df406a9adf332e0bb72c1a63acb84fd75de9a75754dbae671d6e70c829df6f6ba076caa56d9023f1fde4caccef1211590000000000000000000000000000000000000000000000000000000000000000
private def T259 : Nat := 67081
private def S259 : Nat := 259
private def exps259 : List (Nat × Nat) := [(7, 2), (37, 2)]
private def certs259 : List (Nat × Gap) := [(1,⟨rootFrom (F259*1) (4289508994 <<< 814) 16, 202, 203, 203, 204⟩), (37,⟨rootFrom (F259*37) (3261508073 <<< 817) 16, 23, 151, 39, 256⟩), (7,⟨rootFrom (F259*7) (2837243512 <<< 816) 16, 96, 247, 7, 18⟩), (259,⟨rootFrom (F259*259) (2157284815 <<< 819) 16, 61, 236, 38, 147⟩)]
private theorem check259 : (certs259.all fun (r,w) => w.check (F259*r) S259) = true := by decide +kernel
private theorem sBound259 : T259 < (S259+1)^2 := by decide +kernel
private theorem matches259 : (certs259.map Prod.fst) = cores (exps259.map Prod.fst) := by decide +kernel
private theorem T_eq_259 : divProd 259 = T259 := by decide +kernel
private theorem fact_259_checked : F259*T259 = factorial 259 := by
  change F259*T259 = factFrom 1 0 (200+59)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_259 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 259) : factorial 259/Q+1 ≠ y^2 := by
  rw [T_eq_259] at hd
  exact exclude exps259 certs259 fact_259_checked (by decide +kernel) (by decide +kernel)
    sBound259 matches259 check259 hQ hd
#print axioms exclude_259
private def F260 : Nat := 0xf1df968655a05f803f218d58bde3ea0af847296d5d027bf8844574f51aa3bd5932b083f72c724ed5c27a63ee996e80b9d33709ce8531e6cd1b4f572f6a397279e6418c961dcae2441199635d78783b9f6721ec87ac17bb50395c1107da7492efb4bd532ccd71530860103e18c84250decbf096f273b9d406a42e2c867d23808e34ff1fc69aaa860d20d5443c8585c49bd7a7a85a774f8ebec0856d6e6802e7427307c513f4deac4141bed252283eeedfe3840000000000000000000000000000000000000000000000000000000000000
private def T260 : Nat := 308915776000000
private def S260 : Nat := 17576000
private def exps260 : List (Nat × Nat) := [(2, 12), (5, 6), (13, 6)]
private def certs260 : List (Nat × Gap) := [(1,⟨rootFrom (F260*1) (4174783179 <<< 802) 16, 2005485, 17539282, 62443, 546105⟩), (13,⟨rootFrom (F260*13) (3763098704 <<< 804) 16, 658217, 10847323, 440036, 7251731⟩), (5,⟨rootFrom (F260*5) (2333774745 <<< 804) 16, 9335939, 13648764, 4446042, 6499933⟩), (65,⟨rootFrom (F260*65) (4207272254 <<< 805) 16, 8081785, 17211613, 232897, 495996⟩), (2,⟨rootFrom (F260*2) (2952017496 <<< 803) 16, 3044665, 15676737, 369453, 1902284⟩), (26,⟨rootFrom (F260*26) (2660912612 <<< 805) 16, 16251854, 17360155, 592533, 632941⟩), (10,⟨rootFrom (F260*10) (3300455896 <<< 804) 16, 2653453, 6536843, 4806547, 11841040⟩), (130,⟨rootFrom (F260*130) (2974990741 <<< 806) 16, 1586009, 12185359, 1340643, 10300204⟩)]
private theorem check260 : (certs260.all fun (r,w) => w.check (F260*r) S260) = true := by decide +kernel
private theorem sBound260 : T260 < (S260+1)^2 := by decide +kernel
private theorem matches260 : (certs260.map Prod.fst) = cores (exps260.map Prod.fst) := by decide +kernel
private theorem T_eq_260 : divProd 260 = T260 := by decide +kernel
private theorem fact_260_checked : F260*T260 = factorial 260 := by
  change F260*T260 = factFrom 1 0 (200+60)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_260 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 260) : factorial 260/Q+1 ≠ y^2 := by
  rw [T_eq_260] at hd
  exact exclude exps260 certs260 fact_260_checked (by decide +kernel) (by decide +kernel)
    sBound260 matches260 check260 hQ hd
#print axioms exclude_260
private def F261 : Nat := 0xff6157efdd0e2bdba0114cb69c10ab133ad3463e1bdb2ffba4ceb9bf66a3d45bdb6097198e8d04b12e49a61d03aba3060e33ca4853ec17fb6060820a3a8766184150fadda0209446cf831b2ae468c74b306a5dd4e5c995a3fe8359fc0aa2fa3048b9cb528b0228e65593ec630fa1a2b73d7582a96824ca3351cc8817fe7ebaa426386d98c4b9a11031782702f806e062f9080dcc830b83fb0d5dbfd25392e2ccadf2de05eaa5a471f7d3130a4deb0492e63032e240000000000000000000000000000000000000000000000000000000000000000
private def T261 : Nat := 17779581
private def S261 : Nat := 4216
private def exps261 : List (Nat × Nat) := [(3, 6), (29, 3)]
private def certs261 : List (Nat × Gap) := [(1,⟨rootFrom (F261*1) (4289765290 <<< 818) 16, 1580, 2121, 2021, 2713⟩), (29,⟨rootFrom (F261*29) (2887636634 <<< 821) 16, 681, 1244, 1841, 3363⟩), (3,⟨rootFrom (F261*3) (3715045718 <<< 819) 16, 521, 3446, 324, 2143⟩), (87,⟨rootFrom (F261*87) (2500766682 <<< 822) 16, 2289, 3574, 1507, 2353⟩)]
private theorem check261 : (certs261.all fun (r,w) => w.check (F261*r) S261) = true := by decide +kernel
private theorem sBound261 : T261 < (S261+1)^2 := by decide +kernel
private theorem matches261 : (certs261.map Prod.fst) = cores (exps261.map Prod.fst) := by decide +kernel
private theorem T_eq_261 : divProd 261 = T261 := by decide +kernel
private theorem fact_261_checked : F261*T261 = factorial 261 := by
  change F261*T261 = factFrom 1 0 (200+61)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_261 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 261) : factorial 261/Q+1 ≠ y^2 := by
  rw [T_eq_261] at hd
  exact exclude exps261 certs261 fact_261_checked (by decide +kernel) (by decide +kernel)
    sBound261 matches261 check261 hQ hd
#print axioms exclude_261
private def F262 : Nat := 0x10870b609fa59c7d5439eba12ca6c002e864a87cbb6b350b827afdf6e631a56e12bce882d6ba5a40a8beb84e8e231c508c5c64b794627e52970bcb7afece614d5b0f3fc4507c01d04358fc9c3cade8fd3316ee5bf508d5b85bd1b0db128191f0f9f8e3accdd6cc434a23daf40d405eabc293a80bc923fae960347dacd53ebe690ee1a766fc2f403d9dc961334055a46fdeaaeb744db3d030106fadce05d8f5107a8e3aa2218f441a4d6fdbf8377fcb9653a92bfe2a30ee0000000000000000000000000000000000000000000000000000000000000000
private def T262 : Nat := 68644
private def S262 : Nat := 262
private def exps262 : List (Nat × Nat) := [(2, 2), (131, 2)]
private def certs262 : List (Nat × Gap) := [(1,⟨rootFrom (F262*1) (2182597660 <<< 827) 16, 89, 119, 181, 242⟩), (131,⟨rootFrom (F262*131) (3122621504 <<< 830) 16, 14, 193, 9, 124⟩), (2,⟨rootFrom (F262*2) (3086659212 <<< 827) 16, 173, 200, 141, 163⟩), (262,⟨rootFrom (F262*262) (2208026840 <<< 831) 16, 124, 195, 131, 206⟩)]
private theorem check262 : (certs262.all fun (r,w) => w.check (F262*r) S262) = true := by decide +kernel
private theorem sBound262 : T262 < (S262+1)^2 := by decide +kernel
private theorem matches262 : (certs262.map Prod.fst) = cores (exps262.map Prod.fst) := by decide +kernel
private theorem T_eq_262 : divProd 262 = T262 := by decide +kernel
private theorem fact_262_checked : F262*T262 = factorial 262 := by
  change F262*T262 = factFrom 1 0 (200+62)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_262 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 262) : factorial 262/Q+1 ≠ y^2 := by
  rw [T_eq_262] at hd
  exact exclude exps262 certs262 fact_262_checked (by decide +kernel) (by decide +kernel)
    sBound262 matches262 check262 hQ hd
#print axioms exclude_262
private def F263 : Nat := 0x114fb2e6c0b7d31d35cc7ad1dd68d8760bb20e8a45be969b82371b2a2fb4582a7f1865f9ab3148b061bf63c427d8be944e44766e5927fa1839bd96ad600be2e2aa34c4e67bdd235647caa0f7157e985dd51730c1c973b4fb0e0c6ea2362e3f00cb93b558ebc9d00b2b13f642483140291fd9f0aff839f3bb99887af29b8bac28c25a52fb5a7cede589d90213528eb4303cd63e86ddb32b3b97f739a81f17f30fb69e2161f9eeb3711cc3fe02c901971a00b8ddd843e92809780000000000000000000000000000000000000000000000000000000000000000
private def T263 : Nat := 263
private def S263 : Nat := 16
private def exps263 : List (Nat × Nat) := [(263, 1)]
private def certs263 : List (Nat × Gap) := [(1,⟨rootFrom (F263*1) (2233752293 <<< 835) 16, 15, 16, 1, 1⟩), (263,⟨rootFrom (F263*263) (2264085915 <<< 839) 16, 11, 13, 6, 7⟩)]
private theorem check263 : (certs263.all fun (r,w) => w.check (F263*r) S263) = true := by decide +kernel
private theorem sBound263 : T263 < (S263+1)^2 := by decide +kernel
private theorem matches263 : (certs263.map Prod.fst) = cores (exps263.map Prod.fst) := by decide +kernel
private theorem T_eq_263 : divProd 263 = T263 := by decide +kernel
private theorem fact_263_checked : F263*T263 = factorial 263 := by
  change F263*T263 = factFrom 1 0 (200+63)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_263 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 263) : factorial 263/Q+1 ≠ y^2 := by
  rw [T_eq_263] at hd
  exact exclude exps263 certs263 fact_263_checked (by decide +kernel) (by decide +kernel)
    sBound263 matches263 check263 hQ hd
#print axioms exclude_263
private def F264 : Nat := 0xe569c4393e073060cb58abb931cef11758be41c8ed38d6032c60e73578efe20b14c816c7061a8d7e6161c3998658297c20d66631a1b332f07fe9c663b94001862b97bf7adcd2188dddb0831b700f81d95d223e8e80635d24e1d1d90ec3016566baf83ce0bb508c76496f29a140520a83326d328df37dabb25ce4c873309258b97dcd83cd477c649b3466bbc5403ead14f50ba2104ccbd1c85dceea626f5addb581e1dd44961136e583012631077b44900e56a71da400000000000000000000000000000000000000000000000000000000000
private def T264 : Nat := 23595621172490797056
private def S264 : Nat := 4857532416
private def exps264 : List (Nat × Nat) := [(2, 24), (3, 8), (11, 8)]
private def certs264 : List (Nat × Gap) := [(1,⟨rootFrom (F264*1) (4065828287 <<< 810) 16, 458270254, 708228723, 2700113249, 4172860319⟩), (11,⟨rootFrom (F264*11) (3371206723 <<< 812) 16, 74146368, 3435511805, 64371797, 2982614988⟩), (3,⟨rootFrom (F264*3) (3521110584 <<< 811) 16, 1885512855, 1894573822, 3306218983, 3322107255⟩), (33,⟨rootFrom (F264*33) (2919550663 <<< 813) 16, 1718634847, 2308603036, 2135438120, 2868485377⟩), (2,⟨rootFrom (F264*2) (2874974753 <<< 811) 16, 2252905627, 3076919243, 1600498290, 2185890047⟩), (22,⟨rootFrom (F264*22) (2383803135 <<< 813) 16, 1056744548, 3253489251, 612263871, 1885028815⟩), (6,⟨rootFrom (F264*6) (2489801172 <<< 812) 16, 2062868059, 3114616759, 1961664639, 2961815000⟩), (66,⟨rootFrom (F264*66) (4128868144 <<< 813) 16, 253407670, 812027781, 1430754301, 4584755624⟩)]
private theorem check264 : (certs264.all fun (r,w) => w.check (F264*r) S264) = true := by decide +kernel
private theorem sBound264 : T264 < (S264+1)^2 := by decide +kernel
private theorem matches264 : (certs264.map Prod.fst) = cores (exps264.map Prod.fst) := by decide +kernel
private theorem T_eq_264 : divProd 264 = T264 := by decide +kernel
private theorem fact_264_checked : F264*T264 = factorial 264 := by
  change F264*T264 = factFrom 1 0 (200+64)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_264 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 264) : factorial 264/Q+1 ≠ y^2 := by
  rw [T_eq_264] at hd
  exact exclude exps264 certs264 fact_264_checked (by decide +kernel) (by decide +kernel)
    sBound264 matches264 check264 hQ hd
#print axioms exclude_264
private def F265 : Nat := 0x11b7b28a89a5eb6b545fdc02ecf5c80be525b8d7f66a46a3ce996cfac8ac4a2cb386e34bef6bd444381634a0d1b7b3d627e48f4ef202b9f4bfaf2b736fac8708493064730462b84d58c070c1f437c131e7f2a1fde1b6268a7c6a7d6d1518ee6dc3cbbbafa06a791f3bf01d08ba5e9a4523777a2b679f0e312df3807d4feb996825580946bf0e885eb2d93d815c5fc2233dc81268c3533cd227844d650865954b294d9d6573eef58a22f715074212051f7931211e65a00bf718400000000000000000000000000000000000000000000000000000000000000000
private def T265 : Nat := 70225
private def S265 : Nat := 265
private def exps265 : List (Nat × Nat) := [(5, 2), (53, 2)]
private def certs265 : List (Nat × Gap) := [(1,⟨rootFrom (F265*1) (2259810017 <<< 839) 16, 2, 11, 47, 258⟩), (53,⟨rootFrom (F265*53) (4112916312 <<< 841) 16, 23, 262, 18, 205⟩), (5,⟨rootFrom (F265*5) (2526544407 <<< 840) 16, 1, 3, 88, 263⟩), (265,⟨rootFrom (F265*265) (2299190115 <<< 843) 16, 220, 227, 63, 65⟩)]
private theorem check265 : (certs265.all fun (r,w) => w.check (F265*r) S265) = true := by decide +kernel
private theorem sBound265 : T265 < (S265+1)^2 := by decide +kernel
private theorem matches265 : (certs265.map Prod.fst) = cores (exps265.map Prod.fst) := by decide +kernel
private theorem T_eq_265 : divProd 265 = T265 := by decide +kernel
private theorem fact_265_checked : F265*T265 = factorial 265 := by
  change F265*T265 = factFrom 1 0 (200+65)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_265 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 265) : factorial 265/Q+1 ≠ y^2 := by
  rw [T_eq_265] at hd
  exact exclude exps265 certs265 fact_265_checked (by decide +kernel) (by decide +kernel)
    sBound265 matches265 check265 hQ hd
#print axioms exclude_265
private def F266 : Nat := 0x10ec6c5aa469f9c4a78615be348ebb5b3b4cfd3c17addb4c9519b1d0b21ad2207e92b8ebbacc7aa1c40aa21bfd96ca936ade22d9c2d915d0c677f802b790596e08a928f55ae9b45c0bb2d54f6bcf1998abfe58d4736d66c024343e06df8d0336006b084f3db67a1c833e76507510c8968b84f4262cee5219ef911a99c5e33f0c088ac3d998070c07f2a470d1c6f395e996543403a7280b3c7f1b9ab45d56561268e7334b52d6f19e3a14ed73d5adeceac33962987237992e280000000000000000000000000000000000000000000000000000000000000000
private def T266 : Nat := 5006411536
private def S266 : Nat := 70756
private def exps266 : List (Nat × Nat) := [(2, 4), (7, 4), (19, 4)]
private def certs266 : List (Nat × Gap) := [(1,⟨rootFrom (F266*1) (2208591167 <<< 835) 16, 11213, 56012, 4866, 24307⟩), (19,⟨rootFrom (F266*19) (2406756427 <<< 837) 16, 9605, 44566, 13126, 60903⟩), (7,⟨rootFrom (F266*7) (2921691488 <<< 836) 16, 59186, 62537, 42089, 44472⟩), (133,⟨rootFrom (F266*133) (3183839485 <<< 838) 16, 50898, 61981, 9961, 12130⟩), (2,⟨rootFrom (F266*2) (3123419583 <<< 835) 16, 50602, 68953, 11471, 15631⟩), (38,⟨rootFrom (F266*38) (3403667580 <<< 837) 16, 443, 18662, 1242, 52321⟩), (14,⟨rootFrom (F266*14) (4131895728 <<< 836) 16, 41816, 63953, 19513, 29843⟩), (266,⟨rootFrom (F266*266) (2251314490 <<< 839) 16, 11445, 39926, 8921, 31121⟩)]
private theorem check266 : (certs266.all fun (r,w) => w.check (F266*r) S266) = true := by decide +kernel
private theorem sBound266 : T266 < (S266+1)^2 := by decide +kernel
private theorem matches266 : (certs266.map Prod.fst) = cores (exps266.map Prod.fst) := by decide +kernel
private theorem T_eq_266 : divProd 266 = T266 := by decide +kernel
private theorem fact_266_checked : F266*T266 = factorial 266 := by
  change F266*T266 = factFrom 1 0 (200+66)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_266 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 266) : factorial 266/Q+1 ≠ y^2 := by
  rw [T_eq_266] at hd
  exact exclude exps266 certs266 fact_266_checked (by decide +kernel) (by decide +kernel)
    sBound266 matches266 check266 hQ hd
#print axioms exclude_266
private def F267 : Nat := 0x12ea043b65803c442363ae48bbea6f7997c6933adce96acd309f4accf687677083c4a96f0032cd25a73654d7153900576b02b759ff6dd4ac53f2ba4a6986b636695d80d02dfb1eaaba72c59d438a91a1cac4209425315e9107d3175ec221db41e888176e14f7b7996ed05bb81b57cd735b0afda975b3b5f3d014b37b2dfe69b7816f79016ead4f36b88354f416fbe475f15c79a7d1bbe29eb2da9c12cb75dd403f1ccab7b44fdd55026c2de56aa62d2a560c1fead83ad00e1c757f800000000000000000000000000000000000000000000000000000000000000000
private def T267 : Nat := 71289
private def S267 : Nat := 267
private def exps267 : List (Nat × Nat) := [(3, 2), (89, 2)]
private def certs267 : List (Nat × Gap) := [(1,⟨rootFrom (F267*1) (2334871723 <<< 847) 16, 77, 265, 34, 117⟩), (89,⟨rootFrom (F267*89) (2753391973 <<< 850) 16, 5, 6, 221, 265⟩), (3,⟨rootFrom (F267*3) (4044116453 <<< 847) 16, 16, 37, 109, 252⟩), (267,⟨rootFrom (F267*267) (2384507395 <<< 851) 16, 121, 205, 85, 144⟩)]
private theorem check267 : (certs267.all fun (r,w) => w.check (F267*r) S267) = true := by decide +kernel
private theorem sBound267 : T267 < (S267+1)^2 := by decide +kernel
private theorem matches267 : (certs267.map Prod.fst) = cores (exps267.map Prod.fst) := by decide +kernel
private theorem T_eq_267 : divProd 267 = T267 := by decide +kernel
private theorem fact_267_checked : F267*T267 = factorial 267 := by
  change F267*T267 = factFrom 1 0 (200+67)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_267 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 267) : factorial 267/Q+1 ≠ y^2 := by
  rw [T_eq_267] at hd
  exact exclude exps267 certs267 fact_267_checked (by decide +kernel) (by decide +kernel)
    sBound267 matches267 check267 hQ hd
#print axioms exclude_267
private def F268 : Nat := 0x12c5f312143b4ab39eb867e826455ef0c1b47f473cef3126ffdc616c01ae4795c498ebd2431db8bfefebf51b3d9bae649154d3d198b4357b0a6d2a9fe469c49dd1b476763c2e3f11c11441539948647fffb15d8aa89bbf7838288a601a1974d48fa2a6a732f8e8a425f71e3e6a9bb50c6064570dab2d41e53630c6a1b537d85b02d59c48fee858e81864ab9cf8b7507df996f4f1563dda9cc844d433f1edc86e438bfa85d72da322e4bd37595160ff1d17d9fc230106d97d8dab4c780000000000000000000000000000000000000000000000000000000000000000
private def T268 : Nat := 19248832
private def S268 : Nat := 4387
private def exps268 : List (Nat × Nat) := [(2, 6), (67, 3)]
private def certs268 : List (Nat × Gap) := [(1,⟨rootFrom (F268*1) (2326159515 <<< 847) 16, 1923, 4346, 50, 113⟩), (67,⟨rootFrom (F268*67) (2380054530 <<< 850) 16, 29, 3703, 16, 2043⟩), (2,⟨rootFrom (F268*2) (3289686335 <<< 847) 16, 2500, 3841, 2761, 4242⟩), (134,⟨rootFrom (F268*134) (3365905395 <<< 850) 16, 1609, 3905, 1698, 4121⟩)]
private theorem check268 : (certs268.all fun (r,w) => w.check (F268*r) S268) = true := by decide +kernel
private theorem sBound268 : T268 < (S268+1)^2 := by decide +kernel
private theorem matches268 : (certs268.map Prod.fst) = cores (exps268.map Prod.fst) := by decide +kernel
private theorem T_eq_268 : divProd 268 = T268 := by decide +kernel
private theorem fact_268_checked : F268*T268 = factorial 268 := by
  change F268*T268 = factFrom 1 0 (200+68)
  rw [factFrom_add, anchor_200]
  decide +kernel
theorem exclude_268 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 268) : factorial 268/Q+1 ≠ y^2 := by
  rw [T_eq_268] at hd
  exact exclude exps268 certs268 fact_268_checked (by decide +kernel) (by decide +kernel)
    sBound268 matches268 check268 hQ hd
#print axioms exclude_268
theorem band_259_269 {n Q y : Nat} (lo : 259 ≤ n) (hi : n < 269) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn259 : n=259
  · subst n; exact exclude_259 hQ hd
  by_cases hn260 : n=260
  · subst n; exact exclude_260 hQ hd
  by_cases hn261 : n=261
  · subst n; exact exclude_261 hQ hd
  by_cases hn262 : n=262
  · subst n; exact exclude_262 hQ hd
  by_cases hn263 : n=263
  · subst n; exact exclude_263 hQ hd
  by_cases hn264 : n=264
  · subst n; exact exclude_264 hQ hd
  by_cases hn265 : n=265
  · subst n; exact exclude_265 hQ hd
  by_cases hn266 : n=266
  · subst n; exact exclude_266 hQ hd
  by_cases hn267 : n=267
  · subst n; exact exclude_267 hQ hd
  by_cases hn268 : n=268
  · subst n; exact exclude_268 hQ hd
  omega
end KihelFarey
