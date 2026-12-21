module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F599 : Nat := 0x8ef1ed956b015a30905686d0136458fd6b7ded935664e54ced31fe62eabc362e5410e858d3a5bf30a04fbeca1b93f6912f6e27c01bf570f4eedac463805f60c09d4e6b17352e92feb780bd2d3cd6bce0af34b8dcb96b10121abf8b2ee2330b6a14f20555dc75a273d27d604c72fd720517ddf79428594fd3311257f449a3cfc453a8ff918be5d1977cfaba0c3461f21f88746ad0c20b3dacfbc5f33218e65b8b9a84e5554d366b0b08ef7522f71dc0868b8db4b893fab3477e3521529b99331a75e089a4359bed2d633aa2eefcf9288228207f391f690353a9ece132997f07a8f831f9fda4ebdbe13660751eb79c9b7fa2e85cb3ed92803c1f6bc95e6ceccb3d2d0cf55e77261d8146eef35078c16f983eb8ba3c2a2fb55e832e6cfd897645d4428b0f0ee1b3ff410a072db11f71cbd2cc31788b7ca39d8588638469e6cc6f3717ae241e78c1540ab13eb67f03cb78204a765f8a6d98a6d9a3ee60ca21f0e08743443f8efdb47c9388d1af59c8184b9edb1c197afb9808c7a39b1f6ea4a54310f8c41be7facf29c073c6c2cfa703d6c6f7887fb325f19b68e72b76b99b49dee2ef747287f9931b83ca07c61965b7bd3c260cfd5c29a05b39ce0c58745a343444bb3f3ce8f3a9b021c0f27f27de9b71b260ed284187617b6a9cc9ec533e5ba01a42821e98a144c58536759a4415093687b3de7f0fd9134fb516acf137e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T599 : Nat := 599
private def S599 : Nat := 24
private def exps599 : List (Nat × Nat) := [(599, 1)]
private def certs599 : List (Nat × Gap) := [(1,⟨rootFrom (F599*1) (3209404158 <<< 2298) 16, 2, 9, 5, 22⟩), (599,⟨rootFrom (F599*599) (2454640208 <<< 2303) 16, 5, 21, 1, 4⟩)]
private theorem check599 : (certs599.all fun (r,w) => w.check (F599*r) S599) = true := by decide +kernel
private theorem sBound599 : T599 < (S599+1)^2 := by decide +kernel
private theorem matches599 : (certs599.map Prod.fst) = cores (exps599.map Prod.fst) := by decide +kernel
private theorem T_eq_599 : divProd 599 = T599 := by decide +kernel
private theorem fact_599_checked : F599*T599 = factorial 599 := by
  change F599*T599 = factFrom 1 0 (500+99)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_599 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 599) : factorial 599/Q+1 ≠ y^2 := by
  rw [T_eq_599] at hd
  exact exclude exps599 certs599 fact_599_checked (by decide +kernel) (by decide +kernel)
    sBound599 matches599 check599 hQ hd
#print axioms exclude_599
private def F600 : Nat := 0x74ddf0dba4c528c5a318377103c9efb402a0e7098d9a4bf5fa204124c6a8779109910d6ddbd7f458e25dbdbf91c5126d8afd945f1eeb721ac2568f0aab9223641936e2a99868b8e8bdc1ed3c4052783165f8815769f4327833dabdd22951a3bdc5821508240feedfa25e73656e435712fe0d7fe7ab7759500e53fc3a89f3ffca67c01005ac832389f98de9ed09e969b48ca21536c2d099c804bfb7d27638abf8088ded813131b6f74778c82eea8e068c4a992c8f90512a6e91040ffd4ae1f9081ad16428c3c6779eddc0b4e932331ca6eb0ef258e4cfac28d77d47597141960c432ea8d022d22cbf507072e3f63c8a28f8e16436f3bd1a76fbd1b1fdb7aa7731af7f1ca97bc78360b92986f63dcd771c06dc52858951c57c1d62651316ab2e3945a91f73a6a07093ff7174d2c99f72f4f7b2990bdb81a79bec04e82c7f3114b785063b3382c9bc713aeec626db5c0a01471148df479b21ad210dcd23b2f56dcc5e99e79cc01937301df235b387d066058857d4175b4e933a58dfe9a4b7b80032948203339a83b4272d263bfd269d7535f4c40d19284420e721b64df035082a38bd2dfb5394250704eba0d1a85e92240631c2999bbdade39e3653a6fe6c70a3877a40e0f05b272bcc32bbcd9bf033abb70cdc14e2d5ccad17b045548e9c35c7abc47b68f105325d8824153d3844e531d7b5d5ce539300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T600 : Nat := 2176782336000000000000000000000000
private def S600 : Nat := 46656000000000000
private def exps600 : List (Nat × Nat) := [(2, 36), (3, 12), (5, 24)]
private def certs600 : List (Nat × Gap) := [(1,⟨rootFrom (F600*1) (2901922071 <<< 2252) 16, 24073089958915618, 46525699767337209, 128306448879175, 247975948619543⟩), (5,⟨rootFrom (F600*5) (3244447508 <<< 2253) 16, 5873167662199685, 40371253190388899, 3710523691095149, 25505570420925870⟩), (3,⟨rootFrom (F600*3) (2513138234 <<< 2253) 16, 12177503017111194, 15954696674072297, 28097740037851037, 36813041138313402⟩), (15,⟨rootFrom (F600*15) (2809773963 <<< 2254) 16, 28308982289124818, 36884131447693279, 9640742020513631, 12561044841040736⟩), (2,⟨rootFrom (F600*2) (4103937550 <<< 2252) 16, 4231545295420, 4893331938193, 40344475516210597, 46654093668049491⟩), (10,⟨rootFrom (F600*10) (2294170834 <<< 2254) 16, 7712661452634204, 25429109741201407, 11140413098320219, 36730613547512383⟩), (6,⟨rootFrom (F600*6) (3554114174 <<< 2253) 16, 22561071639791699, 24035919837085012, 23068286421573342, 24576291944834797⟩), (30,⟨rootFrom (F600*30) (3973620446 <<< 2254) 16, 20281527070113188, 41089800962475671, 5659108755424079, 11465194488635766⟩)]
private theorem check600 : (certs600.all fun (r,w) => w.check (F600*r) S600) = true := by decide +kernel
private theorem sBound600 : T600 < (S600+1)^2 := by decide +kernel
private theorem matches600 : (certs600.map Prod.fst) = cores (exps600.map Prod.fst) := by decide +kernel
private theorem T_eq_600 : divProd 600 = T600 := by decide +kernel
private theorem fact_600_checked : F600*T600 = factorial 600 := by
  change F600*T600 = factFrom 1 0 (600+0)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_600 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 600) : factorial 600/Q+1 ≠ y^2 := by
  rw [T_eq_600] at hd
  exact exclude exps600 certs600 fact_600_checked (by decide +kernel) (by decide +kernel)
    sBound600 matches600 check600 hQ hd
#print axioms exclude_600
private def F601 : Nat := 0x30fe96c5130d96281e30d034086d886a581c48f25c801401c65a7f276a61a378100b4d8b1606d2d04c2a652e28c4ce6652283afaddf53787cb701688f4ab70daf4cab53f93d7e71cf2e84d9725d6bffbe8bd4b8e93435ca19c8fffd60142abdd0b8ed5e9265087bebfb8be0623f7b35913e6b1d015766096ac55400a784f7801d406b01ca459b4bef2b3b5cd97e2442b63d69aee6e4a37532ec9a0737f3dd08790e5a5d4a537735f67bf86ff8c8000117d8c015db5a450fbb49778dc5ed9d9de8540065d3ae9e2226aff448176cfec2ce07de76b15ae8fc66881734dc65164a19f95ad25ba4b613ca891be9497c1dae216d7b16a21a11318db6b03246fc8874707556d87b1499de3e3ce7d80686b98de481b73c1081b9b23956965164461fc3e1910c698c34720308c4e66deb1fd9272cfc1c2c79b27da491937d00e063db8ec7b8b4d5c3bb68f6cac31352ff7ce78bbdd55a38e23c16ecc1faa7fc7b7f31e0d0c83bfe2e4202124d74892a07f4fa7c7422c9911c184e39e6128f69d7dc9aec52cabc36a9a5c8a58f90eb39c89481658f12e9678e8b4d81acc1fcb30ece429377b3fc31370003651c33a7b1b8b77a289c230bac4db3a78d4878a063f5d3cdd9c40c7d441fe27fca109b07daa2bd1fa4fba2db928b9c55efb921e4b92a6230a979024b639a36260cd4122fdf06ecfc8e3321bf63ff01098f55af625ab7d34300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T601 : Nat := 601
private def S601 : Nat := 24
private def exps601 : List (Nat × Nat) := [(601, 1)]
private def certs601 : List (Nat × Gap) := [(1,⟨rootFrom (F601*1) (3757885007 <<< 2307) 16, 2, 3, 15, 22⟩), (601,⟨rootFrom (F601*601) (2878927605 <<< 2312) 16, 2, 11, 3, 16⟩)]
private theorem check601 : (certs601.all fun (r,w) => w.check (F601*r) S601) = true := by decide +kernel
private theorem sBound601 : T601 < (S601+1)^2 := by decide +kernel
private theorem matches601 : (certs601.map Prod.fst) = cores (exps601.map Prod.fst) := by decide +kernel
private theorem T_eq_601 : divProd 601 = T601 := by decide +kernel
private theorem fact_601_checked : F601*T601 = factorial 601 := by
  change F601*T601 = factFrom 1 0 (600+1)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_601 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 601) : factorial 601/Q+1 ≠ y^2 := by
  rw [T_eq_601] at hd
  exact exclude exps601 certs601 fact_601_checked (by decide +kernel) (by decide +kernel)
    sBound601 matches601 check601 hQ hd
#print axioms exclude_601
private def F602 : Nat := 0x8d865072ae2c146af243f877791877d924a732f9d476ffca22fb4c5e88d131487691bd40dc1f7d38215b57a8a42a1cf69a8b8df382effc7dbea99a21a523555bd890ec2b2a8493a4c3a462588469e655334d13779fe00a4295d6ab7db593f9214581073976ec6b99147ac824d802be2e5c4ec4805fcc24de025fb5aa03c3109f5b0b370c7ddd3a04553fca30f92b467cf4b83addb852e066be14fbb071294d857c009b9e88c238a845a76e8245f28a6f3ff97a6eb385408113bd25cc77850a7476c4746d97998ae34fe4b5c7cf0fdc3dfbb3e72540c0d9898f003fb185c998831e238bacc60662a464cf7d903f0fdc023709f46a8dd86de10cbde5ba1b31ff8f33bcec1379f90f07ef92fe9fa12acc011e465340ca56b54e0f4e607e4c43dab7ffe1a779097ec646642bb3b425ecc4aa1d20f4314453ab8590fc74a40b5ac1b4cd3c4c27092dfeebe9c6139039c9a133375c0f7dd3e272682f5f8fa66e98c83721a7528ddb60daa868820d0c0eafd81136b67897c21d853c2b77ca077ab356dd872b776ff65e738746c2a11c35978128e93e4ffe9511d9cc70a21bd96c65d9236fd5c2fe0dd787b7d5106bcffd19da684c06335b4ac48fd7f3574f84b327df03eaa13da51ec461ab8755f21e635e44659b91fa15aab137e8079db80a7e95f09ff6a03c2ee8a4c67f3f5bbff5e916205919c5897b1b2ff4a5340fb647e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T602 : Nat := 131336659216
private def S602 : Nat := 362404
private def exps602 : List (Nat × Nat) := [(2, 4), (7, 4), (43, 4)]
private def certs602 : List (Nat × Gap) := [(1,⟨rootFrom (F602*1) (3193419306 <<< 2298) 16, 5637, 200504, 6698, 238243⟩), (43,⟨rootFrom (F602*43) (2617581348 <<< 2301) 16, 189635, 300758, 163537, 259367⟩), (7,⟨rootFrom (F602*7) (4224496657 <<< 2299) 16, 82775, 308023, 79762, 296811⟩), (301,⟨rootFrom (F602*301) (3462734641 <<< 2302) 16, 21383, 189282, 31936, 282697⟩), (2,⟨rootFrom (F602*2) (2258088446 <<< 2299) 16, 5682, 14135, 140873, 350447⟩), (86,⟨rootFrom (F602*86) (3701819042 <<< 2301) 16, 101523, 346522, 22423, 76535⟩), (14,⟨rootFrom (F602*14) (2987170234 <<< 2300) 16, 26736, 151055, 45215, 255459⟩), (602,⟨rootFrom (F602*602) (2448523146 <<< 2303) 16, 90207, 244412, 66923, 181325⟩)]
private theorem check602 : (certs602.all fun (r,w) => w.check (F602*r) S602) = true := by decide +kernel
private theorem sBound602 : T602 < (S602+1)^2 := by decide +kernel
private theorem matches602 : (certs602.map Prod.fst) = cores (exps602.map Prod.fst) := by decide +kernel
private theorem T_eq_602 : divProd 602 = T602 := by decide +kernel
private theorem fact_602_checked : F602*T602 = factorial 602 := by
  change F602*T602 = factFrom 1 0 (600+2)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_602 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 602) : factorial 602/Q+1 ≠ y^2 := by
  rw [T_eq_602] at hd
  exact exclude exps602 certs602 fact_602_checked (by decide +kernel) (by decide +kernel)
    sBound602 matches602 check602 hQ hd
#print axioms exclude_602
private def F603 : Nat := 0x30c041ca5c43ae8c1b513ebf336557dd8a48ed270173c543c926ec6e887fada174d8974046354b8b6d185aba5169f650ba9685eba825b65070b4e040a0bc6a5bf9f3b08be2eef7b3774b59193046ef9bb1a1c638f257756d10c1d893ce801a33dafb3d68cf0abdfac73dceeb6d550451d971d841c193e23da3ef1e771d258c5039ad19065d0feabb6b05bea21558c3c062ec8705bedbf9362be41561ca9530ac75e7336fbb0cc322d010e8da9b1b9e110e42003123428f34ced0d49a34ef50a4438ce035731e1864642b1939cd004ee2e47317902e9a6c3b2458e4960509e259538f5d3a0763c1f2ed575fd99657e73b1823499d1cf779513983fb622faa1b7df17014f6af6a4af6575e24e5e53c763c91e202929222991a8165d8e17b94aab56bab575608d9975c99d3fa8c677a9adcb369ac0debda49ffca870525fef89464711949fff311613cd732f0df14632f85768c291052e32fdc7e94c5bdef3c8e42358348651250c03533a2c445f3e14b2249b8e84a012dcb543e561631e9300adc7e8a45712bb6a97086e69fa111aa15487832da3304fbcd137c264776cb3e961e75aca5b41d0f676553a5861a8047383d705ea74fc094667148dcf7a0b6a3688ecf849ae7139274a6191c57efc72818953fc793140b07422017fd50e9da28211b6c25ce1c26e2056ff473326c5728da42bdaa585895f2187fa11a4db035f8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T603 : Nat := 219256227
private def S603 : Nat := 14807
private def exps603 : List (Nat × Nat) := [(3, 6), (67, 3)]
private def certs603 : List (Nat × Gap) := [(1,⟨rootFrom (F603*1) (3748535740 <<< 2307) 16, 12513, 14272, 2440, 2783⟩), (67,⟨rootFrom (F603*67) (3835385926 <<< 2310) 16, 569, 575, 14320, 14471⟩), (3,⟨rootFrom (F603*3) (3246327178 <<< 2308) 16, 6228, 7133, 7625, 8733⟩), (201,⟨rootFrom (F603*201) (3321541645 <<< 2311) 16, 1513, 7572, 2810, 14063⟩)]
private theorem check603 : (certs603.all fun (r,w) => w.check (F603*r) S603) = true := by decide +kernel
private theorem sBound603 : T603 < (S603+1)^2 := by decide +kernel
private theorem matches603 : (certs603.map Prod.fst) = cores (exps603.map Prod.fst) := by decide +kernel
private theorem T_eq_603 : divProd 603 = T603 := by decide +kernel
private theorem fact_603_checked : F603*T603 = factorial 603 := by
  change F603*T603 = factFrom 1 0 (600+3)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_603 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 603) : factorial 603/Q+1 ≠ y^2 := by
  rw [T_eq_603] at hd
  exact exclude exps603 certs603 fact_603_checked (by decide +kernel) (by decide +kernel)
    sBound603 matches603 check603 hQ hd
#print axioms exclude_603
private def F604 : Nat := 0x727398684043873557b8896f8e6e1d725b8dded433a2407109c26b69440f111198602cde666eccf5eb95c958120dbb36c976c90012f43b45f87d84a59c2ae903f8cf6e18f1b69c9af31b7e2a69037e95d7304dd753cb55a9ba39349a3a4c149941db6140b160905448f136b1f3d34bdf3157b14d276f45707210853a08f8ca26a8e9b2b95abaedd841a5ebb36bafd3fe062a433cbb70834aaf86127363689df5eb714d2f78860f6d564b6ba4033982b6927f153582cd65c77a7b998074e89664d409c59d0e698549cbef9560d65f2b358ca83cde3ff302136526cdec6ab28f3f1a68658c61e4cd482cd5b9c342747f5d5f11368f2557846f99f8a6ff6f3613141317b80853cc395bb6e017fda22d37048bd78e6290d77895fecbe8c8fcdc4abbb556b5a1752c25c68e40ecf6948ee224cc449d4c42958262d6e1ea90efcfca76a413ef2f2b5325689bb2027dcffc63dc82cf87923a4e0f2e488e5d11ec1caf1579150acc62b5fa90f0021a3daac026a5f4fd37514845d256409acefa9a09fdcbbe3ce04f6f9d9949c6974bb674321cf5b8d9046d8a21c0fbe887de84172fa7800ba8566b24e4416e483263d4ca66aa0ccc448af620512f273bc82368a7cf309ef7f6ff432f2fd39b9dca706ee2e0145d01cf739eb10b21567a7db20d170e26fa60616f2ee028360bc681c5b1208226cee62765a5d222a5dfc9bbc0fd5e07d6ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T604 : Nat := 220348864
private def S604 : Nat := 14844
private def exps604 : List (Nat × Nat) := [(2, 6), (151, 3)]
private def certs604 : List (Nat × Gap) := [(1,⟨rootFrom (F604*1) (2871776962 <<< 2312) 16, 8641, 13310, 1934, 2979⟩), (151,⟨rootFrom (F604*151) (2205561632 <<< 2316) 16, 6005, 10863, 3047, 5512⟩), (2,⟨rootFrom (F604*2) (4061305927 <<< 2312) 16, 139, 889, 2315, 14806⟩), (302,⟨rootFrom (F604*302) (3119135173 <<< 2316) 16, 161, 661, 3561, 14620⟩)]
private theorem check604 : (certs604.all fun (r,w) => w.check (F604*r) S604) = true := by decide +kernel
private theorem sBound604 : T604 < (S604+1)^2 := by decide +kernel
private theorem matches604 : (certs604.map Prod.fst) = cores (exps604.map Prod.fst) := by decide +kernel
private theorem T_eq_604 : divProd 604 = T604 := by decide +kernel
private theorem fact_604_checked : F604*T604 = factorial 604 := by
  change F604*T604 = factFrom 1 0 (600+4)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_604 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 604) : factorial 604/Q+1 ≠ y^2 := by
  rw [T_eq_604] at hd
  exact exclude exps604 certs604 fact_604_checked (by decide +kernel) (by decide +kernel)
    sBound604 matches604 check604 hQ hd
#print axioms exclude_604
private def F605 : Nat := 0x10d24659a3247fdefe6abbd4ec5c9d615a48b5f3d44f848c889e5b65bf6a9e84926822f9b1ebbe38aadcd77100cdfba7e485e1fe5da98ef15927b114fed22ca68b9f9c76608a124de166996b8089a5aa03c0d1ebf18a07a430be25ab30e1622c94d6d17399cae133a053351aef7ed7b28576812fe68ed275542c36b4cb2d5aae5635be634b139a692b1f043621d4b9a9f24d0bdfad6b553a9a094bc2458e074822ff5e240ea1b3a292664b9ab4672cb9a73604a2de5e41b0402ef175dc07cc2e3795ce34cf7636ceb26c0f59dbdbaa830d35f8c3152cca33f4bd00b984ae846fb08cec27ab719d4dad202c43860ce6bd8d06fb5bd5a77e088fa1f55d6fcbe58b868af6bc073d2f748342e9e75480adce8bc51acf2a62768ce56d586f55c36ecd0c6b8f991ee580c5f0d4fc35dd4676de3144ad12dcd72580af46891a251fdddffd3bc2336ba8ec05e29a2518e21706a483816ee7c0175c85d23fc5481993e7b30c587cf82e959386656c5433aa32796b88871935177b976b52bdd0460fa083bf3be4392e1fe598f68b1a22ae1096315ed52a5f52d508bf617e400f2fefc0250b0e8c53c782cd060f90274c7fbd1a6b8bc519b98e1b8aea9a555ebd9924e7a4300265eea96846498041b4580669de7341f4e4d3d9723301a73dcd2bb804ca8756e9d6aa2bea2bd9ad30720c4962fe06d9d92455bbcd2fd5400054aa3e50c8fda15800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T605 : Nat := 221445125
private def S605 : Nat := 14881
private def exps605 : List (Nat × Nat) := [(5, 3), (11, 6)]
private def certs605 : List (Nat × Gap) := [(1,⟨rootFrom (F605*1) (2201916076 <<< 2317) 16, 9438, 11201, 5075, 6023⟩), (11,⟨rootFrom (F605*11) (3651464721 <<< 2318) 16, 2272, 4327, 5591, 10648⟩), (5,⟨rootFrom (F605*5) (2461817013 <<< 2318) 16, 1627, 9566, 2482, 14593⟩), (55,⟨rootFrom (F605*55) (4082461667 <<< 2319) 16, 170, 1719, 1369, 13843⟩)]
private theorem check605 : (certs605.all fun (r,w) => w.check (F605*r) S605) = true := by decide +kernel
private theorem sBound605 : T605 < (S605+1)^2 := by decide +kernel
private theorem matches605 : (certs605.map Prod.fst) = cores (exps605.map Prod.fst) := by decide +kernel
private theorem T_eq_605 : divProd 605 = T605 := by decide +kernel
private theorem fact_605_checked : F605*T605 = factorial 605 := by
  change F605*T605 = factFrom 1 0 (600+5)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_605 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 605) : factorial 605/Q+1 ≠ y^2 := by
  rw [T_eq_605] at hd
  exact exclude exps605 certs605 fact_605_checked (by decide +kernel) (by decide +kernel)
    sBound605 matches605 check605 hQ hd
#print axioms exclude_605
private def F606 : Nat := 0x10bcfde4cab3207180f1774ea67e58a71d632fb267035b6f6fb5e127e3ec79f7924486f6b607f88b8acd1417d3b12f1882486f81efdc2e97c685d99d0d4b9d235bf412e2768d7bd90872b16e8a132ecb9e85e21169828260e0ae78f87b9c6a96d6b3fbc14fcb5e0bcdc0b6b0aec73f82a236e7c89a8f33bba395071b736ba9080ba787bc4d772297524d5a4545b4dbca90a1336dd89a5b7673c5ced80bd9785c802ac1c022f2cdab3c9ca61ac8914c890477b1f2613ef1c222f7e096c8ae8594b129c66d34b39555727fb957a2093eb21ca5765e535e271863587ab0abe55a7780222fbc9867941a9fcbde4dd9b8b1045555fbbe586f7871c60f0e8498844af482969a19cbedbf38f795c470d68412eec7c5d51ff7bb68b23dbe71bb9a6eefec1564196ebc2cb3089ab57d3d2baccb795d57250346369f6c518e1b375693aacdfad6a58b28a23e2c3c48dcaeb1e827c88a74513ecfcd944eae1dc64a208c1204751730b0b4ebcbc73835b96fb7e6c50e481eef51af625bf742f55eaad87dff9bbeda86dde493555d57252f55a572bf6502575e75e309c7021dc36d0fe1f8faba220c5b80dd6bfc4bd2c70ec22b470a43c0f25480b7d237efff05763c69d9823b6ae45fd02f825583185f71ec88857c2b8b81706cfffe9d2b09772351ea5ac7f8564186f49fb485ead4d32152e2a3d0a02474024a8163bf86d27ec92eadee0a6f3900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T606 : Nat := 134862279696
private def S606 : Nat := 367236
private def exps606 : List (Nat × Nat) := [(2, 4), (3, 4), (101, 4)]
private def certs606 : List (Nat × Gap) := [(1,⟨rootFrom (F606*1) (2196468037 <<< 2317) 16, 33265, 239323, 38012, 273475⟩), (101,⟨rootFrom (F606*101) (2759278823 <<< 2320) 16, 12948, 46099, 92899, 330750⟩), (3,⟨rootFrom (F606*3) (3804394238 <<< 2317) 16, 155506, 261983, 142521, 240107⟩), (303,⟨rootFrom (F606*303) (2389605557 <<< 2321) 16, 246319, 327078, 30409, 40379⟩), (2,⟨rootFrom (F606*2) (3106274888 <<< 2317) 16, 153920, 231099, 180979, 271726⟩), (202,⟨rootFrom (F606*202) (3902209533 <<< 2320) 16, 95427, 124810, 239800, 313637⟩), (6,⟨rootFrom (F606*6) (2690112964 <<< 2318) 16, 156704, 280901, 137677, 246794⟩), (606,⟨rootFrom (F606*606) (3379412587 <<< 2321) 16, 1879, 30050, 21340, 341281⟩)]
private theorem check606 : (certs606.all fun (r,w) => w.check (F606*r) S606) = true := by decide +kernel
private theorem sBound606 : T606 < (S606+1)^2 := by decide +kernel
private theorem matches606 : (certs606.map Prod.fst) = cores (exps606.map Prod.fst) := by decide +kernel
private theorem T_eq_606 : divProd 606 = T606 := by decide +kernel
private theorem fact_606_checked : F606*T606 = factorial 606 := by
  change F606*T606 = factFrom 1 0 (600+6)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_606 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 606) : factorial 606/Q+1 ≠ y^2 := by
  rw [T_eq_606] at hd
  exact exclude exps606 certs606 fact_606_checked (by decide +kernel) (by decide +kernel)
    sBound606 matches606 check606 hQ hd
#print axioms exclude_606
private def F607 : Nat := 0x20d950c2ba2bac3ad0fc9722749ec444a79642cce13f16286d876d840cb1471b70d5cbf313f7010e64a60982c3925e5d14cadad2639c7bed52e256daa01769559a3f98d5b4bc0cb2db97c693e6991bf040355cf409226608f177bcad23567de4c987d622564229b37cd4eb48bd5ee5a19ba4beb6df34f14cd0aa480f3c05e320de43a4051f5123ab8dd8e2292f583dd78934978211fffe8170a6238b3a8e0fb7b69e6d1211e715fe7aeef185669787729029a98315b0f0ee3a0e9da36cd276846b523afe12a8098d9a6b1332123c56e8c7d5f111cdea1dc4aa76dfb8b9c38a7d99a8af2a03af59f387a87465c36c300201598d03ad2559129e4aaf4b7ec48ccf86e9708f44f46c400ec64586f3755ab78f816f801c1c6b5fb610ded98b92a915740ff57ceb1ea61ae3eff00c9db055939ef2a6a71eb4bfc2852d86e151b83baf0c89a2dff01595fd020544b02d8cf1dfc8db034f1e38fb5b4784d10f29043c770767c8ceacbc0180d15d3a7b5ffc1fe0c4f44e1b3bc8ff880b61247a635a7e7f56072509675da579f381d996a4ba2b2bad4db14eceac200bd94911d84678f1226a80272857f14e931763ce3cc7f98ba80e7c85dd9db3eb39ecc1754a1ac57c90aa8d90de7457c652513e399065f49e1fd1a80a8b740430510e060e337adcff21eb665670ab96071036542d3dd3194d1df620b4947a733fb1823c55caccf4706a00be42a679000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T607 : Nat := 607
private def S607 : Nat := 24
private def exps607 : List (Nat × Nat) := [(607, 1)]
private def certs607 : List (Nat × Gap) := [(1,⟨rootFrom (F607*1) (3077019257 <<< 2335) 16, 8, 19, 3, 7⟩), (607,⟨rootFrom (F607*607) (2369051935 <<< 2340) 16, 1, 5, 5, 24⟩)]
private theorem check607 : (certs607.all fun (r,w) => w.check (F607*r) S607) = true := by decide +kernel
private theorem sBound607 : T607 < (S607+1)^2 := by decide +kernel
private theorem matches607 : (certs607.map Prod.fst) = cores (exps607.map Prod.fst) := by decide +kernel
private theorem T_eq_607 : divProd 607 = T607 := by decide +kernel
private theorem fact_607_checked : F607*T607 = factorial 607 := by
  change F607*T607 = factFrom 1 0 (600+7)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_607 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 607) : factorial 607/Q+1 ≠ y^2 := by
  rw [T_eq_607] at hd
  exact exclude exps607 certs607 fact_607_checked (by decide +kernel) (by decide +kernel)
    sBound607 matches607 check607 hQ hd
#print axioms exclude_607
private def F608 : Nat := 0x107deeb72a99a0d74ea8e9ad6e34ee157ddd1f9c07e8abca0e2e238e03e14a22259f38da7ea9fbe97396a9ecc870033176b2053edfa839bef52e3ecb1479b18045e93d2b44a87226d30978258f411b3504f39c77153aeaa4447b7b9f8512051732dd3acfa4196293cb5c561fcb6dd6a89c53bf68dc41495f26626f3fadc2bb3ee68dc8509d75253d567cd56bd089e7e302cf9cd6d91221fb9083ef0d60b8635bc291805715b99d286afe1b3b52d51cad982b64afd50dc0ad23c8a6df9c5da6f36e5f8c480a0847b411eb34d199b3b38563616f3a0f9c0652491a9edaf4c9c4fb20bdaccf879ca17680d3bc776c9dd2b8d9c26d2e3e7f869f7807861e4737c93f7e4ae7b076993bcc73a8b9f4f7b7161fbd1567ecd57fa94c9abf165132670fa005c9b822425ac92f85830dc45c060e0526000c78a9af1e309e957100c78a8bd3e68555085373b5685b9489d23475e2632ad37c54fecf5b40c19b1f2de819880da311560fd9a1c7dd98c8c5ca71175e5235290840fd97abbc85f80c9978124440fe6188a7cc3fe4366ec3718df1825c43146002b45bc4a1a6eb89e8d9d8d21d31f34c57131f6537581a7542ca0467805f000d0cb36300e5de4ba3e31f28b9c3b626d0cfcf7051e86729c4d3e3675ec1ca2fab54702d157ba7f882c646e5e710334cc0b10d344f39192fc61ebcf2ae9853cf7a85efe42e329c0d8a4b62cf37472b7d81246800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T608 : Nat := 50515130076626944
private def S608 : Nat := 224755712
private def exps608 : List (Nat × Nat) := [(2, 30), (19, 6)]
private def certs608 : List (Nat × Gap) := [(1,⟨rootFrom (F608*1) (2180246177 <<< 2317) 16, 48299891, 85043873, 117875667, 207549190⟩), (19,⟨rootFrom (F608*19) (2375868189 <<< 2319) 16, 96149327, 143215719, 146582996, 218337349⟩), (2,⟨rootFrom (F608*2) (3083333712 <<< 2317) 16, 170699006, 220752325, 45202209, 58456654⟩), (38,⟨rootFrom (F608*38) (3359985015 <<< 2319) 16, 32931799, 208588423, 12443765, 78818206⟩)]
private theorem check608 : (certs608.all fun (r,w) => w.check (F608*r) S608) = true := by decide +kernel
private theorem sBound608 : T608 < (S608+1)^2 := by decide +kernel
private theorem matches608 : (certs608.map Prod.fst) = cores (exps608.map Prod.fst) := by decide +kernel
private theorem T_eq_608 : divProd 608 = T608 := by decide +kernel
private theorem fact_608_checked : F608*T608 = factorial 608 := by
  change F608*T608 = factFrom 1 0 (600+8)
  rw [factFrom_add, anchor_600]
  decide +kernel
theorem exclude_608 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 608) : factorial 608/Q+1 ≠ y^2 := by
  rw [T_eq_608] at hd
  exact exclude exps608 certs608 fact_608_checked (by decide +kernel) (by decide +kernel)
    sBound608 matches608 check608 hQ hd
#print axioms exclude_608
theorem band_599_609 {n Q y : Nat} (lo : 599 ≤ n) (hi : n < 609) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn599 : n=599
  · subst n; exact exclude_599 hQ hd
  by_cases hn600 : n=600
  · subst n; exact exclude_600 hQ hd
  by_cases hn601 : n=601
  · subst n; exact exclude_601 hQ hd
  by_cases hn602 : n=602
  · subst n; exact exclude_602 hQ hd
  by_cases hn603 : n=603
  · subst n; exact exclude_603 hQ hd
  by_cases hn604 : n=604
  · subst n; exact exclude_604 hQ hd
  by_cases hn605 : n=605
  · subst n; exact exclude_605 hQ hd
  by_cases hn606 : n=606
  · subst n; exact exclude_606 hQ hd
  by_cases hn607 : n=607
  · subst n; exact exclude_607 hQ hd
  by_cases hn608 : n=608
  · subst n; exact exclude_608 hQ hd
  omega
end KihelFarey
