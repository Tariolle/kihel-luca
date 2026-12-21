module

public import KihelFareyAnchors
public import KihelFareySmall

public section
namespace KihelFarey
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def F589 : Nat := 0x38bdb1fc66c7e91547c68c0a2de01f1fd0495e52bd8bee5b39fc8f365ed3a47c9a59d10ac3b7584dc6bb68ba961cdc2be491579e1cd6ded8abe5f9a96a0156d3e51bdb94918bacc591858da7ea8cc3da140de400aef9e1ddeb1e9131930cb804343f6836f13a074be7622c212f2a98585fc59717abff1a23272a0e19d6b0b89764c99c401b7a37b72e135e7fff84403a44a989eb8b74bbc004e9159e12501913136eed28d9abc580b985bd4b53d8618ec368319eaad0da6b09f1df8d324e417c256bc5eebc8016310f0b061024adc146c22dcc81639080073c1d03c89d68b99476535d28497837ecd020c43785dde6817ff9388adc9d237a6d68ba1eeb52e01dd8ceaeac46b745c7b3f8ac2531d7ca74a46dc9a47f6ac67c2f04ed54000342d680674f8bff5d99ebf4671324234bee26635143e274c3cc94a98fae08452549c1f8e8003007d52c116f2bbf0294e9e366b37bd2ade755536811ade2f1e8e899e9cec7be16e5d9ade076829e135e04fa6776b61a07ce7923b899a4ce666dbe99392472697fffeb47513573cf498937dfb8915ef7d9ef839c451422907d956358132df092f44dc861bc2a75658a45bf2c8c964735769a6b40d1ca0efe58f12da3895ba451455c2ca946d9fda49a5ffce385fb7568fce794523d954668a74299e28e55a601df065d31ec783770f5688a8927e300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T589 : Nat := 346921
private def S589 : Nat := 589
private def exps589 : List (Nat × Nat) := [(19, 2), (31, 2)]
private def certs589 : List (Nat × Gap) := [(1,⟨rootFrom (F589*1) (4044067129 <<< 2247) 16, 389, 477, 473, 580⟩), (31,⟨rootFrom (F589*31) (2814551605 <<< 2250) 16, 104, 133, 373, 477⟩), (19,⟨rootFrom (F589*19) (2203459992 <<< 2250) 16, 362, 377, 531, 553⟩), (589,⟨rootFrom (F589*589) (3067086505 <<< 2252) 16, 6, 7, 505, 589⟩)]
private theorem check589 : (certs589.all fun (r,w) => w.check (F589*r) S589) = true := by decide +kernel
private theorem sBound589 : T589 < (S589+1)^2 := by decide +kernel
private theorem matches589 : (certs589.map Prod.fst) = cores (exps589.map Prod.fst) := by decide +kernel
private theorem T_eq_589 : divProd 589 = T589 := by decide +kernel
private theorem fact_589_checked : F589*T589 = factorial 589 := by
  change F589*T589 = factFrom 1 0 (500+89)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_589 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 589) : factorial 589/Q+1 ≠ y^2 := by
  rw [T_eq_589] at hd
  exact exclude exps589 certs589 fact_589_checked (by decide +kernel) (by decide +kernel)
    sBound589 matches589 check589 hQ hd
#print axioms exclude_589
private def F590 : Nat := 0x188953e184d2674c4d04f102b70777735839a33a6864c3620e813a6251b2ed5d2191dfc07706e5cf06b16d7c191fd7ab882368913cf4230da2eeb618f89c16e5ded0e5810e9cb2207c2fae2533e7defc1d95088fa38d241420779f376a8743bb4b11658306ab6f00aea86536216f3b4a1a2198eed94f9c9ee77f8dd6848a1dac912f19b882a18a988f362e840b007aa24dc100770779c8be3630c197931410d801a4204d0046ccbfd5937d1c0532c389c57e32b0f9f0efc60e456bc6324b40aa18eadf86c8c6bd1aa406a12b98d95ab5a00e1e8f13feb7b9cc6a5a64bbbb314d0cdf29243dbd9f824774bcf139ed7b69e54dd8d4187b9129ae19bdadf955b3c382879a98b21b68be404e2e24c210b0e2ccb2cace0d72174b651984b4145f051d4b2b4a12f4e436baca34b8a2ac0bf8144a3ef919d191f248a712fdbc01c1f80d0c9d35614e19df9ed1dc95e909a39bfd0741a20af765514dc41d438e0e71afd62d9f5f6a9bbd246edaa44c9ffd05a11a9bd2013e4e3a4a94c88d0ae5c073cbdb67da85210eb2ba4aaac4942ceda15addc6d0f1cf34d23fd76ca2ae9b38b8aa6c079653d225a59a8f7b943df19f65cabcb4307d2478c58dc68b3c124538241810c58f904ddc69e17d75a3c79f63be555d75717b850865f0152bf19a3cb7c303a2121ce96672ac6e2b4f02c3c0b02321efa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T590 : Nat := 121173610000
private def S590 : Nat := 348100
private def exps590 : List (Nat × Nat) := [(2, 4), (5, 4), (59, 4)]
private def certs590 : List (Nat × Gap) := [(1,⟨rootFrom (F590*1) (2659350716 <<< 2243) 16, 38623, 234466, 23120, 140353⟩), (59,⟨rootFrom (F590*59) (2553357555 <<< 2246) 16, 42331, 70676, 183510, 306389⟩), (5,⟨rootFrom (F590*5) (2973244488 <<< 2244) 16, 8951, 96447, 26813, 288910⟩), (295,⟨rootFrom (F590*295) (2854740532 <<< 2247) 16, 2959, 300408, 2810, 285281⟩), (2,⟨rootFrom (F590*2) (3760889849 <<< 2243) 16, 223369, 285519, 238180, 304451⟩), (118,⟨rootFrom (F590*118) (3610992884 <<< 2246) 16, 150118, 155771, 210213, 218129⟩), (10,⟨rootFrom (F590*10) (4204802679 <<< 2244) 16, 264191, 315317, 177228, 211525⟩), (590,⟨rootFrom (F590*590) (4037212778 <<< 2247) 16, 164326, 337415, 108163, 222094⟩)]
private theorem check590 : (certs590.all fun (r,w) => w.check (F590*r) S590) = true := by decide +kernel
private theorem sBound590 : T590 < (S590+1)^2 := by decide +kernel
private theorem matches590 : (certs590.map Prod.fst) = cores (exps590.map Prod.fst) := by decide +kernel
private theorem T_eq_590 : divProd 590 = T590 := by decide +kernel
private theorem fact_590_checked : F590*T590 = factorial 590 := by
  change F590*T590 = factFrom 1 0 (500+90)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_590 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 590) : factorial 590/Q+1 ≠ y^2 := by
  rw [T_eq_590] at hd
  exact exclude exps590 certs590 fact_590_checked (by decide +kernel) (by decide +kernel)
    sBound590 matches590 check590 hQ hd
#print axioms exclude_590
private def F591 : Nat := 0x12bdb081b07a6893467f390bc3985ea099fedeb4f515e196937bb646fb7bec1712553f0bcf820d2cf3614ca782438a20dc91fe8ad814fde1abce7a3fe0fa56de48a31ec51f074e7afbe60bbf68af314ff5adad31bbe911a11995592b1d8aafb3ddb200f8f7d390d9db9c7f2e0b91f4ed8bfbe1cd604a9f08aa98257b6cb003bdc9617699f9b900981838002eb80ea7350fcf602c58e5d582ec9201160f11bb236d8d5eba339363b61eeee701b5ce9158a5ee373c803e082f0ff3c6fbd0c64213e159cd259fc303580cffdcc5bb2042d6e74b5ef4759e926c00f21a4a45d91dc9dc91ddb9485d1db0d24182cbec2667f19501de6ff26582e3f13e736b3f53ac8fcef6ac42277b2ea691fdadd5a71731652ecf812fc0db23577844fecb27f108427687f56b9022e9eec2989c2352e500c39f1cb955ab843663cf0b88be3454d23824b7495adc527cd5b121045f052d2fe83fffa85a6fe308f62ad0b6bfbd0c023256f856b9a4e369b7750507f0c2fa642c010ebcf67c45deaba70c050646a08e96ff034c661d88e29c66d21fb66d82d68625696d19d8005493977678db4e82da8ce3ecc26f82589a45892f0dc2c19976297fe3f924d5e0492ef352be86c4f31f0b6513787cb104cba56c82dd49962399f0b92cbb36cb8907a054f4387640e8b8d51b99b0d1f8dcb2f04ff115654cee11bb3aa6e2600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T591 : Nat := 349281
private def S591 : Nat := 591
private def exps591 : List (Nat × Nat) := [(3, 2), (197, 2)]
private def certs591 : List (Nat × Gap) := [(1,⟨rootFrom (F591*1) (2324159663 <<< 2257) 16, 37, 91, 209, 514⟩), (197,⟨rootFrom (F591*197) (4077641922 <<< 2260) 16, 515, 519, 129, 130⟩), (3,⟨rootFrom (F591*3) (4025562621 <<< 2257) 16, 226, 589, 33, 86⟩), (591,⟨rootFrom (F591*591) (3531341492 <<< 2261) 16, 308, 477, 113, 175⟩)]
private theorem check591 : (certs591.all fun (r,w) => w.check (F591*r) S591) = true := by decide +kernel
private theorem sBound591 : T591 < (S591+1)^2 := by decide +kernel
private theorem matches591 : (certs591.map Prod.fst) = cores (exps591.map Prod.fst) := by decide +kernel
private theorem T_eq_591 : divProd 591 = T591 := by decide +kernel
private theorem fact_591_checked : F591*T591 = factorial 591 := by
  change F591*T591 = factFrom 1 0 (500+91)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_591 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 591) : factorial 591/Q+1 ≠ y^2 := by
  rw [T_eq_591] at hd
  exact exclude exps591 certs591 fact_591_checked (by decide +kernel) (by decide +kernel)
    sBound591 matches591 check591 hQ hd
#print axioms exclude_591
private def F592 : Nat := 0x37e2108e01b98d0fa5bc3a104cad27706e67fc304667b0fa13ab168f63e4ffd6a34fd48a6bd53df7e82897ddeeac8c2fcdb42117cc378bf93eb4baf168f73da33a60d184aeaa32610a4d7e80b9b0a5b97a4ebb171230f804ba18c163ad144a4232d67cb7a45c5a3cc4aa834c7a36581fda38b2442d2d239eee33b4b4bdaea3b1ba3191617d1de34a604ded506b5868f43181f587d115d6ca4c8d41374817395393cf3dc72996c8b54697baa4a2d8edb46957f1ea855fc289ea8192829caab9ff19d4050ea1e39159a07a16facd425c1fca610448d74f571608856b6a12aca96126030f6fb40b3413ef206eb988a708b367781b11fe6d7e7cb23d81798dc1d7aa4f52c6e8bba772d1d4a27bf4b4d264e9c48b7462662f4d0a55e957637a8b52d2c87022b820e34bf9ea202fb0dbbf725e854a7c99ba597a44118ad746c25596d4f9009b633169f9e57bc222850d80c3d73347e3290ace67857a533e8ac337f53deeefa3c9660949501bd4142bdbc6934b78682a665977df23c03c57b9bc79303ad725b94d6586fe0dea6808dd05ef7791cc9a539c1d440fa2b34c5a2c55b6c96e1a29a6409be164c72e56774a6cd5bf5108eac27814e2cf376fa8be0c12f1402feb521eae13c1a84f3b6a0183e526d65f184575b5f1910ae36fd9c23cb27999ff5ef7c88c2e521b0aa18932331b382314468ac60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T592 : Nat := 72712409055232
private def S592 : Nat := 8527157
private def exps592 : List (Nat × Nat) := [(2, 20), (37, 5)]
private def certs592 : List (Nat × Gap) := [(1,⟨rootFrom (F592*1) (4013377241 <<< 2247) 16, 7142044, 8352499, 309919, 362445⟩), (37,⟨rootFrom (F592*37) (3051552588 <<< 2250) 16, 3106123, 8525816, 1665284, 4570941⟩), (2,⟨rootFrom (F592*2) (2837886263 <<< 2248) 16, 248709, 7992821, 81521, 2619860⟩), (74,⟨rootFrom (F592*74) (2157773528 <<< 2251) 16, 5505904, 6672583, 6087831, 7377818⟩)]
private theorem check592 : (certs592.all fun (r,w) => w.check (F592*r) S592) = true := by decide +kernel
private theorem sBound592 : T592 < (S592+1)^2 := by decide +kernel
private theorem matches592 : (certs592.map Prod.fst) = cores (exps592.map Prod.fst) := by decide +kernel
private theorem T_eq_592 : divProd 592 = T592 := by decide +kernel
private theorem fact_592_checked : F592*T592 = factorial 592 := by
  change F592*T592 = factFrom 1 0 (500+92)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_592 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 592) : factorial 592/Q+1 ≠ y^2 := by
  rw [T_eq_592] at hd
  exact exclude exps592 certs592 fact_592_checked (by decide +kernel) (by decide +kernel)
    sBound592 matches592 check592 hQ hd
#print axioms exclude_592
private def F593 : Nat := 0xe6fa23dfa9532d4260e8c1fadedaf660bb8582aba4b3da85c4ef24fa3f2ddcb4939a1861138d697b45349bec674b00795da11b3695f11b0a83edac210fdd522e9020df4e2fa886d1c65a0e4152c003595a331ff7db306c1f77f124982e555df7029cad8415b12a1126093b954617a367ce6cfb1109f3dd6301391e4457a1661371c0a3c8e8f2577c55acb8d14c42320c6cbb4d1f5f317edf0ca1df909ed04c428e0e0a58ce821868052710819c080bea3d77445ff94f6eb06a0a10c67ba42a6139681cec64c01c83844271e46ee3c640f445f4f231cc5f1ceae998904c52bb165be456bbc346872afe9ee8dc01ba919f4e14272a0bda548f4b8a0ba4aeeda5f00b90dc75eaacbbab2c9fb2b51b4a7cdf6bfccdb08423bc37e534ae572644036775b12ba5cb81ea71af31bc2a8bd1aef28aa0056af56ea0702e243864d17355beb534ff6d3b9487a6f7b2d459ea0a3caf68bc5bc780d546c9e33c83b517ee8ba66cd12f0a5d6d4fd43f24f60ec3877cc515d684fdf76da6cf26c3a7a0bac78772e844b6a912a19b24a18d573ae85a2c6af2e0e474165f25e1a08a219ae9c5045a92e765168e1d1915f295c757a49b5af02d438bf75a5164ccdd81d87899a3038949cf27eddedb31b2aca20f7673b285901854a6b9afc459b8bd6a8cecc2612f4a378d2a01df88aaa2ff2d41cd76734a5310c88f1592be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T593 : Nat := 593
private def S593 : Nat := 24
private def exps593 : List (Nat × Nat) := [(593, 1)]
private def certs593 : List (Nat × Gap) := [(1,⟨rootFrom (F593*1) (4079663567 <<< 2270) 16, 4, 5, 17, 21⟩), (593,⟨rootFrom (F593*593) (3104571873 <<< 2275) 16, 1, 3, 8, 23⟩)]
private theorem check593 : (certs593.all fun (r,w) => w.check (F593*r) S593) = true := by decide +kernel
private theorem sBound593 : T593 < (S593+1)^2 := by decide +kernel
private theorem matches593 : (certs593.map Prod.fst) = cores (exps593.map Prod.fst) := by decide +kernel
private theorem T_eq_593 : divProd 593 = T593 := by decide +kernel
private theorem fact_593_checked : F593*T593 = factorial 593 := by
  change F593*T593 = factFrom 1 0 (500+93)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_593 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 593) : factorial 593/Q+1 ≠ y^2 := by
  rw [T_eq_593] at hd
  exact exclude exps593 certs593 fact_593_checked (by decide +kernel) (by decide +kernel)
    sBound593 matches593 check593 hQ hd
#print axioms exclude_593
private def F594 : Nat := 0x17a4450094a5c2694da402aae44564e15e64bc2b4ab73e4fab7f99c36f252fdbf3c206c27d29e17380ce54c94ff0eb06517abbbb2f612ed56da1ae8cb79cfc7d2af4155b013112c053bb95039854a19738c8d9924bb8bb21b0ff39d4e5fab09bc3edb854563f73ae1336e8a55bf9d8c2787b3c613ee25ecb060766bb933afb4b0888e61b653d713b89ca2ec37e3ba6f00ae6756409452f229cefbb56d6cc6f90c59f0390d768b6596bdf32a5cb2459134c8405356b6ff3b4979072c91517b9e7cc3c94faf39d482deb7a8fed6c19541c5d70730682088b88b7bf8311814f751d66e60d9949e2d04b454d9a588784510671214166202b76cbdd5d6b10f04325f9a21b497b9127047ac4cd0078ea93711749c0290fba9ed7ef56a9cd6684fd89569a4a54b1de21ae463ba7a3a1c73a7d5efa388eacb74d46adf9fa51465b76c69f1679487cb8f0449842ca54ad69b575e20dc827d857a470b3f1afe26bf03019f2e83775cd9373a19d62e82197959b74d35106a94eebd08813f0c6d684974571e0e74b6a2343bae312d88dbe83e0907923d795c1d9278e2383650b0e4578a0b48eff49d5ba4ddc353666b90e164e6abe586aa563ae91df4a0531e38fb3ce7c45c1983335def2fee752a2dbe0953758051b9ae6b8c07546c4a2a80014e41a37408bd973c61e6fc30cc6694e386fee4ffb29c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T594 : Nat := 15498567526762454466816
private def S594 : Nat := 124493242896
private def exps594 : List (Nat × Nat) := [(2, 8), (3, 24), (11, 8)]
private def certs594 : List (Nat × Gap) := [(1,⟨rootFrom (F594*1) (2610411790 <<< 2243) 16, 275509619, 6725329218, 4879615250, 119113877521⟩), (11,⟨rootFrom (F594*11) (2164439114 <<< 2245) 16, 45284839459, 56089820572, 92785770547, 114924493137⟩), (3,⟨rootFrom (F594*3) (2260682925 <<< 2244) 16, 31642003377, 60906873544, 51170558764, 98496884495⟩), (33,⟨rootFrom (F594*33) (3748918515 <<< 2245) 16, 8382849478, 38104057907, 26847009073, 122032489195⟩), (2,⟨rootFrom (F594*2) (3691679757 <<< 2243) 16, 24299733065, 91997231642, 9131952478, 34572986675⟩), (22,⟨rootFrom (F594*22) (3060979150 <<< 2245) 16, 9853019767, 92017648257, 6929967194, 64719172271⟩), (6,⟨rootFrom (F594*6) (3197088452 <<< 2244) 16, 4408177269, 26758705601, 16287206135, 98867293086⟩), (66,⟨rootFrom (F594*66) (2650885704 <<< 2246) 16, 2421079019, 3103843542, 96511102703, 123728040475⟩)]
private theorem check594 : (certs594.all fun (r,w) => w.check (F594*r) S594) = true := by decide +kernel
private theorem sBound594 : T594 < (S594+1)^2 := by decide +kernel
private theorem matches594 : (certs594.map Prod.fst) = cores (exps594.map Prod.fst) := by decide +kernel
private theorem T_eq_594 : divProd 594 = T594 := by decide +kernel
private theorem fact_594_checked : F594*T594 = factorial 594 := by
  change F594*T594 = factFrom 1 0 (500+94)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_594 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 594) : factorial 594/Q+1 ≠ y^2 := by
  rw [T_eq_594] at hd
  exact exclude exps594 certs594 fact_594_checked (by decide +kernel) (by decide +kernel)
    sBound594 matches594 check594 hQ hd
#print axioms exclude_594
private def F595 : Nat := 0x62e0bcca1e4a1dd7be3e438f2eb038ffb4de40c294128c6b4ea30a84820f6411bf13503bff0f8063ca033e4828f512191599bf1fcee1c57c82d2e3adf53d45b66114778e93053e19a42e5e3b1708f07ef8842a5c787b4c0628bf10978304b2edb0f7090d322ee3ed90e58d4bf2c57d35084b85d3a7fd029ff47ad6d75762827e34ea40d78628b7a649a266860b015726f991fc92c7841a41aa3f0aa837c274e41564322add6eb8092643c261097f11226dea295d61d3c3fdddb171cba4ebfd5de0cfbfafb6e6adcea167cadc28246d04572c3af7712ece7514aaf618504f37d4536d564a049c8b80f6960e9d85b00049bb70fe7a3f7739ec950d4e1c6eec3eded0356def3ccc96ad3efe82c767cc96cbc59c09624bdd50d6832877ffd4f8a13cf54348ac6fb982bb9e9685a6529b3c2db35b951f06446fc72b7591996daf50ac65160bf45ec749d5686be5b91a7880688af2a707e07dfea14db2e585ce7ff1e608f0238fb584c93683dd9f6717ca693b489bd314fbaa3c315ee33097c62a409443da60dd6294d04e2ac382ca0d1b8c659c415dd030a57442c9883caa59fe0595f49dfabb922a21b44b36e31d7214a3404348829c65a8c775ea0d496e73bce65164ef91676f6cc0cf6dde36f182b9d5a0e7191495b58530a0a4a610b5194a88f4fc457c9a0f2b7bd10a4785233ea8e80990f5aae054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T595 : Nat := 125333700625
private def S595 : Nat := 354025
private def exps595 : List (Nat × Nat) := [(5, 4), (7, 4), (17, 4)]
private def certs595 : List (Nat × Gap) := [(1,⟨rootFrom (F595*1) (2669251241 <<< 2266) 16, 185391, 243071, 245717, 322166⟩), (17,⟨rootFrom (F595*17) (2751401202 <<< 2268) 16, 43798, 292915, 19485, 130313⟩), (7,⟨rootFrom (F595*7) (3531087486 <<< 2267) 16, 15193, 29054, 170830, 326683⟩), (119,⟨rootFrom (F595*119) (3639761669 <<< 2269) 16, 105220, 256467, 94503, 230345⟩), (5,⟨rootFrom (F595*5) (2984313612 <<< 2267) 16, 263097, 338872, 58390, 75207⟩), (85,⟨rootFrom (F595*85) (3076160061 <<< 2269) 16, 21550, 60171, 120731, 337100⟩), (35,⟨rootFrom (F595*35) (3947875826 <<< 2268) 16, 135141, 351160, 2224, 5779⟩), (595,⟨rootFrom (F595*595) (4069377257 <<< 2270) 16, 33152, 36679, 316791, 350494⟩)]
private theorem check595 : (certs595.all fun (r,w) => w.check (F595*r) S595) = true := by decide +kernel
private theorem sBound595 : T595 < (S595+1)^2 := by decide +kernel
private theorem matches595 : (certs595.map Prod.fst) = cores (exps595.map Prod.fst) := by decide +kernel
private theorem T_eq_595 : divProd 595 = T595 := by decide +kernel
private theorem fact_595_checked : F595*T595 = factorial 595 := by
  change F595*T595 = factFrom 1 0 (500+95)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_595 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 595) : factorial 595/Q+1 ≠ y^2 := by
  rw [T_eq_595] at hd
  exact exclude exps595 certs595 fact_595_checked (by decide +kernel) (by decide +kernel)
    sBound595 matches595 check595 hQ hd
#print axioms exclude_595
private def F596 : Nat := 0x21458c101c636143eefb8f1f7344b6dadce294b210864afc939fbb39f5156fb67d9b2b31e9d9a67c8deb7bc4b1b246750f2ddf3ef5bb18b8e19640e30284afd94e60daf30fe99ea34c79c436a6ab75b6123af9ad89d1565ca6dab6b9de8ca8e49c32e623595ed79acfe8deaf50a165c75057ff930e63fce99665f585fd65fc1415fa5f7c2768e8f6f46c8f79c5e533fe9c602e6eea835ab5add8a7baec028fbc0c9bd8fca475081fd7379cfcf1e0b074bcf0c36a90bb7a3e8e363fd13535be5fd2c17249c36790b9752153893a78deff18ac137d778ae58d35ab3505ab6638104a3fc5661cd5ce5cb8c5984946b28bfd28558339885d808f030e767479104b01437ad7b262586065e10dd574806a88a22ea69e6d93acfdc073d6a6420d8f9a6f049afe6b06d2bc5611aae6bccb2ad7d6b4a35fde4832476044fa44e1bae843406720853836a9f363fb727db3b2809c32c19ff996ea142a30b8164a7a0a3d35e155169b2060363dcb1412ac1bef184d6eff5665a12e14a0ad98748fa4b99d21d02b044877d1bda592fdcdad77d0b1dccd917138570c0db8e3de1c753153a2f0dd33d16f7d2e545a6f5f449cb924aab2f9e2413f106753ca1c327dde3f0edeb9d974215e649e2ffdeeb99fa61afc9c105a3776a9d31f0d18aa67a39b7a08f95fe14a3b025f8f9dc23ad64ff34084eea3c547508d30b037883400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T596 : Nat := 211708736
private def S596 : Nat := 14550
private def exps596 : List (Nat × Nat) := [(2, 6), (149, 3)]
private def certs596 : List (Nat × Gap) := [(1,⟨rootFrom (F596*1) (3096757258 <<< 2275) 16, 241, 656, 5284, 14383⟩), (149,⟨rootFrom (F596*149) (2362546231 <<< 2279) 16, 2973, 10298, 3374, 11687⟩), (2,⟨rootFrom (F596*2) (2189738057 <<< 2276) 16, 577, 2626, 2709, 12329⟩), (298,⟨rootFrom (F596*298) (3341144921 <<< 2279) 16, 325, 10823, 262, 8725⟩)]
private theorem check596 : (certs596.all fun (r,w) => w.check (F596*r) S596) = true := by decide +kernel
private theorem sBound596 : T596 < (S596+1)^2 := by decide +kernel
private theorem matches596 : (certs596.map Prod.fst) = cores (exps596.map Prod.fst) := by decide +kernel
private theorem T_eq_596 : divProd 596 = T596 := by decide +kernel
private theorem fact_596_checked : F596*T596 = factorial 596 := by
  change F596*T596 = factFrom 1 0 (500+96)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_596 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 596) : factorial 596/Q+1 ≠ y^2 := by
  rw [T_eq_596] at hd
  exact exclude exps596 certs596 fact_596_checked (by decide +kernel) (by decide +kernel)
    sBound596 matches596 check596 hQ hd
#print axioms exclude_596
private def F597 : Nat := 0xb409304745020da85d0d3954b35deb44a06f6d5dae90dc9288c10db225dd0199c2404901fa821505ccad10f18fbadda815775fed32d6de5cf605448f9ce487d99b1a3649f709e134c751f66d583fbfe6656ebc6fc6e4a8596125807ab9cfa31cce1248e7f3f4c7878e4c3a4dbb82523c521a0780c0eefee63d170671edcd0b5cbeb2e78334bee5de53caaafbf1b2d6889420d378065fa7adae8dca86f235e6197554c021929496505b3d936c7a1e90d5e77950d170fef5ace9b60d794a146d3dc296da7ed958af731087d97e5d0cc7479ef1efb49e0fc9a461268b5967dbe1f5132453f9ebc7eaae59e60eaaeb4a063f282f33ad4b36820639aa74cc6888ea505833387999395c1b5d26a07b5352500002ced15aa93bf0806fad279d9ca21cb35261e1f8e8994cc867c2c395510b02900a39ad40f59e48bd20c137b8936e3a75d1a5be7dabbd9eeb4b200273f74f0011f11b0999b2c46407732a9c86dcc24a989b53ab8410d3445831237c142d33434a93ade883181781b15b7567dca4873730d8a3d512123d80fa86b257f28f0bb591fca71bac71712dafb55621798d27157538603eadd5ddad9d698fcdc9639184cc3f6a754a7534171e873c926078b9bdd6694fb9a7cc57d17b925b967a2408537db2a359445aaef42f6ea4bdf367635723913e8e01e91676fc21f2b8741571ea428e7242dc2d7545cba50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T597 : Nat := 356409
private def S597 : Nat := 597
private def exps597 : List (Nat × Nat) := [(3, 2), (199, 2)]
private def certs597 : List (Nat × Gap) := [(1,⟨rootFrom (F597*1) (3601798618 <<< 2284) 16, 162, 289, 199, 355⟩), (199,⟨rootFrom (F597*199) (3175601385 <<< 2288) 16, 32, 361, 25, 282⟩), (3,⟨rootFrom (F597*3) (3119249103 <<< 2285) 16, 117, 316, 127, 343⟩), (597,⟨rootFrom (F597*597) (2750151472 <<< 2289) 16, 68, 537, 29, 229⟩)]
private theorem check597 : (certs597.all fun (r,w) => w.check (F597*r) S597) = true := by decide +kernel
private theorem sBound597 : T597 < (S597+1)^2 := by decide +kernel
private theorem matches597 : (certs597.map Prod.fst) = cores (exps597.map Prod.fst) := by decide +kernel
private theorem T_eq_597 : divProd 597 = T597 := by decide +kernel
private theorem fact_597_checked : F597*T597 = factorial 597 := by
  change F597*T597 = factFrom 1 0 (500+97)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_597 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 597) : factorial 597/Q+1 ≠ y^2 := by
  rw [T_eq_597] at hd
  exact exclude exps597 certs597 fact_597_checked (by decide +kernel) (by decide +kernel)
    sBound597 matches597 check597 hQ hd
#print axioms exclude_597
private def F598 : Nat := 0x4cd08e40dd86c1ee8976beffd5252aabb295cb4fcf8fd7cd58c5165245f027650c94886c4d515f219d148012d60e9512691ccb77c2f2c629dc21993313abaf7e062cf36392d588a2a212d21c3288ff3ba453219080035be1f74a5bebf3c3804b7667f314815cd16b73877d380b22406893b587ade7fec5fc3e7497c81b5fb2c6b2cf0916044873ae38be889bd9b5094df1c63ef25a8280c2aa07f29f3f1ef33afd4a898234f036bd7c8ed9c4447761af56da93f0658446c75c19fd3ef008c8584df6c833d17522fba615d2bfe0b19a4c30a4f1d9cef477d951159af5ce94eaa83f1cc9db5e4507f439dbd9a91043236f1d72180f5ef95ff4b890f71bae3de9bc296a303e6865c2f31ce83bcbe042f77372b259bfc86268dab34be08914f3722d27c653ea963109818c717ef3b115414b53594d8849a32fa72545e5d7bbd5e487b93e8041df90a6278d03817f1838697098227f82f9714e8d0c86009e5e31d50df3b705f5abcdfde1ae5e1fd30ab527438eb8810773f9977ce5dfbdb2cf6a4e25aac5eb7961e395f22d04c5c8a42088fa137a09c27bbfeec0540dee8debb3de93f6287176388acca2d7321b4aad59abec88499a7c970cf79b402a3b2e783dcb1118dec8ed7ce7888f3c37ae952cd5c2e6084d83d20d6e661d568ce6c7b1c74c7f3ec9b52e8124e77d08d20062fa1550f0979420cc5896806de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def T598 : Nat := 127880620816
private def S598 : Nat := 357604
private def exps598 : List (Nat × Nat) := [(2, 4), (13, 4), (23, 4)]
private def certs598 : List (Nat × Gap) := [(1,⟨rootFrom (F598*1) (2352675148 <<< 2280) 16, 60948, 337627, 57475, 318388⟩), (23,⟨rootFrom (F598*23) (2820758410 <<< 2282) 16, 55594, 200063, 90543, 325832⟩), (13,⟨rootFrom (F598*13) (4241345441 <<< 2281) 16, 25129, 106209, 81496, 344447⟩), (299,⟨rootFrom (F598*299) (2542597271 <<< 2284) 16, 137488, 188807, 125767, 172711⟩), (2,⟨rootFrom (F598*2) (3327185102 <<< 2280) 16, 39367, 105834, 114465, 307727⟩), (46,⟨rootFrom (F598*46) (3989154799 <<< 2282) 16, 27179, 316451, 4563, 53128⟩), (26,⟨rootFrom (F598*26) (2999084123 <<< 2282) 16, 95795, 240756, 81371, 204505⟩), (598,⟨rootFrom (F598*598) (3595775544 <<< 2284) 16, 78162, 129961, 159781, 265670⟩)]
private theorem check598 : (certs598.all fun (r,w) => w.check (F598*r) S598) = true := by decide +kernel
private theorem sBound598 : T598 < (S598+1)^2 := by decide +kernel
private theorem matches598 : (certs598.map Prod.fst) = cores (exps598.map Prod.fst) := by decide +kernel
private theorem T_eq_598 : divProd 598 = T598 := by decide +kernel
private theorem fact_598_checked : F598*T598 = factorial 598 := by
  change F598*T598 = factFrom 1 0 (500+98)
  rw [factFrom_add, anchor_500]
  decide +kernel
theorem exclude_598 {Q y : Nat} (hQ : 0 < Q) (hd : Q ∣ divProd 598) : factorial 598/Q+1 ≠ y^2 := by
  rw [T_eq_598] at hd
  exact exclude exps598 certs598 fact_598_checked (by decide +kernel) (by decide +kernel)
    sBound598 matches598 check598 hQ hd
#print axioms exclude_598
theorem band_589_599 {n Q y : Nat} (lo : 589 ≤ n) (hi : n < 599) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases hn589 : n=589
  · subst n; exact exclude_589 hQ hd
  by_cases hn590 : n=590
  · subst n; exact exclude_590 hQ hd
  by_cases hn591 : n=591
  · subst n; exact exclude_591 hQ hd
  by_cases hn592 : n=592
  · subst n; exact exclude_592 hQ hd
  by_cases hn593 : n=593
  · subst n; exact exclude_593 hQ hd
  by_cases hn594 : n=594
  · subst n; exact exclude_594 hQ hd
  by_cases hn595 : n=595
  · subst n; exact exclude_595 hQ hd
  by_cases hn596 : n=596
  · subst n; exact exclude_596 hQ hd
  by_cases hn597 : n=597
  · subst n; exact exclude_597 hQ hd
  by_cases hn598 : n=598
  · subst n; exact exclude_598 hQ hd
  omega
end KihelFarey
