module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F104448 : Fac.Good primes.modulus stride snapshot 104448 106496 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 104448 128 (by decide +kernel)) (Fac.Good.block 104576 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 104704 128 (by decide +kernel)) (Fac.Good.block 104832 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 104960 128 (by decide +kernel)) (Fac.Good.block 105088 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 105216 128 (by decide +kernel)) (Fac.Good.block 105344 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 105472 128 (by decide +kernel)) (Fac.Good.block 105600 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 105728 128 (by decide +kernel)) (Fac.Good.block 105856 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 105984 128 (by decide +kernel)) (Fac.Good.block 106112 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 106240 128 (by decide +kernel)) (Fac.Good.block 106368 128 (by decide +kernel))))))

end GaussOddGenerated
