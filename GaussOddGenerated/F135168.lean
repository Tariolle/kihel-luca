module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F135168 : Fac.Good primes.modulus stride snapshot 135168 137216 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 135168 128 (by decide +kernel)) (Fac.Good.block 135296 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 135424 128 (by decide +kernel)) (Fac.Good.block 135552 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 135680 128 (by decide +kernel)) (Fac.Good.block 135808 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 135936 128 (by decide +kernel)) (Fac.Good.block 136064 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 136192 128 (by decide +kernel)) (Fac.Good.block 136320 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 136448 128 (by decide +kernel)) (Fac.Good.block 136576 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 136704 128 (by decide +kernel)) (Fac.Good.block 136832 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 136960 128 (by decide +kernel)) (Fac.Good.block 137088 128 (by decide +kernel))))))

end GaussOddGenerated
