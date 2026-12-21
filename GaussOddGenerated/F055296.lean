module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F055296 : Fac.Good primes.modulus stride snapshot 55296 57344 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 55296 128 (by decide +kernel)) (Fac.Good.block 55424 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 55552 128 (by decide +kernel)) (Fac.Good.block 55680 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 55808 128 (by decide +kernel)) (Fac.Good.block 55936 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 56064 128 (by decide +kernel)) (Fac.Good.block 56192 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 56320 128 (by decide +kernel)) (Fac.Good.block 56448 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 56576 128 (by decide +kernel)) (Fac.Good.block 56704 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 56832 128 (by decide +kernel)) (Fac.Good.block 56960 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 57088 128 (by decide +kernel)) (Fac.Good.block 57216 128 (by decide +kernel))))))

end GaussOddGenerated
