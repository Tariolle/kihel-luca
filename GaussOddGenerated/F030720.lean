module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F030720 : Fac.Good primes.modulus stride snapshot 30720 32768 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 30720 128 (by decide +kernel)) (Fac.Good.block 30848 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 30976 128 (by decide +kernel)) (Fac.Good.block 31104 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 31232 128 (by decide +kernel)) (Fac.Good.block 31360 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 31488 128 (by decide +kernel)) (Fac.Good.block 31616 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 31744 128 (by decide +kernel)) (Fac.Good.block 31872 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 32000 128 (by decide +kernel)) (Fac.Good.block 32128 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 32256 128 (by decide +kernel)) (Fac.Good.block 32384 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 32512 128 (by decide +kernel)) (Fac.Good.block 32640 128 (by decide +kernel))))))

end GaussOddGenerated
