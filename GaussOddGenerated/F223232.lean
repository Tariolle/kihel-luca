module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F223232 : Fac.Good primes.modulus stride snapshot 223232 225280 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 223232 128 (by decide +kernel)) (Fac.Good.block 223360 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 223488 128 (by decide +kernel)) (Fac.Good.block 223616 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 223744 128 (by decide +kernel)) (Fac.Good.block 223872 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 224000 128 (by decide +kernel)) (Fac.Good.block 224128 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 224256 128 (by decide +kernel)) (Fac.Good.block 224384 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 224512 128 (by decide +kernel)) (Fac.Good.block 224640 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 224768 128 (by decide +kernel)) (Fac.Good.block 224896 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 225024 128 (by decide +kernel)) (Fac.Good.block 225152 128 (by decide +kernel))))))

end GaussOddGenerated
