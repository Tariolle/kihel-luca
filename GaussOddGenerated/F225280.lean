module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F225280 : Fac.Good primes.modulus stride snapshot 225280 227328 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 225280 128 (by decide +kernel)) (Fac.Good.block 225408 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 225536 128 (by decide +kernel)) (Fac.Good.block 225664 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 225792 128 (by decide +kernel)) (Fac.Good.block 225920 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 226048 128 (by decide +kernel)) (Fac.Good.block 226176 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 226304 128 (by decide +kernel)) (Fac.Good.block 226432 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 226560 128 (by decide +kernel)) (Fac.Good.block 226688 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 226816 128 (by decide +kernel)) (Fac.Good.block 226944 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 227072 128 (by decide +kernel)) (Fac.Good.block 227200 128 (by decide +kernel))))))

end GaussOddGenerated
