module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F139264 : Fac.Good primes.modulus stride snapshot 139264 141312 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 139264 128 (by decide +kernel)) (Fac.Good.block 139392 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 139520 128 (by decide +kernel)) (Fac.Good.block 139648 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 139776 128 (by decide +kernel)) (Fac.Good.block 139904 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 140032 128 (by decide +kernel)) (Fac.Good.block 140160 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 140288 128 (by decide +kernel)) (Fac.Good.block 140416 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 140544 128 (by decide +kernel)) (Fac.Good.block 140672 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 140800 128 (by decide +kernel)) (Fac.Good.block 140928 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 141056 128 (by decide +kernel)) (Fac.Good.block 141184 128 (by decide +kernel))))))

end GaussOddGenerated
