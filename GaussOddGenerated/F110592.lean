module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F110592 : Fac.Good primes.modulus stride snapshot 110592 112640 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 110592 128 (by decide +kernel)) (Fac.Good.block 110720 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 110848 128 (by decide +kernel)) (Fac.Good.block 110976 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 111104 128 (by decide +kernel)) (Fac.Good.block 111232 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 111360 128 (by decide +kernel)) (Fac.Good.block 111488 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 111616 128 (by decide +kernel)) (Fac.Good.block 111744 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 111872 128 (by decide +kernel)) (Fac.Good.block 112000 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 112128 128 (by decide +kernel)) (Fac.Good.block 112256 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 112384 128 (by decide +kernel)) (Fac.Good.block 112512 128 (by decide +kernel))))))

end GaussOddGenerated
