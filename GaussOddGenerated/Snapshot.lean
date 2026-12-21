module
public import GaussOddGenerated
public import GaussOddKernelGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

def snapshot : ℕ → ℕ := GaussOddKernelGenerated.snapshot
def factorialAt : ℕ→ℕ := Kihel.Certificate.Fac.readAt primes.modulus stride snapshot

end GaussOddGenerated
