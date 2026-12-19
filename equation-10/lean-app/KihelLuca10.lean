module
public import KihelFastAssembly
public import KihelGenerated.FastRowAll

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace KihelLuca
open Kihel.Reduced Kihel.Certificate.Finite

/-- Kihel–Luca (2008), equation (10), over the positive natural numbers. -/
theorem equation10 (n y : ℕ) (hn : 0 < n) :
    reducedResidueProduct n + 1 = y^2 ↔ (n = 4 ∧ y = 2) ∨ (n = 5 ∧ y = 5) :=
  equation10_of_coverage Kihel.Certificate.Finite.rowAll n y hn

#print axioms equation10
end KihelLuca
