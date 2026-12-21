module
public import GaussGapTwo
public import KihelSpectral
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.SpectralBound.Inequality

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Cyclic.Kihel.GapTwo
open Real
variable {A B : ℕ}

theorem pair_bound (h : PrimitiveSum A B 2) :
    0.23567 * (log A + log B) ≤
      logHt A B 2 / 3 + 14 + weightMass A B + 3*log 3 + 2*log 2 :=
  pair_bound_of_global (global_of_spectral @Spectral.inequality localBridge) h

#print axioms pair_bound
end OAI.NumberTheory.Beal.Cyclic.Kihel.GapTwo
