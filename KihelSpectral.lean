module
public import KihelHeight
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.SpectralBound.Inequality

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.Kihel

open Real
theorem pair_bound {A B : ℕ} (h : PrimitiveSum A B 1)
    (h2 : 1 ≤ A.factorization 2 + B.factorization 2) :
    0.23567 * (log A + log B) ≤
    logHt A B 1 / 3 + 14 + weightMass A B + 3 * log 3 :=
  pair_bound_of_global (global_of_spectral @Spectral.inequality localBridge) h h2

#print axioms pair_bound
end OAI.NumberTheory.Beal.Cyclic.Kihel
