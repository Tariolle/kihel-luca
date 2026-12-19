module
public import KihelAssembly
public import KihelGenerated.FactAll
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.SpectralBound.Inequality

@[expose] public section
noncomputable section
namespace KihelLuca
open Kihel.Certificate.Finite
open Kihel.Reduced
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem global_kihel : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

/-- All solutions lie below one million; no finite sieve below that bound is used. -/
theorem bound {n y : ℕ} (h : reducedResidueProduct n + 1 = y^2) : n < 1000000 := by
  rw [reducedResidueProduct_eq] at h
  by_contra! hbig
  rcases large_or_two_of_global global_kihel hbig h with rfl | rfl
  · exact exclude_3_13 factAll y h
  · exact exclude_3_14 factAll y h

#print axioms bound
end KihelLuca
