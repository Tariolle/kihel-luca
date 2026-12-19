import KihelLuca9Analytic
import KihelLuca9Statement
import KihelReplay9Final

namespace KihelLuca9
open scoped BigOperators

/-- Kihel–Luca (2008), equation (9), for natural indices n > 0. -/
theorem eq9 {n y : ℕ} (hn : 0 < n) :
    (∏ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d ∣ n), d) + 1 = y^2 ↔
      (n = 4 ∧ y = 2) ∨ (n = 5 ∧ y = 5) := by
  exact eq9_finset_of_bound_cover
      (fun {_ _} _ h => Analytic.bound h)
      Replay.finiteExclusion hn

#print axioms eq9
end KihelLuca9
