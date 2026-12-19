import KihelLuca9PackedPilot
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace KihelLuca9
open scoped BigOperators

theorem prodNondiv_eq_finset (n : ℕ) :
    prodNondiv n = ∏ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d ∣ n), d := by
  let L := ((List.range n).map Nat.succ).filter (fun d => n%d != 0)
  have hL : L.Nodup := by
    apply List.Pairwise.filter
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h hn => h (Nat.succ.inj hn)) List.nodup_range
  have he : L.toFinset = (Finset.Icc 1 n).filter (fun d => ¬ d ∣ n) := by
    ext d
    simp only [L,List.mem_toFinset,List.mem_filter,List.mem_map,List.mem_range,
      bne_iff_ne,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a,ha,ha'⟩,hd⟩
      exact ⟨⟨by omega,by omega⟩,fun h => hd (Nat.dvd_iff_mod_eq_zero.mp h)⟩
    · rintro ⟨⟨hd1,hdn⟩,hd⟩
      exact ⟨⟨d-1,by omega,by omega⟩,fun h => hd (Nat.dvd_iff_mod_eq_zero.mpr h)⟩
  change L.prod = _
  rw [← he,List.prod_toFinset (fun d=>d) hL]
  simp

#print axioms prodNondiv_eq_finset


/-- Interface only: hypotheses must be supplied by the analytic and certificate modules. -/
theorem classification_of_bound_and_cover
    (bound : ∀ {n y : Nat}, 0 < n → prodNondiv n + 1 = y^2 → n < 1000000)
    (cover : ∀ {n y : Nat}, 8 ≤ n → n < 1000000 → prodNondiv n + 1 ≠ y^2)
    {n y : Nat} (hn : 0 < n) :
    prodNondiv n + 1 = y^2 ↔ (n=4 ∧ y=2) ∨ (n=5 ∧ y=5) := by
  constructor
  · intro h
    have hu := bound hn h
    by_cases hs : n < 8
    · exact (small hs).mp h
    · exact False.elim (cover (by omega) hu h)
  · intro h
    have hs : n < 8 := by omega
    exact (small hs).mpr h

#print axioms classification_of_bound_and_cover

theorem eq9_finset_of_bound_cover
    (bound : ∀ {n y : ℕ}, 0 < n → prodNondiv n + 1 = y^2 → n < 1000000)
    (cover : ∀ {n y : ℕ}, 8 ≤ n → n < 1000000 → prodNondiv n + 1 ≠ y^2)
    {n y : ℕ} (hn : 0 < n) :
    (∏ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d ∣ n), d) + 1 = y^2 ↔
      (n = 4 ∧ y = 2) ∨ (n = 5 ∧ y = 5) := by
  rw [← prodNondiv_eq_finset]
  exact classification_of_bound_and_cover bound cover hn

#print axioms eq9_finset_of_bound_cover
end KihelLuca9
