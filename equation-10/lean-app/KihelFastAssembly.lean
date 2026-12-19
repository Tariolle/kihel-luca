module
public import KihelBound
public import KihelFastFinite
public import KihelGenerated.Snapshot

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace KihelLuca
open Kihel.Reduced Kihel.Certificate.Finite

/-- Kihel–Luca (2008), equation (10), over the positive natural numbers. -/
theorem equation10_of_coverage
    (rowAll : Kihel.Certificate.Cover (testFast snapshot) 1 1000000)
    (n y : ℕ) (hn : 0 < n) :
    reducedResidueProduct n + 1 = y^2 ↔ (n = 4 ∧ y = 2) ∨ (n = 5 ∧ y = 5) := by
  constructor
  · intro hs
    have hlt : n<1000000 := bound hs
    rw [reducedResidueProduct_eq] at hs
    obtain ⟨w, hw⟩ := rowAll.sound n (by omega) hlt
    rcases testFast_sound factAll (by decide +kernel) hn hlt hw with rfl | rfl | h
    · exact Or.inl ⟨rfl,Nat.pow_left_injective (by decide : (2:ℕ)≠0)
        (hs.symm.trans (by decide +kernel : R 4 + 1 = 2^2))⟩
    · exact Or.inr ⟨rfl,Nat.pow_left_injective (by decide : (2:ℕ)≠0)
        (hs.symm.trans (by decide +kernel : R 5 + 1 = 5^2))⟩
    · exact False.elim (h y hs)
  · rw [reducedResidueProduct_eq]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

#print axioms equation10_of_coverage
end KihelLuca
