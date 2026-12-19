module
public import KihelLarge
public import KihelExceptions
public import KihelGenerated.Snapshot
public import KihelCover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace KihelLuca
open Finset Nat
open Kihel.Reduced Kihel.Certificate.Finite
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

def reducedResidueProduct (n : ℕ) : ℕ :=
  ∏ k ∈ (Icc 1 n).filter (fun k ↦ Nat.Coprime k n), k

theorem reducedResidueProduct_eq (n : ℕ) : reducedResidueProduct n = R n := by
  unfold reducedResidueProduct R indices
  congr 1
  ext k
  simp only [mem_filter,mem_Icc,mem_Ioc,Nat.succ_le_iff,Nat.zero_add]
  rw [Nat.coprime_comm]

private theorem snapshot_zero : snapshot 0 = 1 % M := by decide +kernel

private def trial (p i _w : ℕ) : Bool := p%i != 0

private theorem prime_of_trials {p : ℕ} (h0 : 2≤p) (h1 : p.sqrt<2200)
    (h : Kihel.Certificate.Cover (trial p) 2 2200) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h0,?_⟩
  intro i hi hj hd
  obtain ⟨w, hw⟩ := h.sound i hi (by omega)
  simp [trial, Nat.mod_eq_zero_of_dvd hd] at hw

private theorem prime1594331 : Nat.Prime 1594331 :=
  prime_of_trials (by decide) (Nat.sqrt_lt.mpr (by decide))
    (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 2 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 130 128 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 258 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 386 128 0 (by decide +kernel)))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 514 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 642 128 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 770 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 898 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 1026 128 0 (by decide +kernel)))))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 1154 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 1282 128 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 1410 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 1538 128 0 (by decide +kernel)))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 1666 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 1794 128 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 1922 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 2050 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 2178 22 0 (by decide +kernel)))))))

private theorem prime4783043 : Nat.Prime 4783043 :=
  prime_of_trials (by decide) (Nat.sqrt_lt.mpr (by decide))
    (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 2 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 130 128 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 258 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 386 128 0 (by decide +kernel)))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 514 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 642 128 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 770 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 898 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 1026 128 0 (by decide +kernel)))))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 1154 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 1282 128 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 1410 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 1538 128 0 (by decide +kernel)))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 1666 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 1794 128 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 1922 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 2050 128 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 2178 22 0 (by decide +kernel)))))))

theorem exclude_3_13 (factAll : Kihel.Certificate.Fac.Good M stride snapshot 0 limit) (y : ℕ) : R 1594323 + 1 ≠ y^2 := by
  refine witness_three (n:=1594323) (q:=1594331) (r:=1401050) (v:=437682)
    (w:=55381) (y:=y) (z:=0) factAll snapshot_zero (by decide +kernel) (by decide +kernel) (by decide +kernel) prime1594331
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem exclude_3_14 (factAll : Kihel.Certificate.Fac.Good M stride snapshot 0 limit) (y : ℕ) : R 4782969 + 1 ≠ y^2 := by
  refine witness_three (n:=4782969) (q:=4783043) (r:=1799347) (v:=4036425)
    (w:=399148) (y:=y) (z:=0) factAll snapshot_zero (by decide +kernel) (by decide +kernel) (by decide +kernel) prime4783043
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Kihel–Luca (2008), equation (10), over the positive natural numbers. -/
theorem equation10_of_inputs (hGlobal : Global Shape.Local)
    (factAll : Kihel.Certificate.Fac.Good M stride snapshot 0 limit)
    (rowAll : Kihel.Certificate.Cover (test snapshot) 1 1000000)
    (n y : ℕ) (hn : 0 < n) :
    reducedResidueProduct n + 1 = y^2 ↔ (n = 4 ∧ y = 2) ∨ (n = 5 ∧ y = 5) := by
  rw [reducedResidueProduct_eq]
  constructor
  · intro hs
    have hlt : n<1000000 := by
      by_contra! h
      rcases large_or_two_of_global hGlobal h hs with rfl | rfl
      · exact exclude_3_13 factAll y hs
      · exact exclude_3_14 factAll y hs
    obtain ⟨w, hw⟩ := rowAll.sound n (by omega) hlt
    rcases test_sound factAll snapshot_zero hn hlt hw with rfl | rfl | h
    · exact Or.inl ⟨rfl,Nat.pow_left_injective (by decide : (2:ℕ)≠0)
        (hs.symm.trans (by decide +kernel : R 4 + 1 = 2^2))⟩
    · exact Or.inr ⟨rfl,Nat.pow_left_injective (by decide : (2:ℕ)≠0)
        (hs.symm.trans (by decide +kernel : R 5 + 1 = 5^2))⟩
    · exact False.elim (h y hs)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

#print axioms equation10_of_inputs

end KihelLuca
