module

/- Assembly with the narrowed odd certificates and a split radical-three chain. -/
public import GaussCorollaries
public import GaussOddKept
public import GaussOddTight

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KihelGauss
open scoped Nat

theorem finiteInputs_of_reduced_covers {M₂ Mₒ : DoubleSieve.PrimeSet} {x₂ x₃ mid₃ y₂ y₃ : ℕ}
    (h₂ : DoubleSieve.Verified M₂ 0 125000000 x₂ y₂) (hx₂ : x₂=1%M₂.modulus)
    (hMₒ : Mₒ.Valid) (fac : ℕ→ℕ)
    (hfac : ∀ i≤1000000, fac i%Mₒ.modulus=i.factorial%Mₒ.modulus)
    (hₒ : OddSieve.Kept Mₒ fac 1 350000)
    (h₃e : ThreeSieve.Verified Mₒ 1 333334 x₃ mid₃)
    (h₃l : ThreeSieve.Verified Mₒ 333334 2000000 mid₃ y₃)
    (hx₃ : x₃=ThreeSieve.prod3 1%Mₒ.modulus)
    (hB : ∀ n, (∃ y : ℕ, n.factorial+1=y^2) → n=4 ∨ n=5 ∨ n=7) :
    FiniteInputs := by
  have hD := (h₂.sound (by simpa [oddProd_zero] using hx₂)).2
  have hT := ((h₃e.join h₃l).sound hx₃).2
  have hThree (n : ℕ) (hn : 0<n) (hb : n<6000000) (hdiv : 3∣n) (y : ℕ) :
      G n 3+1≠y^2 := by
    intro hy
    obtain ⟨m,hm⟩ := hdiv
    have h' : G (3*m) 3+1=y^2 := by simpa [hm] using hy
    rw [ThreeSieve.G_three] at h'
    exact hT m (by omega) (by omega) y h'
  refine ⟨fun m hm y hy ↦ hD m (Nat.zero_le _) hm y hy,?_,?_,hB⟩
  · intro n r hn hcut hr hf hrd ho y hy
    by_cases h3 : r=3
    · exact False.elim (hThree n hn (by omega) (h3 ▸ hrd) y (by simpa [h3] using hy))
    have ht := odd_tight_bound hr hf hrd ho h3 hy
    have hn350 : n<350000 := by rcases ht with h|⟨_,h⟩|⟨_,h⟩ <;> omega
    obtain ⟨f,w,hw⟩ := hₒ.sound n hn hn350
    exact OddSieve.kept_row_sound hMₒ hn hr hf hrd ho h3 (fun p hp i hi ↦ by
      rw [← Nat.mod_mod_of_dvd (fac i) hp,← Nat.mod_mod_of_dvd i.factorial hp,
        hfac i (by omega)]) hw hy
  · intro n hn hb hdiv y
    exact hThree n (by omega) hb hdiv y

#print axioms finiteInputs_of_reduced_covers
end KihelGauss
