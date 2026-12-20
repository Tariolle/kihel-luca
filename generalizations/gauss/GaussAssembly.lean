module

/- Assembly with the finite proof obligations explicit until every shard imports. -/
public import GaussEven
public import GaussOddLarge
public import GaussDoubleLarge
public import GaussOddSieve
public import GaussThreeSieve
public import GaussFastJump

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KihelGauss
open Finset Nat
open scoped BigOperators Nat

structure FiniteInputs : Prop where
  double : ∀ m < 125000000, ∀ y, oddProd m+1=y^2 → m=2 ∨ m=3
  odds : ∀ n r : ℕ, 0<n → n<1000000 → 1<r → Squarefree r → r∣n → Odd r →
    ∀ y, G n r+1=y^2 → n=5 ∧ r=5
  three : ∀ n : ℕ, 1000000≤n → n<6000000 → 3∣n → ∀ y, G n 3+1≠y^2
  brocard : ∀ n, (∃ y : ℕ, n.factorial+1=y^2) → n=4 ∨ n=5 ∨ n=7

private lemma d_one {d : ℕ} (hd : 0<d) (h : rad d=1) : d=1 := by
  by_contra ht
  have hp := Nat.minFac_prime ht
  exact hp.not_dvd_one (h ▸ (prime_dvd_rad_iff hd hp).mpr (Nat.minFac_dvd d))

private lemma d_four {d : ℕ} (hd : 0<d) (hdn : d∣4) (h : rad d=2) : d=2 ∨ d=4 := by
  have hD := Nat.le_of_dvd (by decide : 0<4) hdn
  interval_cases d
  all_goals first | decide +kernel | (revert h; decide +kernel)

private lemma d_six {d : ℕ} (hd : 0<d) (hdn : d∣6) (h : rad d=2) : d=2 := by
  have hD := Nat.le_of_dvd (by decide : 0<6) hdn
  interval_cases d
  all_goals first | decide +kernel | (revert h; decide +kernel) | (revert hdn; decide +kernel)

private lemma d_five {d : ℕ} (hd : 0<d) (hdn : d∣5) (h : rad d=5) : d=5 := by
  have hD := Nat.le_of_dvd (by decide : 0<5) hdn
  interval_cases d
  all_goals first | decide +kernel | (revert h; decide +kernel)

private lemma root_unique {n d y z : ℕ} (hy : G n d+1=y^2) (hz : G n d+1=z^2) : y=z :=
  Nat.pow_left_injective (by decide : (2:ℕ)≠0) (hy.symm.trans hz)

theorem classification_of_coverage (H : FiniteInputs) (n d y : ℕ)
    (hn : 0<n) (hd : 0<d) (hdn : d∣n) :
    (∏ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k d), k)+1=y^2 ↔
      (n=4 ∧ d=1 ∧ y=5) ∨ (n=4 ∧ d=2 ∧ y=2) ∨ (n=4 ∧ d=4 ∧ y=2) ∨
      (n=5 ∧ d=1 ∧ y=11) ∨ (n=5 ∧ d=5 ∧ y=5) ∨ (n=6 ∧ d=2 ∧ y=4) ∨
      (n=7 ∧ d=1 ∧ y=71) := by
  change G n d+1=y^2 ↔ _
  constructor
  · intro hs
    have hg : G n (rad d)+1=y^2 := by rwa [← G_rad hd]
    have hr := rad_pos d
    have hf := rad_sqfree d
    have hrd := (rad_dvd d).trans hdn
    by_cases h1 : rad d=1
    · have hD := d_one hd h1
      subst d
      have hh := hs
      rw [G_one] at hh
      rcases H.brocard n ⟨y,hh⟩ with rfl|rfl|rfl
      · exact Or.inl ⟨rfl,rfl,root_unique hs (by decide +kernel)⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,root_unique hs (by decide +kernel)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl,rfl,root_unique hs (by decide +kernel)⟩)))))
    by_cases he : Even (rad d)
    · by_cases h2 : rad d=2
      · have hD : 2∣n := h2 ▸ hrd
        obtain ⟨m,hm⟩ := hD
        have hprod : G (2*m) 2+1=y^2 := by simpa [hm,h2] using hg
        have hcut := double_bound hprod
        rw [G_two] at hprod
        rcases H.double m (by omega) y hprod with rfl|rfl
        · have hd4 : d∣4 := by simpa [hm] using hdn
          rcases d_four hd hd4 h2 with rfl|rfl
          · exact Or.inr (Or.inl ⟨by omega,rfl,root_unique (by simpa [hm] using hs) (by decide +kernel)⟩)
          · exact Or.inr (Or.inr (Or.inl
              ⟨by omega,rfl,root_unique (by simpa [hm] using hs) (by decide +kernel)⟩))
        · have hd6 : d∣6 := by simpa [hm] using hdn
          have hd2 := d_six hd hd6 h2
          subst d
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨by omega,rfl,root_unique (by simpa [hm] using hs) (by decide +kernel)⟩)))))
      · exact False.elim (even_rad_composite_impossible hr hf he h2 hrd hg)
    · have ho := Nat.not_even_iff_odd.mp he
      rcases odd_bound hr hf hrd ho hg with hsmall|⟨h3,hn6⟩
      · obtain ⟨rfl,h5⟩ := H.odds n (rad d) hn hsmall (by omega) hf hrd ho y hg
        have hD := d_five hd hdn h5
        subst d
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl,rfl,root_unique hs (by decide +kernel)⟩))))
      · by_cases hs' : n<1000000
        · obtain ⟨_,h5⟩ := H.odds n (rad d) hn hs' (by omega) hf hrd ho y hg
          omega
        · exact False.elim (H.three n (by omega) hn6 (h3 ▸ hrd) y (by simpa [h3] using hg))
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> decide +kernel

/-- Converts concretely verified intervals to the assembly's only finite inputs. -/
theorem finiteInputs_of_covers {M₂ Mₒ : DoubleSieve.PrimeSet} {x₂ x₃ y₂ y₃ : ℕ}
    (h₂ : DoubleSieve.Verified M₂ 0 125000000 x₂ y₂) (hx₂ : x₂=1%M₂.modulus)
    (hMₒ : Mₒ.Valid) (fac : ℕ→ℕ)
    (hfac : ∀ i≤1000000, fac i%Mₒ.modulus=i.factorial%Mₒ.modulus)
    (hₒ : OddSieve.Covered Mₒ fac 1 1000000)
    (h₃ : ThreeSieve.Verified Mₒ 333334 2000000 x₃ y₃)
    (hx₃ : x₃=ThreeSieve.prod3 333334%Mₒ.modulus)
    (hB : ∀ n, (∃ y : ℕ, n.factorial+1=y^2) → n=4 ∨ n=5 ∨ n=7) :
    FiniteInputs := by
  have hD := (h₂.sound (by simpa [oddProd_zero] using hx₂)).2
  have hT := (h₃.sound hx₃).2
  refine ⟨fun m hm y hy ↦ hD m (Nat.zero_le _) hm y hy,?_,?_,hB⟩
  · intro n r hn hcut hr hf hrd ho y hy
    obtain ⟨f,w,hw⟩ := hₒ.sound n hn hcut
    exact OddSieve.row_sound hMₒ hn hr hf hrd ho (fun p hp i hi ↦ by
      rw [← Nat.mod_mod_of_dvd (fac i) hp,← Nat.mod_mod_of_dvd i.factorial hp,
        hfac i (by omega)]) hw hy
  · intro n hn hb hdiv y hy
    obtain ⟨m,hm⟩ := hdiv
    have h' : G (3*m) 3+1=y^2 := by simpa [hm] using hy
    rw [ThreeSieve.G_three] at h'
    exact hT m (by omega) (by omega) y h'

#print axioms classification_of_coverage
#print axioms finiteInputs_of_covers
end KihelGauss
