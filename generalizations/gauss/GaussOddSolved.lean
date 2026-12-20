module

/- This unconditional partial classification needs no odd double-factorial coverage. -/
public import GaussReducedAssembly
public import GaussOddKernelGenerated.Compatibility
public import GaussOddGenerated.FactorAll
public import GaussOddGenerated.EarlyAll
public import GaussOddGenerated.ThreeAll
public import Erdos398Pure
import all GaussAssembly

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KihelGauss
open scoped BigOperators Nat

theorem odd_divisor_classification (n d y : ℕ) (hn : 0<n) (hd : 0<d) (hdn : d∣n) (ho : Odd d) :
    (∏ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k d), k)+1=y^2 ↔
      (n=4 ∧ d=1 ∧ y=5) ∨ (n=5 ∧ d=1 ∧ y=11) ∨
      (n=5 ∧ d=5 ∧ y=5) ∨ (n=7 ∧ d=1 ∧ y=71) := by
  change G n d+1=y^2 ↔ _
  constructor
  · intro hs
    have hg : G n (rad d)+1=y^2 := by rwa [← G_rad hd]
    have hr := rad_pos d
    have hf := rad_sqfree d
    have hrd := (rad_dvd d).trans hdn
    have hor : Odd (rad d) := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact (Nat.not_even_iff_odd.mpr ho)
        (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans (rad_dvd d)))
    by_cases h1 : rad d=1
    · have hD := d_one hd h1
      subst d
      have hh := hs
      rw [G_one] at hh
      rcases (_root_.erdos_398 n).mp ⟨y,hh⟩ with rfl|rfl|rfl
      · exact Or.inl ⟨rfl,rfl,root_unique hs (by decide +kernel)⟩
      · exact Or.inr (Or.inl ⟨rfl,rfl,root_unique hs (by decide +kernel)⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,root_unique hs (by decide +kernel)⟩))
    by_cases h3 : rad d=3
    · have hcut : n<6000000 := by
        rcases odd_bound hr hf hrd hor hg with h|⟨_,h⟩ <;> omega
      obtain ⟨m,hm⟩ := (show 3∣n by simpa [h3] using hrd)
      have h' : G (3*m) 3+1=y^2 := by simpa [hm,h3] using hg
      rw [ThreeSieve.G_three] at h'
      have ht := ((GaussOddGenerated.earlyThree.join GaussOddGenerated.bandThree).sound
        GaussOddGenerated.startEarly).2
      exact False.elim (ht m (by omega) (by omega) y h')
    have hn350 : n<350000 := by
      rcases odd_tight_bound (by omega : 1<rad d) hf hrd hor h3 hg with
        h|⟨_,h⟩|⟨_,h⟩ <;> omega
    obtain ⟨f,w,hw⟩ := GaussOddKernelGenerated.checkedKeptOdd.sound n hn hn350
    have hh := OddSieve.kept_row_sound GaussOddGenerated.primes_valid hn (by omega : 1<rad d)
      hf hrd hor h3 (fun p hp i hi ↦ by
        rw [← Nat.mod_mod_of_dvd (GaussOddGenerated.factorialAt i) hp,
          ← Nat.mod_mod_of_dvd i.factorial hp,
          GaussOddGenerated.fac_correct i (by omega)]) hw hg
    obtain ⟨rfl,h5⟩ := hh
    have hd5 := d_five hd hdn h5
    subst d
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,root_unique hs (by decide +kernel)⟩))
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> decide +kernel

#print axioms odd_divisor_classification
end KihelGauss
