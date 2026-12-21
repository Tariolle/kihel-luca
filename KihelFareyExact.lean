module

public import KihelFareyKernel

@[expose] public section
namespace KihelFarey

/-- Factorial extension; a checkpoint starts at any certified seed. -/
def factFrom (seed start : Nat) : Nat → Nat
  | 0 => seed
  | k+1 => factFrom seed start k * (start+k+1)

def factorial (n : Nat) : Nat := factFrom 1 0 n

theorem factFrom_add (seed start a b : Nat) :
    factFrom seed start (a+b) = factFrom (factFrom seed start a) (start+a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, factFrom, factFrom, ih]; simp only [Nat.add_assoc]

/-- Pair each small divisor with its complement. A square root occurs only once. -/
def smallDivisors (n : Nat) : List Nat :=
  ((List.range n.sqrt).map Nat.succ).filter (fun d => n % d == 0)

def divProd (n : Nat) : Nat :=
  let ds := smallDivisors n
  (ds ++ (ds.filter (fun d => decide (n.sqrt < n/d))).map (fun d => n/d)).prod

def prodPowers : List (Nat × Nat) → Nat
  | [] => 1
  | (p,e)::es => p^e * prodPowers es

/-- Elementary primality certificate, specialized here to small factors of `n`. -/
def atom (p : Nat) : Bool :=
  decide (0 < p) && (List.range (p.sqrt+1)).all (fun a => decide (a < 2) || !(p%a == 0))

private theorem atom_pos {p : Nat} (h : atom p = true) : 0 < p := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

private theorem atom_small {p u : Nat} (h : atom p = true) (hu : u ∣ p) (hsmall : u ≤ p.sqrt) : u < 2 := by
  have H := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 u (List.mem_range.mpr (by omega))
  have he := Nat.dvd_iff_mod_eq_zero.mp hu
  rw [he] at H
  simpa using H

private theorem atom_dvd {p u : Nat} (h : atom p = true) (hu : u ∣ p) : u=1 ∨ u=p := by
  have hp := atom_pos h
  obtain ⟨v,hv⟩ := hu
  have hu0 : 0 < u := by
    by_cases hzero : u=0
    · simp [hzero] at hv; omega
    · omega
  have hv0 : 0 < v := by
    by_cases hzero : v=0
    · simp [hzero] at hv; omega
    · omega
  by_cases hs : u ≤ p.sqrt
  · have hh := atom_small h (show u∣p from ⟨v,hv⟩) hs
    exact Or.inl (by omega)
  · have hh : v ≤ p.sqrt := by
      by_cases hg : v ≤ p.sqrt
      · exact hg
      · have hb := Nat.lt_succ_sqrt p
        have hs' : p.sqrt+1 ≤ u := by omega
        have hg' : p.sqrt+1 ≤ v := by omega
        have hm := Nat.mul_le_mul hs' hg'
        rw [← hv] at hm
        exact False.elim (Nat.not_le_of_lt hb hm)
    have ht := atom_small h (show v∣p from ⟨u,hv.trans (Nat.mul_comm ..)⟩) hh
    have hv1 : v=1 := by omega
    exact Or.inr (by simpa [hv1] using hv.symm)

private theorem atom_pow_dvd {p e u : Nat} (ha : atom p = true) (hu : u ∣ p^e) :
    ∃ k, k ≤ e ∧ u=p^k := by
  induction e generalizing u with
  | zero =>
    rw [Nat.pow_zero] at hu
    exact ⟨0, Nat.le_refl _, by simpa using Nat.dvd_one.mp hu⟩
  | succ e ih =>
    rw [Nat.pow_succ] at hu
    obtain ⟨v,w,hv,hw,he⟩ := Nat.dvd_mul.mp hu
    obtain ⟨k,hk,hkv⟩ := ih hv
    rcases atom_dvd ha hw with hs | hs
    · exact ⟨k,by omega,by simpa [hs,hkv] using he.symm⟩
    · exact ⟨k+1,by omega,by simpa [hs,hkv,Nat.pow_succ] using he.symm⟩

private theorem powers_pos {es : List (Nat × Nat)} (ha : es.all (fun a => atom a.1)=true) :
    0 < prodPowers es := by
  induction es with
  | nil => decide
  | cons a as ih =>
    obtain ⟨p,e⟩ := a
    have hb := Bool.and_eq_true_iff.mp ha
    exact Nat.mul_pos (Nat.pow_pos (atom_pos hb.1)) (ih hb.2)

private theorem split_dvd {es : List (Nat × Nat)} (ha : es.all (fun a => atom a.1)=true)
    {R : Nat} (h : R ∣ prodPowers es) :
    ∃ r s, r ∈ cores (es.map Prod.fst) ∧ 0 < r ∧ 0 < s ∧ R=r*s^2 := by
  induction es generalizing R with
  | nil =>
    rw [prodPowers] at h
    rw [Nat.dvd_one.mp h]
    exact ⟨1,1,by simp [cores],by decide,by decide,by decide⟩
  | cons a es ih =>
    obtain ⟨p,e⟩ := a
    have ha' := Bool.and_eq_true_iff.mp ha
    rw [prodPowers] at h
    obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp h
    obtain ⟨k,_,rfl⟩ := atom_pow_dvd ha'.1 hu
    obtain ⟨r,s,hr,h0,hs,rfl⟩ := ih ha'.2 hv
    have hp := atom_pos ha'.1
    let j := k/2
    have hk : p^k = p^(k%2)*(p^j)^2 := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      dsimp [j]
      exact congrArg (p ^ ·) (by omega)
    have hm : p^(k%2)*r ∈ cores (((p,e)::es).map Prod.fst) := by
      simp only [List.map_cons, cores, List.mem_append, List.mem_map]
      rcases Nat.mod_two_eq_zero_or_one k with hzero | hone
      · left; simpa [hzero] using hr
      · right; exact ⟨r, hr, by simp [hone]⟩
    refine ⟨p^(k%2)*r,p^j*s,hm,Nat.mul_pos (Nat.pow_pos hp) h0,
      Nat.mul_pos (Nat.pow_pos hp) hs,?_⟩
    rw [← he,hk,Nat.mul_pow]
    ac_rfl

/-- One complete finite exclusion; no Mathlib, residue masks, or compiler-trusted checks. -/
theorem exclude {N F T S : Nat} (es : List (Nat × Nat)) (ws : List (Nat × Gap))
    (hf : F*T = N) (he : T=prodPowers es) (ha : es.all (fun a => atom a.1)=true)
    (hS : T<(S+1)^2) (hm : ws.map Prod.fst = cores (es.map Prod.fst))
    (hc : (ws.all fun (r,w) => w.check (F*r) S) = true)
    {Q y : Nat} (hq : 0 < Q) (hd : Q ∣ T) : N/Q+1 ≠ y^2 := by
  obtain ⟨R,hR⟩ := hd
  have hRd : R ∣ prodPowers es := by rw [← he, hR]; exact Nat.dvd_mul_left _ _
  have hpos : 0 < T := he ▸ powers_pos ha
  have hRT : R≤T := Nat.le_of_dvd hpos (he ▸ hRd)
  obtain ⟨r,s,hr,hr0,hs,hRs⟩ := split_dvd ha hRd
  have hsS : s≤S := by
    have hs2 : s^2≤T := by
      calc
        s^2 = 1*s^2 := (Nat.one_mul _).symm
        _ ≤ r*s^2 := Nat.mul_le_mul_right _ (by omega)
        _ = R := hRs.symm
        _ ≤ T := hRT
    by_cases hn : s≤S
    · exact hn
    · exact False.elim (Nat.not_le_of_lt (Nat.lt_of_le_of_lt hs2 hS)
        (Nat.pow_le_pow_left (by omega : S+1≤s) 2))
  obtain ⟨⟨r',w⟩,hw,hrw⟩ := List.mem_map.mp (hm.symm ▸ hr)
  change r' = r at hrw
  subst r'
  have hcheck := List.all_eq_true.mp hc (r,w) hw
  rw [← hf,hR,show F*(Q*R)=(F*R)*Q by ac_rfl,Nat.mul_div_cancel _ hq,hRs,← Nat.mul_assoc]
  exact Gap.sound hcheck hs hsS

#print axioms exclude
end KihelFarey
