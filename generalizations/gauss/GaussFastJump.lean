module

/- Sparse replay: jump from one certified dyadic candidate to the next. -/
public import GaussDoubleSieve
import all GaussDoubleSieve

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
namespace KihelGauss.DoubleSieve

def gapProd : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,m => (2*m+1)*gapProd k (m+1)

lemma gapProd_spec (k m : ℕ) : oddProd (m+k)=oddProd m*gapProd k m := by
  induction k generalizing m with
  | zero => simp [gapProd]
  | succ k ih => rw [show m+(k+1)=m+1+k by omega,ih,oddProd_succ,gapProd,Nat.mul_assoc]

def jump (M d m x : ℕ) : ℕ := x*gapProd d m%M

lemma jump_spec (M d m : ℕ) : jump M d m (oddProd m%M)=oddProd (m+d)%M := by
  rw [jump,Nat.mod_mul_mod,gapProd_spec]

def scanSlots (M : PrimeSet) (radix stop endx : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [],m,x,_ => decide (m≤stop) && jump M.modulus (stop-m) m x == endx
  | j::rest,m,x,w =>
    let z := jump M.modulus (j-m) m x
    if m≤j then
      if j=2 ∨ j=3 then scanSlots M radix stop endx rest j z w
      else row M z (w%radix) && scanSlots M radix stop endx rest j z (w/radix)
    else false

theorem scanSlots_sound {M : PrimeSet} (hM : M.Valid) {radix stop endx m w : ℕ}
    {slots : List ℕ} (h : scanSlots M radix stop endx slots m (oddProd m%M.modulus) w=true) :
    endx=oddProd stop%M.modulus ∧ ∀ j∈slots, ∀ y, oddProd j+1=y^2 → j=2 ∨ j=3 := by
  induction slots generalizing m w with
  | nil =>
    simp only [scanSlots,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rw [jump_spec,show m+(stop-m)=stop by omega] at h
    exact ⟨h.2.symm,by simp⟩
  | cons j slots ih =>
    rw [scanSlots] at h
    split at h
    · rename_i hle
      rw [jump_spec,show m+(j-m)=j by omega] at h
      split at h
      · rename_i hs
        obtain ⟨he,hc⟩ := ih h
        refine ⟨he,?_⟩
        intro u hu y hy
        rcases List.mem_cons.mp hu with rfl|hu
        · exact hs
        · exact hc u hu y hy
      · simp only [Bool.and_eq_true] at h
        obtain ⟨he,hc⟩ := ih h.2
        refine ⟨he,?_⟩
        intro u hu y hy
        rcases List.mem_cons.mp hu with rfl|hu
        · exact False.elim (row_sound hM h.1 y hy)
        · exact hc u hu y hy
    · contradiction

/-- Only one period/mask comparison is certified, independently of the size of n. -/
def offsetCheck (bits : ℕ) (offsets : List ℕ) : Bool :=
  (List.range period).all (fun i ↦ !bit bits i || offsets.contains i)

private lemma offset_sound {bits i : ℕ} {S : List ℕ}
    (h : offsetCheck bits S=true) (hi : i<period) (hb : bit bits i=true) : i∈S := by
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [hb] at hh
  exact List.contains_iff_mem.mp (by simpa using hh)

def repeatOffsets (base : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => repeatOffsets base k ++ base.map (fun x ↦ k*period+x)

private lemma repeatOffsets_complete {bits x : ℕ} {S : List ℕ}
    (h : offsetCheck bits S=true) (hx : bit bits x=true)
    (k : ℕ) (hk : x<k*period) : x∈repeatOffsets S k := by
  induction k with
  | zero => simp at hk
  | succ k ih =>
    rw [repeatOffsets,List.mem_append]
    by_cases hlt : x<k*period
    · exact Or.inl (ih hlt)
    · apply Or.inr
      rw [Nat.add_mul,one_mul] at hk
      have hh : x-k*period < period := by omega
      have he : x%period=x-k*period := by
        have h0 : x=k*period+(x-k*period) := by omega
        conv_lhs => rw [h0]
        simp [Nat.add_mod, Nat.mod_eq_of_lt hh]
      have hB : bit bits (x-k*period)=true := by
        unfold bit at hx ⊢
        rw [← he,Nat.mod_mod]
        exact hx
      exact List.mem_map.mpr ⟨x-k*period,offset_sound h hh hB,by omega⟩

def blockSlots (base : List ℕ) (start len : ℕ) : List ℕ :=
  (((repeatOffsets base ((len+period-1)/period)).filter (·<len)).map (start+·))

def checkJump (M : PrimeSet) (base : List ℕ) (radix start len x endx w : ℕ) : Bool :=
  scanSlots M radix (start+len) endx (blockSlots base start len) start x w

/-- Transparent interval proposition used by both dense and sparse replays. -/
structure Verified (M : PrimeSet) (i k x y : ℕ) : Prop where
  sound : x=oddProd i%M.modulus → y=oddProd k%M.modulus ∧
    ∀ j, i≤j → j<k → ∀ v, oddProd j+1=v^2 → j=2 ∨ j=3

theorem Verified.join {M : PrimeSet} {i j k x y z : ℕ}
    (h1 : Verified M i j x y) (h2 : Verified M j k y z) : Verified M i k x z := by
  constructor
  intro hx
  obtain ⟨hy,p1⟩ := h1.sound hx
  obtain ⟨hz,p2⟩ := h2.sound hy
  exact ⟨hz,fun v vi vk a ha ↦ by
    by_cases hv : v<j
    · exact p1 v vi hv a ha
    · exact p2 v (by omega) vk a ha⟩

theorem Verified.dense {M : PrimeSet} {bits radix i k x y : ℕ}
    (hM : M.Valid) (hbits : bitCheck bits period 0 1=true)
    (h : Checked M bits radix i k x y) : Verified M i k x y :=
  ⟨Checked.sound hM hbits h⟩

theorem Verified.sparseChunk {M : PrimeSet} {bits radix start len x endx w : ℕ}
    {base : List ℕ} (hM : M.Valid) (hbits : bitCheck bits period 0 1=true)
    (ho : offsetCheck bits base=true) (hp : start%period=0)
    (h : checkJump M base radix start len x endx w=true) :
    Verified M start (start+len) x endx := by
  constructor
  intro hx
  subst x
  obtain ⟨he,hc⟩ := scanSlots_sound hM h
  refine ⟨he,?_⟩
  intro j hj hj' y hy
  have hb : bit bits j=true := bit_sound hbits hy
  have he' : j%period = (j-start)%period := by
    conv_lhs => rw [show j=start+(j-start) by omega]
    rw [Nat.add_mod,hp,zero_add,Nat.mod_mod]
  have hb' : bit bits (j-start)=true := by
    unfold bit at *
    rwa [← he']
  have hh : j-start < ((len+period-1)/period)*period := by
    unfold period; omega
  have hmem := repeatOffsets_complete ho hb' _ hh
  apply hc j ?_ y hy
  exact List.mem_map.mpr ⟨j-start,List.mem_filter.mpr ⟨hmem,by simp; omega⟩,by omega⟩

#print axioms Verified.sparseChunk
end KihelGauss.DoubleSieve
