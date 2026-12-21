module

/- Sparse replay: jump from one certified dyadic candidate to the next. -/
public import GaussDoubleSieve
public import GaussKernelDouble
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
  KernelDouble.checkJump ⟨M.modulus, M.pick, M.count⟩ base radix start len x endx w

private lemma kRow_eq (M : PrimeSet) (x w : ℕ) :
    KernelDouble.row ⟨M.modulus, M.pick, M.count⟩ x w = row M x w := rfl

private lemma kGapProd_eq (k m : ℕ) : KernelDouble.gapProd k m = gapProd k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [KernelDouble.gapProd, gapProd, ih]

private lemma kJump_eq (M d m x : ℕ) : KernelDouble.jump M d m x = jump M d m x := by
  simp [KernelDouble.jump, jump, kGapProd_eq]

private lemma kScanSlots_eq (M : PrimeSet) (radix stop endx : ℕ) (S : List ℕ) (m x w : ℕ) :
    KernelDouble.scanSlots ⟨M.modulus, M.pick, M.count⟩ radix stop endx S m x w =
      scanSlots M radix stop endx S m x w := by
  induction S generalizing m x w with
  | nil => simp [KernelDouble.scanSlots, scanSlots, kJump_eq]
  | cons j S ih => simp only [KernelDouble.scanSlots, scanSlots, kJump_eq, kRow_eq, ih]

private lemma kRepeatOffsets_eq (base : List ℕ) (k : ℕ) :
    KernelDouble.repeatOffsets base k = repeatOffsets base k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [KernelDouble.repeatOffsets, repeatOffsets, KernelDouble.period, period, ih]

private lemma kBlockSlots_eq (base : List ℕ) (s l : ℕ) :
    KernelDouble.blockSlots base s l = blockSlots base s l := by
  simp [KernelDouble.blockSlots, blockSlots, KernelDouble.period, period, kRepeatOffsets_eq]

private lemma checkJumpSlow_eq (M : PrimeSet) (base : List ℕ) (radix start len x endx w : ℕ) :
    KernelDouble.checkJumpSlow ⟨M.modulus, M.pick, M.count⟩ base radix start len x endx w =
      scanSlots M radix (start + len) endx (blockSlots base start len) start x w := by
  simp [KernelDouble.checkJumpSlow, kScanSlots_eq, kBlockSlots_eq]

private lemma gapRec_eq (k m : ℕ) : KernelDouble.gapRec k (2 * m + 1) = gapProd k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have h1 : Nat.add (2 * m + 1) 2 = 2 * (m + 1) + 1 := by change (2 * m + 1) + 2 = _; omega
    simp only [KernelDouble.gapRec, gapProd, h1, ih]
    rfl

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private lemma nat_sr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

private lemma not_le_of_ble_false {a b : ℕ} (h : Nat.ble a b = false) : ¬(a ≤ b) := by
  intro hle
  have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hle
  rw [ht] at h
  cases h

private lemma gapFast_eq_gapRec (d a : ℕ) : KernelDouble.gapFast d a = KernelDouble.gapRec d a := by
  unfold KernelDouble.gapFast
  cases h1 : Nat.beq d 1
  · cases h16 : Nat.beq d 16
    · cases h15 : Nat.beq d 15
      · cases h12 : Nat.beq d 12
        · cases h3 : Nat.beq d 3
          · cases h2 : Nat.beq d 2
            · cases h13 : Nat.beq d 13
              · rfl
              · obtain rfl := Nat.eq_of_beq_eq_true h13
                simp only [KernelDouble.prod8, KernelDouble.prod4, KernelDouble.gapRec, nat_add_eq, nat_mul_eq]
                ring
            · obtain rfl := Nat.eq_of_beq_eq_true h2
              simp only [KernelDouble.gapRec, nat_add_eq, nat_mul_eq]
              ring
          · obtain rfl := Nat.eq_of_beq_eq_true h3
            simp only [KernelDouble.gapRec, nat_add_eq, nat_mul_eq]
            ring
        · obtain rfl := Nat.eq_of_beq_eq_true h12
          simp only [KernelDouble.prod8, KernelDouble.prod4, KernelDouble.gapRec, nat_add_eq, nat_mul_eq]
          ring
      · obtain rfl := Nat.eq_of_beq_eq_true h15
        simp only [KernelDouble.prod8, KernelDouble.prod4, KernelDouble.gapRec, nat_add_eq, nat_mul_eq]
        ring
    · obtain rfl := Nat.eq_of_beq_eq_true h16
      simp only [KernelDouble.prod8, KernelDouble.prod4, KernelDouble.gapRec, nat_add_eq, nat_mul_eq]
      ring
  · obtain rfl := Nat.eq_of_beq_eq_true h1
    simp only [KernelDouble.gapRec, nat_mul_eq]
    omega

private lemma jumpFast_eq (M d m x : ℕ) : KernelDouble.jumpFast M d m x = jump M d m x := by
  unfold KernelDouble.jumpFast jump
  change (x * KernelDouble.gapFast d (2 * m + 1)) % M = (x * gapProd d m) % M
  rw [gapFast_eq_gapRec, gapRec_eq]

private lemma rowFast_eq {M : PrimeSet} (hc : M.count = 32) (x w : ℕ) :
    KernelDouble.rowFast ⟨M.modulus, M.pick, M.count⟩ x w = row M x w := by
  unfold KernelDouble.rowFast row
  have hland : Nat.land w 31 = w % 32 := by
    rw [nat_land_eq]
    simpa using Nat.and_two_pow_sub_one_eq_mod w 5
  have hsr : Nat.shiftRight w 5 = w / 32 := by
    rw [nat_sr_eq]
    simpa using Nat.shiftRight_eq_div_pow w 5
  simp only [hc, hland, hsr]
  have hmod : w % 32 < 32 := Nat.mod_lt w (by omega)
  simp only [hmod, decide_true, Bool.true_and]
  cases h1 : Nat.ble 1 (w / 32)
  · have h0 : ¬(0 < w / 32) := by
      have := not_le_of_ble_false h1; omega
    simp [h0]
  · have h0 : 0 < w / 32 := by
      have := Nat.le_of_ble_eq_true h1; omega
    simp only [h0, decide_true, Bool.true_and]
    cases h2 : Nat.ble (Nat.add (w / 32) 1) (M.pick (w % 32))
    · have hlt : ¬(w / 32 < M.pick (w % 32)) := by
        have := not_le_of_ble_false h2; rw [nat_add_eq] at this; omega
      simp [hlt]
    · have hlt : w / 32 < M.pick (w % 32) := by
        have := Nat.le_of_ble_eq_true h2; rw [nat_add_eq] at this; omega
      simp only [hlt, decide_true, Bool.true_and]
      have hsq : Nat.mul (w / 32) (w / 32) = (w / 32) ^ 2 := by
        rw [nat_mul_eq, Nat.pow_two]
      change Nat.beq ((x + 1 + Nat.mul (w / 32) (w / 32)) % M.pick (w % 32)) 0 =
        ((x + 1 + (w / 32) ^ 2) % M.pick (w % 32) == 0)
      rw [hsq]; rfl

private lemma land_mask40 (w : ℕ) : (w &&& KernelDouble.mask40) = w % 2 ^ 40 := by
  have h : KernelDouble.mask40 = 2 ^ 40 - 1 := by decide +kernel
  rw [h]; exact Nat.and_two_pow_sub_one_eq_mod w 40

private lemma land_mask36w (w : ℕ) : Nat.land w KernelDouble.mask36w = w % 2 ^ 1440 := by
  have h : KernelDouble.mask36w = 2 ^ 1440 - 1 := by decide +kernel
  rw [nat_land_eq, h]; exact Nat.and_two_pow_sub_one_eq_mod w 1440

private lemma mod_div_pow_eq {a b k m : ℕ} (h : a % 2 ^ (k + m) = b % 2 ^ (k + m)) :
    (a / 2 ^ k) % 2 ^ m = (b / 2 ^ k) % 2 ^ m := by
  rw [Nat.pow_add] at h
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]

private lemma mod_low_pow_eq {a b k m : ℕ} (h : a % 2 ^ (k + m) = b % 2 ^ (k + m)) :
    a % 2 ^ k = b % 2 ^ k := by
  rw [Nat.pow_add] at h
  have h1 := congrArg (· % 2 ^ k) h
  simpa [Nat.mod_mul_right_mod] using h1

private lemma takeExact_sound {M : PrimeSet} (hc : M.count = 32) {pStart : ℕ} (hp : 4 ≤ pStart)
    {stop endx : ℕ} {tailSlots : List ℕ} {cont : List ℕ → ℕ → ℕ → Bool} :
    ∀ (n : ℕ) (l : List ℕ) (m x ws w : ℕ),
      ws % 2 ^ (40 * n) = w % 2 ^ (40 * n) →
      KernelDouble.takeExact ⟨M.modulus, M.pick, M.count⟩ pStart cont n l m x ws = true →
      (∀ l_rem m_end x_end, cont l_rem m_end x_end = true →
        (∀ o ∈ l_rem, o < 2048) ∧
        scanSlots M (2 ^ 40) stop endx (l_rem.map (pStart + ·) ++ tailSlots) m_end x_end (w / 2 ^ (40 * n)) = true) →
      (∀ o ∈ l, o < 2048) ∧
      scanSlots M (2 ^ 40) stop endx (l.map (pStart + ·) ++ tailSlots) m x w = true
  | 0, l, m, x, _, w, _, hok, hcont => by
    simpa [KernelDouble.takeExact] using hcont l m x hok
  | _ + 1, [], _, _, _, _, _, hok, _ => by
    simp [KernelDouble.takeExact] at hok
  | n + 1, o :: rest, m, x, ws, w, hws, hok, hcont => by
    unfold KernelDouble.takeExact at hok
    simp only [nat_add_eq, nat_sub_eq, nat_land_eq, nat_sr_eq] at hok
    cases ho : Nat.ble o 2047
    · simp [ho] at hok
    · simp only [ho] at hok
      have ho_lt : o < 2048 := by have := Nat.le_of_ble_eq_true ho; omega
      cases hle : Nat.ble m (pStart + o)
      · simp [hle] at hok
      · simp only [hle] at hok
        have hmj : m ≤ pStart + o := Nat.le_of_ble_eq_true hle
        cases hrow : KernelDouble.rowFast ⟨M.modulus, M.pick, M.count⟩
            (KernelDouble.jumpFast M.modulus (pStart + o - m) m x)
            (ws &&& KernelDouble.mask40)
        · simp [hrow] at hok
        · simp only [hrow] at hok
          have hexp : 40 * (n + 1) = 40 + 40 * n := by omega
          rw [hexp] at hws
          have hws_low : ws % 2 ^ 40 = w % 2 ^ 40 := mod_low_pow_eq hws
          have hws_hi : (ws / 2 ^ 40) % 2 ^ (40 * n) = (w / 2 ^ 40) % 2 ^ (40 * n) :=
            mod_div_pow_eq hws
          have hsr : ws >>> 40 = ws / 2 ^ 40 := Nat.shiftRight_eq_div_pow ws 40
          rw [hsr] at hok
          have hdiv : (w / 2 ^ 40) / 2 ^ (40 * n) = w / 2 ^ (40 * (n + 1)) := by
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, ← hexp]
          obtain ⟨hrest_lt, hscan_rest⟩ :=
            takeExact_sound hc hp n rest (pStart + o)
              (KernelDouble.jumpFast M.modulus (pStart + o - m) m x)
              (ws / 2 ^ 40) (w / 2 ^ 40) hws_hi hok
              (fun l_rem m_end x_end h => by rw [hdiv]; exact hcont l_rem m_end x_end h)
          refine ⟨?_, ?_⟩
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact ho_lt
            · exact hrest_lt u hu
          · simp only [List.map_cons, List.cons_append, scanSlots]
            have hne : ¬(pStart + o = 2 ∨ pStart + o = 3) := by omega
            simp only [hmj, ite_true, hne, ite_false, Bool.and_eq_true]
            have hj_eq : KernelDouble.jumpFast M.modulus (pStart + o - m) m x =
                jump M.modulus (pStart + o - m) m x := jumpFast_eq _ _ _ _
            rw [hj_eq, land_mask40, hws_low, rowFast_eq hc] at hrow
            rw [hj_eq] at hscan_rest
            exact ⟨hrow, hscan_rest⟩

private lemma scanPeriod216_sound {M : PrimeSet} (hc : M.count = 32) {pStart : ℕ} (hp : 4 ≤ pStart)
    {stop endx : ℕ} {tailSlots : List ℕ} {cont : ℕ → ℕ → ℕ → Bool}
    (base : List ℕ) (m x w : ℕ)
    (hok : KernelDouble.scanPeriod216 ⟨M.modulus, M.pick, M.count⟩ pStart base cont m x w = true)
    (hcont : ∀ m_end x_end, cont m_end x_end (w / 2 ^ 8640) = true →
      scanSlots M (2 ^ 40) stop endx tailSlots m_end x_end (w / 2 ^ 8640) = true) :
    (∀ o ∈ base, o < 2048) ∧
    scanSlots M (2 ^ 40) stop endx (base.map (pStart + ·) ++ tailSlots) m x w = true := by
  unfold KernelDouble.scanPeriod216 at hok
  have hstep : ∀ (k : ℕ), (w / 2 ^ k) / 2 ^ (40 * 36) = w / 2 ^ (k + 1440) := fun k => by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hland_mod : ∀ (k : ℕ),
      (Nat.land (Nat.shiftRight w k) KernelDouble.mask36w) % 2 ^ (40 * 36) =
        (w / 2 ^ k) % 2 ^ (40 * 36) := fun k => by
    rw [land_mask36w, nat_sr_eq, Nat.shiftRight_eq_div_pow, Nat.mod_mod]
  refine takeExact_sound hc hp 36 base m x _ w
    (by rw [land_mask36w, Nat.mod_mod]) hok (fun l1 m1 x1 h1 => ?_)
  refine takeExact_sound hc hp 36 l1 m1 x1 _ (w / 2 ^ 1440)
    (hland_mod 1440) h1 (fun l2 m2 x2 h2 => ?_)
  rw [hstep 1440]
  refine takeExact_sound hc hp 36 l2 m2 x2 _ (w / 2 ^ 2880)
    (hland_mod 2880) h2 (fun l3 m3 x3 h3 => ?_)
  rw [hstep 2880]
  refine takeExact_sound hc hp 36 l3 m3 x3 _ (w / 2 ^ 4320)
    (hland_mod 4320) h3 (fun l4 m4 x4 h4 => ?_)
  rw [hstep 4320]
  refine takeExact_sound hc hp 36 l4 m4 x4 _ (w / 2 ^ 5760)
    (hland_mod 5760) h4 (fun l5 m5 x5 h5 => ?_)
  rw [hstep 5760]
  refine takeExact_sound hc hp 36 l5 m5 x5 _ (w / 2 ^ 7200)
    (hland_mod 7200) h5 (fun l6 m6 x6 h6 => ?_)
  rw [hstep 7200]
  cases l6 with
  | nil =>
    rw [nat_sr_eq, Nat.shiftRight_eq_div_pow] at h6
    exact ⟨by simp, by simpa using hcont m6 x6 h6⟩
  | cons _ _ => simp at h6

private lemma blockSlots_4096 {base : List ℕ} (hlt : ∀ o ∈ base, o < 2048) (start : ℕ) :
    blockSlots base start 4096 = base.map (start + ·) ++ base.map ((start + 2048) + ·) := by
  unfold blockSlots
  have hdiv : (4096 + period - 1) / period = 2 := by decide +kernel
  rw [hdiv]
  simp only [repeatOffsets, List.nil_append, period, Nat.zero_mul, Nat.zero_add, Nat.one_mul, List.map_id']
  have hf1 : base.filter (fun x => decide (x < 4096)) = base :=
    List.filter_eq_self.mpr (fun o ho => decide_eq_true (by have := hlt o ho; omega))
  have hf2 : (base.map (2048 + ·)).filter (fun x => decide (x < 4096)) = base.map (2048 + ·) :=
    List.filter_eq_self.mpr (fun u hu => by
      rcases List.mem_map.mp hu with ⟨o, ho, rfl⟩
      exact decide_eq_true (by have := hlt o ho; omega))
  rw [List.filter_append, hf1, hf2, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro o _; simp [Nat.add_assoc]

theorem checkJump_sound {M : PrimeSet} {base : List ℕ} {radix start len x endx w : ℕ}
    (h : checkJump M base radix start len x endx w = true) :
    scanSlots M radix (start + len) endx (blockSlots base start len) start x w = true := by
  unfold checkJump KernelDouble.checkJump at h
  cases hlen : Nat.beq len 4096
  · simp only [hlen] at h; rwa [← checkJumpSlow_eq]
  · simp only [hlen] at h
    cases hst : Nat.ble 4 start
    · simp only [hst] at h; rwa [← checkJumpSlow_eq]
    · simp only [hst] at h
      cases hrad : Nat.beq radix 1099511627776
      · simp only [hrad] at h; rwa [← checkJumpSlow_eq]
      · simp only [hrad] at h
        cases hcnt : Nat.beq M.count 32
        · simp only [hcnt] at h; rwa [← checkJumpSlow_eq]
        · simp only [hcnt] at h
          obtain rfl := Nat.eq_of_beq_eq_true hlen
          obtain rfl : radix = 2 ^ 40 := by
            have := Nat.eq_of_beq_eq_true hrad; omega
          have hst4 : 4 ≤ start := Nat.le_of_ble_eq_true hst
          have hcnt32 : M.count = 32 := Nat.eq_of_beq_eq_true hcnt
          obtain ⟨hbase_lt, hscan⟩ :=
            scanPeriod216_sound hcnt32 hst4 (stop := start + 4096) (endx := endx)
              (tailSlots := base.map ((start + 2048) + ·)) base start x w h
              (fun m1 x1 h1 => by
                have ⟨_, hs2⟩ :=
                  scanPeriod216_sound hcnt32 (by omega : 4 ≤ start + 2048)
                    (stop := start + 4096) (endx := endx) (tailSlots := [])
                    base m1 x1 (w / 2 ^ 8640) h1
                    (fun m2 x2 h2 => by
                      cases hm2 : Nat.ble m2 (Nat.add start 4096)
                      · simp [hm2] at h2
                      · simp only [hm2] at h2
                        have hle2 : m2 ≤ start + 4096 := Nat.le_of_ble_eq_true hm2
                        have heq2 : jump M.modulus (start + 4096 - m2) m2 x2 = endx := by
                          have := Nat.eq_of_beq_eq_true h2
                          rwa [jumpFast_eq] at this
                        simp [scanSlots, hle2, heq2])
                simpa using hs2)
          rwa [blockSlots_4096 hbase_lt]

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
  obtain ⟨he,hc⟩ := scanSlots_sound hM (checkJump_sound h)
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
