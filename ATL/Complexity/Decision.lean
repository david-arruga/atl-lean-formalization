import ATL.Complexity.Machine

/-! Total decision on all binary words. Resource bounds are uniform in the
input. Complementing a decider preserves its entire configuration trace. -/
namespace ATL.Complexity

abbrev Language := List Bool → Prop

def complement (L : Language) : Language := fun w => ¬ L w

namespace Machine
variable {n a : Nat} (M : Machine n a) {L : Language} {T U : Nat → Nat}

/-- Every word has a first halt within the budget, with the correct polarity. -/
def DecidesWithin (L : Language) (T : Nat → Nat) : Prop :=
  ∀ w, ∃ t ≤ T w.length, ∃ b, M.FirstHalt w t b ∧ (b = true ↔ L w)

theorem decidesWithin_iff (L : Language) (T : Nat → Nat) :
    M.DecidesWithin L T ↔
      ∀ w, ∃ b, M.observe w (T w.length) = some b ∧ (b = true ↔ L w) := by
  constructor
  · intro h w
    obtain ⟨t,le,b,halt,ok⟩ := h w
    exact ⟨b,M.persists halt.1 le,ok⟩
  · intro h w
    obtain ⟨b,obs,ok⟩ := h w
    obtain ⟨t,le,halt⟩ := (M.observe_iff ..).mp obs
    exact ⟨t,le,b,halt,ok⟩

theorem DecidesWithin.mono {M : Machine n a} (h : M.DecidesWithin L T)
    (le : ∀ i, T i ≤ U i) : M.DecidesWithin L U := by
  intro w
  obtain ⟨t,ht,rest⟩ := h w
  exact ⟨t,Nat.le_trans ht (le _),rest⟩

theorem DecidesWithin.accepts {M : Machine n a} (h : M.DecidesWithin L T)
    (w : List Bool) {t : Nat} (le : T w.length ≤ t) :
    M.observe w t = some true ↔ L w := by
  obtain ⟨b,obs,ok⟩ := (M.decidesWithin_iff ..).mp h w
  rw [M.persists obs le, Option.some.injEq, ok]

theorem DecidesWithin.rejects {M : Machine n a} (h : M.DecidesWithin L T)
    (w : List Bool) {t : Nat} (le : T w.length ≤ t) :
    M.observe w t = some false ↔ ¬ L w := by
  obtain ⟨b,obs,ok⟩ := (M.decidesWithin_iff ..).mp h w
  rw [M.persists obs le, Option.some.injEq, ← ok]
  cases b <;> decide

def flip (M : Machine n a) : Machine n a :=
  { M with answer := fun q => (M.answer q).map Bool.not }

theorem flip_tick (c : Config n a) : M.flip.tick c = M.tick c := by
  cases h : M.answer c.control <;> simp [tick, flip, h]

theorem flip_run (w : List Bool) (t : Nat) : M.flip.run w t = M.run w t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, run, flip_tick, ih]

theorem flip_observe (w : List Bool) (t : Nat) :
    M.flip.observe w t = (M.observe w t).map Bool.not := by
  unfold observe
  rw [flip_run]
  rfl

theorem flip_firstHalt (w : List Bool) (t : Nat) (b : Bool) :
    M.flip.FirstHalt w t (!b) ↔ M.FirstHalt w t b := by
  simp only [FirstHalt, flip_observe, Option.map_eq_none_iff]
  cases M.observe w t with
  | none => simp
  | some c => cases b <;> cases c <;> simp

theorem DecidesWithin.flip {M : Machine n a} (h : M.DecidesWithin L T) :
    M.flip.DecidesWithin (complement L) T := by
  intro w
  obtain ⟨t,le,b,halt,ok⟩ := h w
  refine ⟨t,le,!b,(M.flip_firstHalt ..).mpr halt,?_⟩
  unfold complement
  rw [← ok]
  cases b <;> decide

end Machine

/-- One finite machine and one budget serve every input length. -/
def DTime (T : Nat → Nat) (L : Language) : Prop :=
  ∃ n a, ∃ M : Machine n a, M.DecidesWithin L T

theorem DTime.complement_closed {T : Nat → Nat} {L : Language} (h : DTime T L) :
    DTime T (complement L) := by
  obtain ⟨n,a,M,hM⟩ := h
  exact ⟨n,a,M.flip,hM.flip⟩

/-- The shift permits nonzero overhead even at length zero. -/
def InP (L : Language) : Prop := ∃ k : Nat, DTime (fun n => (n + 2)^k) L

def InEXPTIME (L : Language) : Prop :=
  ∃ k : Nat, DTime (fun n => 2^((n + 2)^k)) L

theorem InP.complement_closed {L : Language} (h : InP L) : InP (complement L) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.complement_closed⟩

theorem InEXPTIME.complement_closed {L : Language} (h : InEXPTIME L) :
    InEXPTIME (complement L) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.complement_closed⟩

theorem DTime.mono {L : Language} {T U : Nat → Nat} (h : DTime T L)
    (le : ∀ i, T i ≤ U i) : DTime U L := by
  obtain ⟨n,a,M,hM⟩ := h
  exact ⟨n,a,M,hM.mono le⟩

/-- Absorb any fixed multiplicative constant into the exponent uniformly. -/
theorem absorb_coefficient (c k n : Nat) :
    c * (n + 2)^k ≤ (n + 2)^(c+k) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by omega) c)) (Nat.le_refl _)

theorem InP.of_bound {L : Language} {T : Nat → Nat} (h : DTime T L)
    (c k : Nat) (le : ∀ n, T n ≤ c * (n + 2)^k) : InP L :=
  ⟨c+k,h.mono fun n => Nat.le_trans (le n) (absorb_coefficient c k n)⟩

theorem InEXPTIME.of_bound {L : Language} {T : Nat → Nat} (h : DTime T L)
    (c k : Nat) (le : ∀ n, T n ≤ 2^(c * (n + 2)^k)) : InEXPTIME L :=
  ⟨c+k,h.mono fun n => Nat.le_trans (le n)
    (Nat.pow_le_pow_right (by decide) (absorb_coefficient c k n))⟩

theorem InP.inEXPTIME {L : Language} (h : InP L) : InEXPTIME L := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.mono fun _ => Nat.le_of_lt Nat.lt_two_pow_self⟩

end ATL.Complexity
