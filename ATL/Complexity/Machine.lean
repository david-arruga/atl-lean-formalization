/-! Deterministic one-tape machines on binary words. The control determines
whether a configuration is final. A final configuration is fixed by a tick. -/
namespace ATL.Complexity

inductive Symbol (extra : Nat) where
  | blank
  | input (bit : Bool)
  | work (index : Fin extra)
  deriving DecidableEq

inductive Motion where
  | left
  | stay
  | right
  deriving DecidableEq

def Motion.offset : Motion → Int
  | .left => -1
  | .stay => 0
  | .right => 1

structure Instruction (states extra : Nat) where
  target : Fin states
  write : Symbol extra
  move : Motion

structure Config (states extra : Nat) where
  control : Fin states
  head : Int
  tape : Int → Symbol extra

structure Machine (states extra : Nat) where
  start : Fin states
  answer : Fin states → Option Bool
  transition : Fin states → Symbol extra → Instruction states extra

namespace Machine
variable {n a : Nat} (M : Machine n a)

def initialTape (w : List Bool) (i : Int) : Symbol a :=
  if i < 0 then .blank else
    match w[i.toNat]? with
    | none => .blank
    | some b => .input b

def initial (w : List Bool) : Config n a := ⟨M.start, 0, initialTape w⟩

theorem initialTape_get (w : List Bool) (i : Nat) (h : i < w.length) :
    initialTape (a := a) w i = .input w[i] := by
  simp [initialTape, List.getElem?_eq_getElem h]

theorem initialTape_blank (w : List Bool) (i : Int) (h : i < 0 ∨ w.length ≤ i) :
    initialTape (a := a) w i = .blank := by
  unfold initialTape
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]

def tick (c : Config n a) : Config n a :=
  match M.answer c.control with
  | some _ => c
  | none =>
    let cmd := M.transition c.control (c.tape c.head)
    ⟨cmd.target, c.head + cmd.move.offset,
      fun i => if i = c.head then cmd.write else c.tape i⟩

def run (w : List Bool) : Nat → Config n a
  | 0 => M.initial w
  | t+1 => M.tick (run w t)

/-- Observation after exactly t ticks. Only a halted control yields a bit. -/
def observe (w : List Bool) (t : Nat) := M.answer (M.run w t).control

theorem tick_halted (c : Config n a) {b : Bool} (h : M.answer c.control = some b) :
    M.tick c = c := by simp [tick, h]

theorem tick_tape (c : Config n a) (i : Int) (h : i ≠ c.head) :
    (M.tick c).tape i = c.tape i := by
  unfold tick
  split <;> simp [h]

theorem head_bound (w : List Bool) (t : Nat) :
    -(t : Int) ≤ (M.run w t).head ∧ (M.run w t).head ≤ t := by
  induction t with
  | zero => simp [run, initial]
  | succ t ih =>
    rw [run]
    unfold tick
    split
    · omega
    · dsimp
      cases (M.transition (M.run w t).control ((M.run w t).tape (M.run w t).head)).move <;>
        simp only [Motion.offset] <;> omega

/-- Only cells visited before time t could have been written. -/
theorem tape_outside (w : List Bool) (t : Nat) (i : Int)
    (h : i ≤ -(t : Int) ∨ (t : Int) ≤ i) :
    (M.run w t).tape i = initialTape w i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have := M.head_bound w t
    rw [run, tick_tape _ _ _ (by omega)]
    exact ih (by omega)

theorem run_frozen {w : List Bool} {t u : Nat} {b : Bool}
    (h : M.observe w t = some b) (le : t ≤ u) : M.run w u = M.run w t := by
  induction le with
  | refl => rfl
  | step _ ih => rw [run, ih, M.tick_halted _ h]

theorem persists {w : List Bool} {t u : Nat} {b : Bool}
    (h : M.observe w t = some b) (le : t ≤ u) : M.observe w u = some b := by
  unfold observe
  rw [M.run_frozen h le]
  exact h

theorem unique_answer {w : List Bool} {t u : Nat} {b c : Bool}
    (h : M.observe w t = some b) (g : M.observe w u = some c) : b = c := by
  rcases Nat.le_total t u with le | le
  · exact Option.some.inj ((M.persists h le).symm.trans g)
  · exact Option.some.inj (h.symm.trans (M.persists g le))

def FirstHalt (w : List Bool) (t : Nat) (b : Bool) : Prop :=
  M.observe w t = some b ∧ ∀ s < t, M.observe w s = none

@[simp] theorem firstHalt_zero (w : List Bool) (b : Bool) :
    M.FirstHalt w 0 b ↔ M.answer M.start = some b := by
  simp [FirstHalt, observe, run, initial]

theorem firstHalt_unique {w : List Bool} {t u : Nat} {b c : Bool}
    (h : M.FirstHalt w t b) (g : M.FirstHalt w u c) : t = u ∧ b = c := by
  refine ⟨?_, M.unique_answer h.1 g.1⟩
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun lt => by have := h.2 u lt; rw [g.1] at this; contradiction
  · exact Nat.le_of_not_gt fun lt => by have := g.2 t lt; rw [h.1] at this; contradiction

theorem observe_iff (w : List Bool) (t : Nat) (b : Bool) :
    M.observe w t = some b ↔ ∃ s ≤ t, M.FirstHalt w s b := by
  refine ⟨?_, fun ⟨_,le,h⟩ => M.persists h.1 le⟩
  induction t with
  | zero => exact fun h => ⟨0, Nat.le_refl _, h, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ t ih =>
    intro h
    cases e : M.observe w t with
    | some c =>
      have eq := M.unique_answer e h
      subst c
      obtain ⟨s,le,hs⟩ := ih e
      exact ⟨s,Nat.le.step le,hs⟩
    | none =>
      refine ⟨_,Nat.le_refl _,h,?_⟩
      intro s lt
      cases g : M.observe w s with
      | none => rfl
      | some c =>
        have := M.persists g (Nat.le_of_lt_succ lt)
        rw [e] at this
        contradiction

end Machine
end ATL.Complexity
