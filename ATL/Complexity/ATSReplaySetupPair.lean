import ATL.Complexity.ATSReplayPath

/-! Synchronous product of two finite stack programs on a shared
input. Their tracks are disjoint. A finished component is frozen
while the other continues. No comparison of running times takes
place in the finite control. -/
namespace ATL.Complexity.ATSStack.Program
variable {Q K R J A : Type} (P : Program Q K A) (D : Program R J A)

def liveCmd (q : Q) (c : Column K A) : Q × Edits K A :=
  match P.answer q with
  | none => P.instruction q c
  | some _ => (q,fun _ => .stay)

def together : Program (Q × R) (K ⊕ J) A where
  start := (P.start,D.start)
  answer q := match P.answer q.1,D.answer q.2 with
    | some a,some b => some (a && b)
    | _,_ => none
  instruction q c :=
    let x := P.liveCmd q.1 fun k => c (.inl k)
    let y := D.liveCmd q.2 fun j => c (.inr j)
    ((x.1,y.1),Sum.elim x.2 y.2)
  input := Sum.elim P.input D.input

def paired (x : State Q K A) (y : State R J A) : State (Q × R) (K ⊕ J) A :=
  ⟨(x.control,y.control),Sum.elim x.stacks y.stacks⟩

theorem together_initial (w : List Bool) :
    (P.together D).initial w = paired (P.initial w) (D.initial w) := by
  simp only [initial,together,paired]
  congr 1
  funext k
  cases k <;> rfl

theorem together_tick (x : State Q K A) (y : State R J A) :
    (P.together D).tick (paired x y) = paired (P.tick x) (D.tick y) := by
  cases hp : P.answer x.control <;> cases hd : D.answer y.control <;>
    simp only [tick,paired,together,liveCmd,hp,hd]
  all_goals
    congr 1
    funext k
    cases k <;> rfl

theorem together_run (w : List Bool) (t : Nat) :
    (P.together D).run w t = paired (P.run w t) (D.run w t) := by
  induction t with
  | zero => exact together_initial _ _ _
  | succ t ih => rw [run,run,run,ih,together_tick]

theorem past_stop {w : List Bool} {i t : Nat} {b : Bool}
    (h : P.answer (P.run w i).control = some b) (le : i ≤ t) :
    P.run w t = P.run w i := by
  induction le with
  | refl => rfl
  | step _ ih => rw [run,ih,tick,h]

end ATL.Complexity.ATSStack.Program
