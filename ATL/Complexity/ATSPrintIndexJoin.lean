import ATL.Complexity.ATSPrintIndexFields

/-! Composition of stack writers sharing one output. The first
routine's output track is wired to the second routine's output.
Changing control takes a single transition, independent of the
accumulated word and any suffix present on entry. -/
namespace ATL.Complexity.ATSPrintIndex.Join
open Encoding ATSStack Frame

variable {C D A B : Type} [DecidableEq A] [DecidableEq B]

def set (a : A) (s : Stacks A Bool) (t : Word) : Stacks A Bool := fun k =>
  if k = a then t else s k

def Push (P : Program C A Bool) (a : A) (s : Stacks A Bool) (w : Word) (n : Nat) :=
  ∀ t, ∃ q, P.answer q = some true ∧
    P.Path ⟨P.start,set a s t⟩ n ⟨q,set a s (w ++ t)⟩

theorem set_load (R : Ports A) (s : Stacks A Bool) (w t : Word) :
    set R.dst (R.load s w []) t = R.load s w t := by
  funext k
  by_cases e : k = R.dst
  · subst k
    simp [set,Ports.load,Ne.symm R.ne]
  · simp [set,Ports.load,e]

theorem of_writes {P : Program C A Bool} {R : Ports A} {s : Stacks A Bool}
    {w out : Word} {n : Nat} (h : Writes P R s w out n) :
    Push P R.dst (R.load s w []) out n := by
  intro t
  rw [set_load,set_load]
  exact h t

variable (P : Program C A Bool) (T : Program D B Bool) (a : A) (b : B)

def view (col : Column (A ⊕ B) Bool) : Column A Bool :=
  fun i => if i = a then col (.inr b) else col (.inl i)

def edits (f : Edits A Bool) : Edits (A ⊕ B) Bool
  | .inl i => if i = a then .stay else f i
  | .inr j => if j = b then f a else .stay

def command (q : C ⊕ D) (t : Column (A ⊕ B) Bool) : (C ⊕ D) × Edits (A ⊕ B) Bool :=
  match q with
  | .inl p =>
    match P.answer p with
    | none =>
      let r := P.instruction p (view a b t)
      (.inl r.1,edits a b r.2)
    | some _ => (.inr T.start,fun _ => .stay)
  | .inr p =>
    let r := T.instruction p (fun k => t (.inr k))
    (.inr r.1,Sum.elim (fun _ => .stay) r.2)

def chain : Program (C ⊕ D) (A ⊕ B) Bool where
  start := .inl P.start
  answer := fun
    | .inl p => if P.answer p == some false then some false else none
    | .inr p => T.answer p
  instruction := command P T a b
  input := fun _ => none

def banks (s : Stacks A Bool) (v : Stacks B Bool) : Stacks (A ⊕ B) Bool :=
  Sum.elim (set a s []) v

def left (v : Stacks B Bool) (x : State C A Bool) : State (C ⊕ D) (A ⊕ B) Bool :=
  ⟨.inl x.control,banks a x.stacks (set b v (x.stacks a))⟩

def right (s : Stacks A Bool) (y : State D B Bool) : State (C ⊕ D) (A ⊕ B) Bool :=
  ⟨.inr y.control,banks a s y.stacks⟩

theorem connect (v : Stacks B Bool) (s : Stacks A Bool) :
    view a b (tops (banks a s (set b v (s a)))) = tops s := by
  funext k
  by_cases e : k = a <;> simp [e,view,tops,banks,set]

theorem left_step (v : Stacks B Bool) (x : State C A Bool) (live : P.answer x.control = none) :
    (chain P T a b).tick (left a b v x) = left a b v (P.tick x) := by
  dsimp only [chain,Program.tick,left,command]
  rw [live]
  dsimp only
  rw [connect]
  apply congrArg (State.mk _)
  funext k
  cases k with
  | inl i => by_cases h : i = a <;> simp [edit,banks,set,edits,h,Op.act]
  | inr j => by_cases h : j = b <;> simp [edit,banks,set,edits,h,Op.act]

theorem right_step (s : Stacks A Bool) (y : State D B Bool) :
    (chain P T a b).tick (right a s y) = right a s (T.tick y) := by
  dsimp only [chain,Program.tick,right,command]
  cases T.answer y.control with
  | some => rfl
  | none =>
    apply congrArg (State.mk _)
    funext k
    cases k <;> rfl

theorem banks_left (s : Stacks A Bool) (v : Stacks B Bool) (q : C) (t : Word) :
    left (D := D) a b v ⟨q,set a s t⟩ =
      ⟨.inl q,set (.inr b) (banks a s v) t⟩ := by
  apply congrArg (State.mk _)
  funext k
  cases k <;> simp [banks,set]; split <;> simp_all

theorem banks_right (s : Stacks A Bool) (v : Stacks B Bool) (q : D) (t : Word) :
    right (C := C) a s ⟨q,set b v t⟩ =
      ⟨.inr q,set (.inr b) (banks a s v) t⟩ := by
  apply congrArg (State.mk _)
  funext k
  cases k <;> simp [banks,set]

end ATL.Complexity.ATSPrintIndex.Join
