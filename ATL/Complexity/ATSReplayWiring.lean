import ATL.Complexity.ATSReplayPath

/-! Composition without free copying. Each input track of the second program
is empty or mirrors one track of the first program from the outset. Every
write to a source track simultaneously edits its fixed set of mirrors.
A successful exit can either finish or transfer control in one tick. -/
namespace ATL.Complexity.ATSStack.Program
variable {Q K R J A : Type} (P : Program Q K A) (D : Program R J A)
  (go : Q → Bool) (wire : J → Option K)

def route {B : Type} (wire : J → Option K) (empty : B) (s : K → B) : J → B :=
  fun j => ((wire j).map s).getD empty

def mirror {B : Type} (wire : J → Option K) (empty : B) (s : K → B) : K ⊕ J → B :=
  Sum.elim s (route wire empty s)

def before (R : Type) (wire : J → Option K) (x : State Q K A) : State (Q ⊕ R) (K ⊕ J) A :=
  ⟨.inl x.control,mirror wire [] x.stacks⟩

def after (Q : Type) (s : Stacks K A) (y : State R J A) : State (Q ⊕ R) (K ⊕ J) A :=
  ⟨.inr y.control,Sum.elim s y.stacks⟩

def enter (D : Program R J A) (wire : J → Option K) (s : Stacks K A) : State R J A :=
  ⟨D.start,route wire [] s⟩

def stopOrPass (go : Q → Bool) (q : Q) : Option Bool → Option Bool
  | none => none
  | some false => some false
  | some true => if go q then none else some true

def join (P : Program Q K A) (D : Program R J A) (go : Q → Bool)
    (wire : J → Option K) : Program (Q ⊕ R) (K ⊕ J) A where
  start := .inl P.start
  input := mirror wire none P.input
  answer := Sum.elim (fun q => stopOrPass go q (P.answer q)) D.answer
  instruction q c := match q with
    | .inl u =>
      match P.answer u with
      | none =>
        let e := P.instruction u (fun k => c (.inl k))
        (.inl e.1,mirror wire .stay e.2)
      | some _ => (.inr D.start,fun _ => .stay)
    | .inr u =>
      let e := D.instruction u (fun j => c (.inr j))
      (.inr e.1,Sum.elim (fun _ => .stay) e.2)

theorem join_initial (w : List Bool) :
    (P.join D go wire).initial w = before R wire (P.initial w) := by
  simp only [initial,join,before]
  congr 1
  funext k
  cases k with
  | inl => rfl
  | inr j =>
    simp only [mirror,route,Sum.elim_inr]
    cases wire j <;> rfl

theorem join_left (x : State Q K A) (h : P.answer x.control = none) :
    (P.join D go wire).tick (before R wire x) = before R wire (P.tick x) := by
  simp only [tick,join,before,Sum.elim_inl,h,stopOrPass]
  congr 1
  funext k
  cases k with
  | inl => rfl
  | inr j =>
    simp only [edit,mirror,route,Sum.elim_inr]
    cases wire j <;> rfl

theorem join_enter (x : State Q K A) (yes : P.answer x.control = some true)
    (ok : go x.control = true) :
    (P.join D go wire).tick (before R wire x) =
      after Q x.stacks (enter D wire x.stacks) := by
  simp only [tick,join,before,Sum.elim_inl,yes,stopOrPass,ok,if_true,after,enter]
  rfl

theorem join_right (s : Stacks K A) (y : State R J A) :
    (P.join D go wire).tick (after Q s y) = after Q s (D.tick y) := by
  simp only [tick,join,after,Sum.elim_inr]
  cases D.answer y.control with
  | some => rfl
  | none =>
    dsimp only
    congr 1
    funext k
    cases k <;> rfl

end ATL.Complexity.ATSStack.Program
