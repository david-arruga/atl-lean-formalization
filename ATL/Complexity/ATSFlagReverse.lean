import ATL.Complexity.ATSFlagGrowth

/-! Each reversed stream is put in forward order by a pop/push
loop. One final command observes the empty source. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack
variable {s k j : Nat}

def turn : Program Bool Bool Bool where
  start := false
  input _ := none
  answer b := if b then some true else none
  instruction _ c :=
    match c false with
    | none => (true,fun _ => .stay)
    | some b => (false,fun i => if i then .push b else .pop)

def reverseState (b : Bool) (x y : Word) : State Bool Bool Bool :=
  ⟨b,fun i => if i then y else x⟩

theorem turnPath (x y : Word) :
    turn.Path (reverseState false x y) (x.length+1)
      (reverseState true [] (x.reverse ++ y)) := by
  induction x generalizing y with
  | nil =>
    apply Program.Path.step
    exact congrArg (State.mk true) (by funext i; cases i <;> rfl)
  | cons b x ih =>
    have u : turn.Path (reverseState false (b::x) y) 1
        (reverseState false x (b::y)) :=
      .step (congrArg (State.mk false) (by funext i; cases i <;> rfl))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (u.trans (ih (b::y))).mono (by simp only [List.length_cons]; omega)

def turnSource (b : Bool) : Option Unit := if b then none else some ()

theorem Generates.reverse {u : Word → Word} (h : Generates s k j (single u)) :
    Generates s k j (single fun w => (u w).reverse) := by
  apply h.pass turn turnSource true 1 1
  intro w
  have a : turn.enter turnSource (single u w) = reverseState false (u w) [] := by
    unfold Program.enter reverseState
    congr 1
    funext b
    cases b <;> rfl
  rw [a,Nat.one_mul,Nat.pow_one]
  exact ⟨_,turnPath (u w) [],rfl,List.append_nil _⟩

theorem reverse_iff (s k j : Nat) (u : Word → Word) :
    Generates s k j (single fun w => (u w).reverse) ↔ Generates s k j (single u) :=
  ⟨fun h => by simpa only [List.reverse_reverse] using h.reverse,fun h => h.reverse⟩

end ATL.Complexity.ATSRetained
