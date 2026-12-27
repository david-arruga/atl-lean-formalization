import ATL.Complexity.ATSFlagOps

/-! Selection sees only the top bit of the selector. The two
alternatives have already been computed and paid for. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSStack
namespace Switch

inductive K | test | yes | no | out
instance : Listing K where
  data := [.test,.yes,.no,.out]
  mem i := by cases i <;> simp

def table : Program Bool K Bool where
  start := false
  input _ := none
  answer q := if q then some true else none
  instruction _ c :=
    match (if c .test == some true then c .yes else c .no) with
    | none => (true,fun _ => .stay)
    | some b => (false,fun | .test => .stay | .out => .push b | _ => .pop)

def pos (q b : Bool) (x y r : Word) : State Bool K Bool :=
  ⟨q,fun | .test => [b] | .yes => x | .no => y | .out => r⟩

def start (q b : Bool) (u v r : Word) :=
  pos q b (if b then u else v) (if b then v else u) r

theorem path (b : Bool) (u v r : Word) : ∃ t,
    table.Path (start false b u v r) (u.length+1) (start true b [] t (u.reverse ++ r)) := by
  induction u generalizing v r with
  | nil =>
    refine ⟨v,.step ?_⟩
    cases b <;> exact congrArg (State.mk true) (by funext i; cases i <;> rfl)
  | cons a u ih =>
    have step : table.Path (start false b (a::u) v r) 1
        (start false b u v.tail (a::r)) := by
      apply Program.Path.step
      cases b <;> exact congrArg (State.mk false) (by funext i; cases i <;> rfl)
    obtain ⟨t,p⟩ := ih v.tail (a::r)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ⟨t,(step.trans p).mono (by omega)⟩

def wire : K → Option (Unit ⊕ Unit ⊕ Unit)
  | .test => some (.inl ())
  | .yes => some (.inr (.inl ()))
  | .no => some (.inr (.inr ()))
  | .out => none

theorem choose (b : Bool) (u v : Word) (l : Nat) (a : u.length ≤ l) (d : v.length ≤ l) :
    ∃ y, table.Path (table.enter wire (Sum.elim (fun _ : Unit => [b])
      (Sum.elim (fun _ : Unit => u.reverse) (fun _ : Unit => v.reverse)))) (l+1) y ∧
      table.answer y.control = some true ∧ y.stacks .out = (if b then u else v) := by
  have eq : table.enter wire (Sum.elim (fun _ : Unit => [b])
      (Sum.elim (fun _ : Unit => u.reverse) (fun _ : Unit => v.reverse))) =
      start false b (if b then u.reverse else v.reverse) (if b then v.reverse else u.reverse) [] := by
    unfold Program.enter start pos
    congr 1
    funext i
    cases b <;> cases i <;> rfl
  rw [eq]
  obtain ⟨t,p⟩ := path b (if b then u.reverse else v.reverse)
    (if b then v.reverse else u.reverse) []
  refine ⟨_,p.mono ?_,rfl,?_⟩
  · cases b <;> simp [a,d]
  · cases b <;> simp [start,pos]

end Switch

variable {X : Type} {C : Context X} {b : X → Bool} {u v : X → Word}

theorem branch (c : Bit C b) (a : Emit C u) (d : Emit C v) :
    Emit C (fun x => if b x then u x else v x) := by
  apply (c.pair ((reverse a).pair (reverse d))).pass Switch.table Switch.wire .out 1 1
  intro x l fit
  rw [Nat.one_mul,Nat.pow_one]
  apply Switch.choose
  · have e : (u x).reverse.length ≤ l := fit (.inr (.inl ()))
    rwa [List.length_reverse] at e
  · have e : (v x).reverse.length ≤ l := fit (.inr (.inr ()))
    rwa [List.length_reverse] at e

end ATL.Complexity.ATSRetained.Family
