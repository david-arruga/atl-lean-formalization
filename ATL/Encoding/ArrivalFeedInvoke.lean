import ATL.Encoding.ArrivalFeedMenus

/-! The row already has the labels and reversed menu. Enter after
the corresponding prefix of the verified twenty-stack machine. -/
namespace ATL.Encoding.Listed.Forward.Feed
open Slices MenuControl
variable {k p : Nat}

def invoke (a : Aux Word) (x : RowMachine.State) : State := ⟨.invoke x.pc,a,x.data⟩

theorem dispatch (a : Aux Word) (x : RowMachine.State) (t : Nat)
    (live : ∀ i, i < t → (RowMachine.run i x).pc ≠ .done) :
    run t (invoke a x) = invoke a (RowMachine.run t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have g : x.pc ≠ .done := live 0 (Nat.succ_pos _)
    have h : step (invoke a x) = invoke a (RowMachine.step x) := by
      simp only [step,invoke,rule,beq_iff_eq,g,if_false]
      rfl
    rw [run,h,RowMachine.run]
    exact ih _ (fun i l => live (i+1) (by omega))

def skip (r : Part k p) := (r.labels.toList.length+1) + ((input r.menus).length+1)

def prepared (u : Nat) (r : Part k p) (c o : Word) :=
  RowMachine.dup (input r.menus).reverse [] c (Stack.unary (indexWidth u))
    (push r.labels.toList o)

theorem shortcut (u : Nat) (r : Part k p) (c o : Word) :
    RowMachine.run (skip r) (RowMachine.start u r c o) = prepared u r c o := by
  rw [skip,RowMachine.start,RowMachine.add,RowMachine.labels,RowMachine.reverse,
    prepared,push,List.append_nil]

def rest (u b : Nat) (r : Part k p) := RowMachine.time u b r - skip r

theorem duration (u b : Nat) (r : Part k p) :
    skip r + rest u b r = RowMachine.time u b r := by
  unfold rest
  apply Nat.add_sub_of_le
  unfold skip RowMachine.time RowMachine.setup
  omega

theorem call (u b : Nat) (r : Part k p) (c o : Word) (a : Aux Word)
    (h : b+entries r.menus ≤ u) (rep : Ticket.Represents u b c) :
    run (rest u b r) (invoke a (prepared u r c o)) =
      invoke a (RowMachine.done (Ticket.finish (ActionBits.store r.menus) c)
        (Stack.unary (indexWidth u)) (RowMachine.result u b r o)) := by
  have t := duration u b r
  rw [dispatch,← shortcut,← RowMachine.add,t,RowMachine.complete _ _ _ _ _ h rep]
  intro i lt
  rw [← shortcut,← RowMachine.add,Ne,RowMachine.first _ _ _ _ _ h rep]
  omega

end ATL.Encoding.Listed.Forward.Feed
