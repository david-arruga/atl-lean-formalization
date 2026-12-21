import ATL.Encoding.ArrivalFeedBound

/-! The entry stack is the actual suffix after the four original
header fields. No delimiters, cuts or products are passed to the control. -/
namespace ATL.Encoding.Listed.Forward.Feed
open Slices Tags MenuControl Wire.Pull.Header Block

def headerSize (k p q : Nat) := k + 1 + (p + 1) + (q + 1) + indexWidth q

def boot (k p q u : Nat) (i : Word) :=
  boundary u i [] (field u (build q)) [] q p k (indexWidth q)

def start (x : GameInput) :=
  boot x.players.val x.atoms.val x.states.val (capacity (view x)).val
    ((encodeGame x).drop (headerSize x.players.val x.atoms.val x.states.val))

theorem suffix (x : GameInput) :
    (encodeGame x).drop (headerSize x.players.val x.atoms.val x.states.val) =
      (parts x).flatMap raw ++ putTree x.formula [] := by
  let a := positive.bits x.players ++ positive.bits x.atoms ++ positive.bits x.states ++
    (index x.states.val).bits x.start
  have g : a.length = headerSize x.players.val x.atoms.val x.states.val := by
    simp [a,headerSize,positive,putHeader_length,index,putIndex_length,Nat.add_assoc]
  have e : encodeGame x = a ++ ((parts x).flatMap raw ++ putTree x.formula []) := by
    simp only [encodeGame,a,List.append_assoc,seq_bits,parts,List.flatMap_map]
    rfl
  rw [e,← g,List.drop_left]

theorem fits (x : GameInput) : Fits (indexWidth x.states.val) (parts x) := by
  intro r h
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  exact tableBlock_length (x.rows s).menus (x.rows s).next

def target (x : GameInput) :=
  let u := (capacity (view x)).val
  let rs := parts x
  finalState u (putTree x.formula []) (push (rs.flatMap Part.dest) [])
    (RowMachine.register (field u (build x.states.val)) rs)
    (push (Tape.directory u (build x.states.val) rs).block.out.bits [])
    x.atoms.val x.players.val (indexWidth x.states.val)

theorem execution (x : GameInput) :
    run (time x) (start x) = target x ∧
    ∀ n, (run n (start x)).pc = .done ↔ time x ≤ n := by
  have g := first _ _ _ _ (putTree x.formula []) [] _ [] (fits x) (Nat.le_refl _)
    (Ticket.initial (Ticket.start x))
  rw [show (parts x).length = x.states.val by simp [parts]] at g
  rw [start,suffix]
  exact g

theorem final_value (x : GameInput) :
    Complexity.IndexOrder.value (target x).data.address = (capacity (view x)).val :=
  (address _ _ (parts x) _ (Nat.le_refl _) (Ticket.initial (Ticket.start x))).1

end ATL.Encoding.Listed.Forward.Feed
