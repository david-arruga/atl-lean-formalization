import ATL.Complexity.HeaderSequence
import ATL.Encoding.GameScan

/-! The three unary size fields of a pointed game. The count 3 is fixed.
All sizes are unbounded and are preserved in place on the tape. -/
namespace ATL.Complexity.GameHeaders
open Encoding Block DecisionLink DecisionSeq InputCursor

variable {a n : Nat} {w r : Word} {k p q : Positive}

def bits (k p q : Positive) (r : Word) :=
  positive.bits k ++ (positive.bits p ++ (positive.bits q ++ r))

def consumed (k p q : Positive) := k.val+1+(p.val+1)+(q.val+1)

theorem length (k p q : Positive) (r : Word) :
    (bits k p q r).length = consumed k p q + r.length := by
  simp only [bits,positive,consumed,List.length_append,putHeader_length,List.length_nil]
  omega

theorem read_bits (k p q : Positive) (r : Word) :
    HeaderSequence.read 3 (bits k p q r) = some r := by
  simp [bits,HeaderSequence.read,roundTrip]

theorem exact_read :
    HeaderSequence.read 3 w = some r ↔ ∃ k p q, w = bits k p q r := by
  constructor
  · simp only [HeaderSequence.read,bind,Option.bind_eq_some_iff,Option.some.injEq]
    rintro ⟨⟨k,u⟩,h,⟨p,v⟩,g,⟨q,t⟩,f,e⟩
    dsimp only at g f e
    rw [(positive.exactRead ..).mp h,(positive.exactRead ..).mp g,
      (positive.exactRead ..).mp f,e]
    exact ⟨k,p,q,rfl⟩
  · rintro ⟨k,p,q,rfl⟩
    exact read_bits ..

def suffixWord (x : GameInput) :=
  (index x.states.val).bits x.start ++
    (((rowBlock x.players.val x.atoms.val x.states.val).seq x.states.val).bits x.rows ++
      putTree x.formula [])

theorem on_game (x : GameInput) :
    HeaderSequence.read 3 (encodeGame x) = some (suffixWord x) :=
  read_bits x.players x.atoms x.states _

theorem rejects (bad : HeaderSequence.read 3 w = none) :
    GameScan.valid w = false ∧ decodeGame w = none ∧ modelCheck w = false := by
  have inv : decodeGame w = none := by
    apply (decodeGame_none_iff w).mpr
    rintro ⟨x,rfl⟩
    rw [on_game] at bad
    contradiction
  simp [GameScan.agrees,modelCheck,inv]

abbrev machine (a : Nat) := HeaderSequence.machine a 3

theorem advance (a : Nat) (k p q : Positive) (r : Word) :
    let s := Machine.initialTape (a := a) (bits k p q r)
    Call (machine a) 0 s (consumed k p q) true (consumed k p q) s ∧
      At s (consumed k p q) r := by
  obtain ⟨_,cursor,run⟩ := HeaderSequence.success (start a _) (read_bits k p q r)
  rw [length,Nat.add_sub_cancel,Int.zero_add] at cursor run
  exact ⟨run,cursor⟩

theorem linked (N : Machine n a) {u : Nat} {b : Bool} {j : Int} {t : Tape a}
    (tail : Call N (consumed k p q) (Machine.initialTape (bits k p q r)) u b j t) :
    let M := follow (machine a) N
    let d := consumed k p q + u
    M.FirstHalt (bits k p q r) d b ∧ (M.run (bits k p q r) d).head = j ∧
    (M.run (bits k p q r) d).tape = t :=
  initial (pass (advance a k p q r).1 tail)

theorem early (N : Machine n a) (bad : HeaderSequence.read 3 w = none) :
    let M := follow (machine a) N
    ∃ t, t ≤ w.length+1 ∧ M.FirstHalt w t false ∧ (M.run w t).head = (t-1 : Nat) ∧
      (M.run w t).tape = Machine.initialTape w ∧ modelCheck w = false := by
  obtain ⟨t,_,le,p⟩ := HeaderSequence.failure (start a _) bad
  obtain ⟨halt,head,tape⟩ := initial (fail N p)
  exact ⟨t,le,halt,by simpa using head,tape,(rejects bad).2.2⟩

end ATL.Complexity.GameHeaders
