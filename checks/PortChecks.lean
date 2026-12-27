import ATL.Complexity.PortPrefix

namespace ATL.Complexity.StackPort.Tests
open ATSStack ATSOracleTape Transducer

-- At either marker the outward motion is clamped, even on empty input.
example : (Cursor.next ⟨true,[],[]⟩ .left) = ⟨true,[],[]⟩ := rfl
example : (Cursor.next ⟨true,[],[]⟩ .right) = ⟨false,[],[]⟩ := rfl
example : (Cursor.next ⟨false,[],[]⟩ .right) = ⟨false,[],[]⟩ := rfl
example : (Cursor.next ⟨false,[],[]⟩ .left) = ⟨true,[],[]⟩ := rfl
example : (Cursor.next ⟨false,[true,false],[]⟩ .left) = ⟨false,[false],[true]⟩ := rfl
example : (Cursor.next ⟨false,[],[false,true]⟩ .right) = ⟨false,[false],[true]⟩ := rfl

-- The first write is retained on a clamped move. The second leaves
-- an actual blank on the left. Moving back must cross that blank.
def probe : Transducer 4 1 where
  start := 0
  halt q := decide (q = 3)
  transition q i s :=
    if q = 0 then ⟨1,.left,.work 0,.left,some false⟩
    else if q = 1 ∧ s = .work 0 ∧ i = .left then ⟨2,.right,.blank,.right,none⟩
    else if q = 2 ∧ s = .blank ∧ i = .right then ⟨3,.right,.input true,.left,some true⟩
    else ⟨0,.stay,.blank,.stay,none⟩

example : probe.FirstHalt [] 3 := by
  refine ⟨rfl,?_⟩
  intro s lt
  have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases this with rfl|rfl|rfl <;> exact Bool.false_ne_true

example : probe.output [] 3 = [false,true] := rfl
def result := (program probe).runFrom (start probe []) 3
#guard result.stacks (.inr (.inr ())) == [true,false]
#guard (result.stacks (.inr (.inr ()))).reverse == [false,true]
#guard result.control == (3,false,.blank)
#guard result.stacks (.inr (.inl (true,none))) == [true]
#guard result.stacks (.inr (.inl (false,none))) == []

def stopped : Transducer 1 0 :=
  ⟨0,fun _ => true,fun _ _ _ => ⟨0,.right,.blank,.right,some true⟩⟩

example (w : List Bool) : stopped.FirstHalt w 0 := ⟨rfl,fun _ lt => by omega⟩
example (w : List Bool) : (program stopped).answer (start stopped w).control = some true ∧
    (start stopped w).stacks (.inr (.inr ())) = [] :=
  finish stopped (w:=w) (t:=0) ⟨rfl,fun _ lt => by omega⟩

end ATL.Complexity.StackPort.Tests
