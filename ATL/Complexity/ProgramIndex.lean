import ATL.Complexity.IndexPass
import ATL.Complexity.QueryHandoff

/-! Initial-input indexing theorem for the evaluator. This pass is
promised a canonical word. It can follow the all-word validator. -/
namespace ATL.Complexity.ProgramIndex
open Encoding Block Instructions DecisionLink DecisionSeq BitTrack OpPositions

abbrev machine := follow (AlphabetLift.extend 12 GameData.machine) IndexPass.machine

def gap (x : GameInput) := positive.bits x.states ++
  ((index x.states.val).bits x.start ++
    ((rowBlock x.players.val x.atoms.val x.states.val).seq x.states.val).bits x.rows)

def data (x : GameInput) := QueryReader.lead x.players x.atoms (gap x)
def payload (x : GameInput) := putTree x.formula []
def result (x : GameInput) := IndexPass.output x.players x.atoms (data x) x.formula
def startsAt (x : GameInput) := starts (data x).length (code x.formula)

theorem split (x : GameInput) : encodeGame x = data x ++ payload x := by
  simp [encodeGame,data,QueryReader.lead,gap,payload]

theorem budget (n : Nat) : 66*(n+5)^6 + IndexPass.cost n ≤ 112*(n+5)^6 := by
  have high : (n+2)*IndexLoop.step (n+2) ≤ 41*(n+5)^5 := by
    have cap : IndexLoop.step (n+2) ≤ 41*(n+5)^4 := by
      have h := TreeReader.step_bound (n+2)
      rw [show n+2+3 = n+5 by omega] at h
      have : 0 < (n+5)^4 := Nat.pow_pos (by omega)
      unfold IndexLoop.step; omega
    rw [Nat.pow_succ (n+5) 4,← Nat.mul_assoc,Nat.mul_comm (n+2)]
    exact Nat.mul_le_mul cap (by omega)
  have a : (n+5)^1 ≤ (n+5)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have b : (n+5)^5 ≤ (n+5)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [Nat.pow_one] at a
  unfold IndexPass.cost
  omega

theorem call (x : GameInput) :
    let w := encodeGame x
    ∃ t ≤ 112*(w.length+5)^6, Call machine 0 (Machine.initialTape w) t true w.length (result x) := by
  have a := GameData.reads (encodeGame x)
  rw [QueryHandoff.encoded] at a
  obtain ⟨_,_,t,le,p⟩ := a
  have y := AlphabetLift.call 12 p
  rw [AlphabetLift.initial] at y
  have pos : (encodeGame x).length-(putTree x.formula []).length = (data x).length := by
    rw [split,List.length_append]; exact Nat.add_sub_cancel ..
  rw [pos] at y
  obtain ⟨u,l,z⟩ := IndexPass.enter x.players x.atoms (gap x) x.formula
  rw [← show encodeGame x = QueryReader.lead x.players x.atoms (gap x) ++
      putTree x.formula [] from split x] at l z
  exact ⟨_,Nat.le_trans (Nat.add_le_add le l) (budget _),pass y z⟩

theorem loaded (x : GameInput) :
    (startsAt x).reverse.map (fun i =>
      (Instructions.read x.players.val x.atoms.val ((encodeGame x).drop i)).map Prod.fst) =
      (code x.formula).reverse.map some ∧
    load x.players.val x.atoms.val (payload x) = some (code x.formula).reverse := by
  refine ⟨?_,load_tree _⟩
  have h := OpPositions.decode (data x) (code x.formula)
  rw [show bits (code x.formula) = payload x from same_bits ..,← split] at h
  rw [startsAt,List.map_reverse,h,List.map_reverse]

end ATL.Complexity.ProgramIndex
