import ATL.Complexity.QueryCleanup
import ATL.Complexity.CounterCriterion

/-! Read the coalition from the strategic instruction in the canonical
word. Two pins identify its extent. No mask bits are supplied separately. -/
namespace ATL.Complexity.MaskSite
open Encoding Instructions DecisionLink CounterCriterion RegionPass QueryTransport
  WindowAddress MaskCopy

variable (x : GameInput) (s : Fin x.states.val) (i : Nat)
  (c : Vector Bool x.players.val) (r : Report x.states.val)
local notation "W" => encodeGame x
local notation "K" => x.players.val
local notation "A" => (WordAddress.start x s : Int)

def Here := i ∈ ProgramIndex.startsAt x ∧ ∃ w, (W).drop (i+3) = c.toList ++ w

theorem strategic (h : Site x i (.next c) ∨ Site x i (.always c) ∨ Site x i (.until c)) :
    Here x i c := by
  rcases h with ⟨m,w,e⟩ | ⟨m,w,e⟩ | ⟨m,w,e⟩ <;>
    exact ⟨m,w,by rw [← List.drop_drop,e]; rfl⟩

theorem bounds (h : Here x i c) :
    A < (i : Int)+2 ∧ i+3+K ≤ (W).length := by
  have g := WindowAddress.before x s
  have l := ((OpPositions.ordered (ProgramIndex.data x).length (code x.formula)).2 i h.1).1
  obtain ⟨w,e⟩ := h.2
  have a := congrArg List.length e
  simp only [List.length_drop,List.length_append,Vector.length_toList] at a
  have := x.players.property
  omega

def setup (h : Here x i c) : MaskShuttle.Setup where
  stop := A
  guardPos := base x s
  fence := (i : Int)+2
  gap := by unfold base; omega
  sep := (bounds x s i c h).1
  data := ResponseShift.streamOutput x s r

theorem bits (h : Here x i c) : Matches (setup x s i c r h) c.toList := by
  intro n lt
  obtain ⟨w,e⟩ := h.2
  have u := (bounds x s i c h).2
  have l := lt
  rw [Vector.length_toList] at l
  have g : (W)[i+3+n]? = some c.toList[n] := by
    rw [← List.getElem?_drop,e,List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
  simp only [setup,ResponseShift.stream_data,HitField.source,if_neg (by omega :
    (i : Int)+2+n+1 < 0 → False),Machine.initialTape,
    show ((i : Int)+2+n+1).toNat = i+3+n by omega,g,getElem!_pos c.toList n lt]

theorem budget (h : Here x i c) :
    cost (setup x s i c r h) c.toList.length ≤ 5*((W).length+2)^2 := by
  let d := setup x s i c r h
  have a := bounds x s i c h
  have b : span d + K ≤ (W).length := by
    simp only [span,d,setup]
    omega
  have m := Nat.mul_le_mul (show K ≤ (W).length by omega)
    (show roundCost d K ≤ 2*(W).length+3 by unfold roundCost; omega)
  change cost d _ ≤ _
  rw [cost,Vector.length_toList,Nat.pow_two]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_left_comm (W).length 2] at m ⊢
  omega

end ATL.Complexity.MaskSite
