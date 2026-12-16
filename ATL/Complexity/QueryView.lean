import ATL.Complexity.StripView

/-! A cell-local projection. Menu bits come from the original word, coalition
bits from the staged reversed mask and replies from the shifted output. -/
namespace ATL.Complexity.QueryView
open Encoding FieldCell FrameLayout MenuCarry MenuWindow WindowAddress ResponseShift
  DecisionLink TapeView

abbrev width := TrackProduct.size 864 3

def first (x : Big) (m : Symbol 3) : Symbol 3 :=
  if m = flag then
    match (FieldCell.read x).2 with
    | .input b => .input b
    | _ => .blank
  else m

def second (x : Big) (m : Symbol 3) : Symbol 3 :=
  if m = guardCell then guardCell else replyCell x

def project (z : Symbol width) : Symbol 72 :=
  let p := TrackProduct.read 864 3 z
  PairCell.pack false (first p.1 p.2) (second p.1 p.2)

variable (x : GameInput) (s : Fin x.states.val) (c : Vector Bool x.players.val)
  (r : RegionPass.Report x.states.val)
local notation "L" => base x s
local notation "A" => (WordAddress.start x s : Int)
local notation "W" => menu x s
local notation "H" => GameQuery.hits x s r
local notation "V" => streamOutput x s r

def marks (filled : Bool) := MenuWindow.layout L A c.toList.reverse filled

theorem candidate (j : Int) :
    first (V j) (marks x s c true j) =
      StripView.view (raw 3 W) c.toList.reverse (j-L) := by
  have a : A = L+(W).length+1 := by unfold WindowAddress.base; omega
  have len : (raw 3 W).length = (W).length := by simp [raw]
  rw [StripView.view,len,marks,MenuWindow.layout]
  by_cases g : j = L
  · rw [if_pos g,if_pos (by omega)]; rfl
  rw [if_neg g,if_neg (by omega : j-L ≠ 0)]
  by_cases t : j = A
  · rw [if_pos t,if_pos (by omega)]; rfl
  rw [if_neg t,if_neg (by omega : j-L ≠ ((W).length : Int)+1)]
  by_cases h : L < j ∧ j < A
  · rw [if_pos h,if_pos (by omega : 0 < j-L ∧ j-L ≤ (W).length)]
    let i := (j-L-1).toNat
    have lt : i < (W).length := by unfold i; omega
    have e := WindowAddress.data x s r i lt
    rw [show L+1+i = j by unfold i; omega] at e
    rw [if_pos rfl,first,if_pos rfl,e,raw,List.getElem?_map,List.getElem?_eq_getElem lt]; rfl
  rw [if_neg h,if_neg (by omega),show j-L-(W).length-2 = j-A-1 by omega]
  simp only [first,Machine.initialTape]
  split
  · rfl
  · cases c.toList.reverse[(j-A-1).toNat]? <;> rfl

theorem replies (j : Int) (ne : j ≠ A) :
    replyCell (V j) = Machine.initialTape H (j-A-1) := by
  have nt : (FieldCell.read (V j)).1.tag ≠ .first := by
    simp only [streamOutput,output,FieldCell.tape,unpack,stage,tag]
    rw [if_neg (show j ≠ (GameStream.row true x s).start from ne)]
    split <;> decide
  by_cases l : j < A
  · have e : (FieldCell.read (V j)).1.out = none := outside (GameStream.row true x s) H (HitField.source (encodeGame x) r) j (.inl l)
    simp [replyCell,nt,e,Machine.initialTape,show j-A-1 < 0 by omega]
  let i := (j-A-1).toNat
  have e : A+i+1 = j := by unfold i; omega
  rw [Machine.initialTape,if_neg (by omega)]
  by_cases h : i < (H).length
  · have p := stream_projected_bit x s r i h
    rw [e] at p
    rw [p,List.getElem?_eq_getElem h]
  · have u : A+(H).length+1 ≤ j := by omega
    have z : (FieldCell.read (V j)).1.out = none :=
      outside (GameStream.row true x s) H _ j (.inr u)
    rw [List.getElem?_eq_none (by omega : (H).length ≤ (j-A-1).toNat)]
    simp [replyCell,nt,z]

theorem response (j : Int) :
    second (V j) (marks x s c true j) =
      StripView.view (List.replicate (W).length .blank) H (j-L) := by
  have a : A = L+(W).length+1 := by unfold WindowAddress.base; omega
  rw [StripView.view,List.length_replicate,marks,MenuWindow.layout,second]
  by_cases g : j = L
  · rw [if_pos g,if_pos rfl,if_pos (by omega)]
  rw [if_neg g,if_neg (by omega : j-L ≠ 0)]
  by_cases t : j = A
  · rw [if_pos t,if_neg (by decide : stopCell ≠ guardCell),
      if_pos (by omega : j-L = ((W).length : Int)+1),t,stream_projected_stop]
  rw [if_neg t,if_neg (by omega : j-L ≠ ((W).length : Int)+1)]
  have notGuard (z : Int) : Machine.initialTape (a := 3) c.toList.reverse z ≠ guardCell := by
    unfold Machine.initialTape
    split
    · exact nofun
    · cases c.toList.reverse[z.toNat]? <;> exact nofun
  by_cases h : L < j ∧ j < A
  · rw [if_pos h,if_pos rfl,if_neg (by decide : flag ≠ guardCell),replies x s r j t,
      if_pos (by omega : 0 < j-L ∧ j-L ≤ (W).length)]
    simp [Machine.initialTape,show j-A-1 < 0 by omega,List.getElem?_replicate]
    split <;> rfl
  rw [if_neg h,if_neg (notGuard _),replies x s r j t,if_neg (by omega),
    show j-L-(W).length-2 = j-A-1 by omega]

def joined (filled : Bool) := TrackProduct.tape V (marks x s c filled)

theorem frame :
    (fun j => project (joined x s c r true j)) =
      (fun j => GameQuery.frame x s c r [] [] [] (j-L)) := by
  funext j
  simp only [project,joined,TrackProduct.tape,TrackProduct.unpack,GameQuery.frame,
    FrameLayout.input,PairCell.tape,MaskStencil.clear,StripView.eq]
  rw [candidate,response]
  rfl

end ATL.Complexity.QueryView
