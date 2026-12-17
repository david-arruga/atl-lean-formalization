import ATL.Complexity.SATRootSlot

/-! Inspect the first occupied mask chunk, even when the intervening
header and other cells have zero capacity. Restore the entire tape. -/
namespace ATL.Complexity.SATRootProbe
open Encoding SATCanvas SATTableCounter SATChoices SATTypeBits DecisionLink TickPath

def chunk (z : Symbol space) :=
  let p := TrackProduct.read 16 SATStamp.size z
  SATChunk.unpack (room p.2) p.1

def probe : Machine 4 space where
  start := 0
  answer q := if q.val < 2 then none else some (q == 2)
  transition q z :=
    if q == 0 then ⟨1,z,.right⟩
    else match chunk z with
      | [] => ⟨1,z,.right⟩
      | b :: _ => ⟨if b then 3 else 2,z,.stay⟩

def machine := BooleanLink.machine (fun b _ => b) probe SATLocalSweep.back

theorem seek (s : Base) (a : Ink) (i : Int) (n : Nat) (b : Bool) (ws : Word)
    (e : SATCanvas.readMask s a i n = b :: ws) :
    ∃ t ≤ n, ∃ l : Int, i ≤ l ∧ l < i+n ∧
      Path probe ⟨1,i,board s a⟩ t ⟨if b then 3 else 2,l,board s a⟩ := by
  induction n generalizing i with
  | zero => simp [SATCanvas.readMask] at e
  | succ n ih =>
    rw [SATCanvas.readMask] at e
    have eq : chunk (board s a i) = SATChunk.unpack (room (s i)) (a i) := by
      simp only [chunk,board,TrackProduct.tape,TrackProduct.unpack]
    cases h : SATChunk.unpack (room (s i)) (a i) with
    | nil =>
      rw [h,List.nil_append] at e
      obtain ⟨_,le,l,lo,hi,p⟩ := ih (i+1) e
      have step : Path probe ⟨1,i,board s a⟩ 1 ⟨1,i+1,board s a⟩ :=
        InputCursor.unchanged (m := .right) rfl rfl (by simp [probe,eq,h])
      exact ⟨_,by omega,l,by omega,by omega,join step p⟩
    | cons c cs =>
      rw [h,List.cons_append] at e
      have hit := (List.cons.inj e).1
      subst c
      refine ⟨1,by omega,i,by omega,by omega,?_⟩
      simpa only [Motion.offset,Int.add_zero] using
        InputCursor.unchanged (s := board s a) (i := i) (M := probe) (p := 1) (q := if b then 3 else 2) (m := .stay) rfl rfl (by simp [probe,eq,h])

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)

theorem call (w : Word) (a : Ink) (len : w.length = dim x) :
    ∃ t ≤ 2*B+7, Call machine (-3) (frame x w a) t (!(w.headD false)) (-3) (frame x w a) := by
  have pos : 0 < dim x := by
    obtain ⟨ys,e,_⟩ := SATRootSlot.first x.tree
    rw [dim,(SATRetain.size x).1,e]; simp
  cases w with
  | nil => simp at len; omega
  | cons b ws =>
    let a' := SATMembership.ink x (b :: ws) a
    have eq : SATCanvas.readMask (SATReadRows.output x) a' (-2) (B+2) = b :: ws :=
      SATCanvas.recover _ _ _ _ _ (by rw [SATSpan.capacity]; exact len)
    obtain ⟨_,ht,l,lo,hi,p⟩ := seek _ _ _ _ _ _ eq
    have first : Path probe ⟨0,-3,frame x (b :: ws) a⟩ 1 ⟨1,-2,frame x (b :: ws) a⟩ :=
      InputCursor.unchanged (m := .right) rfl rfl rfl
    have q := join first p
    have found : Call probe (-3) (frame x (b :: ws) a) _ (!b) l (frame x (b :: ws) a) :=
      ⟨_,q,by cases b <;> rfl⟩
    have r := SATLocalSweep.restore x a' l (by omega) (by omega)
    rw [SATLocalRead.home,SATQueryTape.clean] at r
    exact ⟨_,by omega,BooleanLink.call (fun y _ => y) found r⟩

end ATL.Complexity.SATRootProbe
