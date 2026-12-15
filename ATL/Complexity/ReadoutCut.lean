import ATL.Complexity.ReadoutPrefix

/-! Put a right stop after the initial index, then recover the
beginning of that index by rereading the three headers. -/
namespace ATL.Complexity.ReadoutCut
open Encoding RegionTape ProgramIndex DecisionLink DecisionSeq ReadoutPrefix TickPath

def machine (y : Symbol 21) : Machine 3 21 where
  start := 0
  answer p := if p == 2 then some true else none
  transition p x :=
    if p == 0 then ⟨1,y,.left⟩
    else if x = .blank then ⟨2,x,.stay⟩ else ⟨1,x,.left⟩

theorem rewind (y : Symbol 21) (s : Tape 21) (j : Nat) (ys : Strip)
    (base : StackTravel.clear s) (nz : ∀ i : Int, -3 < i → i < j → s i ≠ .blank) :
    Call (machine y) j (store s ys) (j+4) true (-3) (store (write s j y) ys) := by
  let v := store (write s j y) ys
  have a := CellSweep.changeCell (M := machine y) (p := 0) (q := 1) (m := .left)
    (s := store s ys) (i := j) (y := y) rfl rfl rfl
  rw [ReturnMark.commute,show (j : Int)+Motion.left.offset = -3+((j+2 : Nat) : Int) by
    simp [Motion.offset]; omega] at a
  have z := CellSweep.left (M := machine y) (p := 1) (s := v) (-3) (j+2) rfl (by
    intro k l u
    have ne := nz k l (by omega)
    rw [show v k = s k by
      unfold v; rw [keep _ _ _ (by omega),RegionTape.write,if_neg (by omega)]]
    simp [machine,ne])
  have e : v (-3) = .blank := by
    unfold v; rw [keep _ _ _ (by omega),RegionTape.write,if_neg (by omega),base _ (by omega)]
  have c := InputCursor.unchanged (M := machine y) (p := 1) (q := 2) (m := .stay) rfl e rfl
  rw [show j+4 = 1+(j+2)+1 by omega]
  exact ⟨_,join (join a z) c,rfl⟩

variable (x : GameInput) (ys : Strip)
def cut := write (result x) (limit x) .blank

theorem applyCut :
    Call (machine .blank) (limit x) (store (result x) ys) (limit x+4) true (-3)
      (store (cut x) ys) := by
  have := cap x
  exact rewind _ _ _ _ (StackTravel.indexed x) (fun i l u => (ReturnMark.safe x i l (by omega)).1)

theorem dataAt (m : Nat) (l : m < limit x) :
    result x m = .input ((word x)[m]'(by rw [(lengths x).2]; exact l)) := by
  apply AtomSite.ordinary
  · intro h
    have := ((OpPositions.ordered (data x).length (Instructions.code x.formula)).2 m h).1
    have := cap x
    omega
  · obtain ⟨w,e⟩ := front x
    have len : m < (word x).length := by rw [(lengths x).2]; exact l
    rw [ProgramIndex.split,e,List.append_assoc,List.getElem?_append_left len,
      List.getElem?_eq_getElem len]

theorem atStart : InputCursor.At (store (cut x) ys) 0 (word x) := by
  intro m l
  rw [Int.zero_add,keep _ _ _ (by omega),cut,RegionTape.write]
  rw [(lengths x).2] at l
  rcases Nat.lt_or_eq_of_le l with lt | eq
  · rw [if_neg (by omega),dataAt x m lt,List.getElem?_eq_getElem (by rw [(lengths x).2]; omega)]
  · rw [if_pos (by omega),List.getElem?_eq_none (by rw [(lengths x).2]; omega)]

abbrev advance := follow FirstAtom.toZero (GameHeaders.machine 21)

theorem headers :
    Call advance (-3) (store (cut x) ys) (3+pos x) true (pos x) (store (cut x) ys) := by
  have a := atStart x ys
  rw [show word x = GameHeaders.bits x.players x.atoms x.states (putIndex x.start []) by
    simp [word,headBits,GameHeaders.bits]] at a
  obtain ⟨_,_,p⟩ := HeaderSequence.success a (GameHeaders.read_bits ..)
  rw [GameHeaders.length,Nat.add_sub_cancel,Int.zero_add] at p
  exact pass (FirstAtom.cross _) p

end ATL.Complexity.ReadoutCut
