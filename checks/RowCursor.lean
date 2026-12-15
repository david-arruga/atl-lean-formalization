import ATL.Complexity.RowHandoff

/-! A diagnostic for the continuation interface. On encoded games promised
to query atom zero at state zero, the first row bit gives the answer.
This machine does not check the promise or validate the row suffix. -/
namespace RowCursor
open ATL ATL.Encoding ATL.Complexity DecisionLink DecisionSeq GamePrefix

def firstBit : Machine 3 3 where
  start := 0
  answer p := if p == 0 then none else some (p == 1)
  transition _ y := ⟨if y == .input true then 1 else 2,y,.stay⟩

theorem read {t : Tape 3} {i : Int} {w : Word} {b : Bool} (h : InputCursor.At t i (b :: w)) :
    Call firstBit i t 1 b i t := by
  cases b
  · have e := InputCursor.head h
    exact ⟨2,by simpa [Motion.offset] using
      InputCursor.unchanged (M := firstBit) (p := firstBit.start) (q := 2) (m := .stay) rfl e rfl,rfl⟩
  · have e := InputCursor.head h
    exact ⟨1,by simpa [Motion.offset] using
      InputCursor.unchanged (M := firstBit) (p := firstBit.start) (q := 1) (m := .stay) rfl e rfl,rfl⟩

theorem first_label (x : GameInput) (s : Fin x.states.val) (a : Fin x.atoms.val)
    (hs : s.val = 0) (ha : a.val = 0) :
    ∃ r, RowHandoff.rowsAndFormula x = (x.rows s).labels[a.val] :: r := by
  rw [RowHandoff.rowsAndFormula,Block.seq_bits]
  obtain ⟨l,u,e,h⟩ : ∃ l u, List.finRange x.states.val = l ++ s :: u ∧ l.length = s.val := by
    have lt : s.val < (List.finRange x.states.val).length := by simp
    have e := (List.take_append_drop s.val (List.finRange x.states.val)).symm
    rw [List.drop_eq_getElem_cons lt,List.getElem_finRange] at e
    exact ⟨_,_,e,by simp⟩
  have nil : l = [] := List.eq_nil_of_length_eq_zero (h.trans hs)
  rw [nil,List.nil_append] at e
  rw [e,List.flatMap_cons]
  have lt : a.val < (x.rows s).labels.toList.length := by simp
  have eq := List.drop_eq_getElem_cons lt
  rw [Vector.getElem_toList] at eq
  have d : (x.rows s).labels.toList.drop a.val = (x.rows s).labels.toList := by rw [ha]; rfl
  rw [d] at eq
  simp only [rowBlock,GameRow.bits]
  rw [eq]
  simp only [List.cons_append]
  exact ⟨_,rfl⟩

abbrev linked := follow GamePrefix.machine firstBit

theorem promised (x : GameInput) (a : Fin x.atoms.val)
    (hs : x.start.val = 0) (ha : a.val = 0) (hf : x.formula = .atom a) :
    let w := encodeGame x
    ∃ t ≤ 16*(w.length+2)^2+1, linked.FirstHalt w t (modelCheck w) ∧
      (linked.run w t).tape = Machine.initialTape w := by
  have value : modelCheck (encodeGame x) = (x.rows x.start).labels[a.val] := by
    apply Bool.eq_iff_iff.mpr
    rw [modelCheck_encode,hf]
    rfl
  obtain ⟨r,er⟩ := first_label x x.start a hs ha
  have eq : encodeGame x = word x.players x.atoms x.states x.start
      ((x.rows x.start).labels[a.val] :: r) := by
    rw [← er]
    unfold encodeGame word GameHeaders.bits RowHandoff.rowsAndFormula
    simp only [Block.index,← putIndex_append,List.nil_append]
  obtain ⟨t,le,call⟩ := success x.players x.atoms x.states x.start
    ((x.rows x.start).labels[a.val] :: r)
  rw [← eq] at call le
  let front := word x.players x.atoms x.states x.start []
  have split : encodeGame x = front ++ (x.rows x.start).labels[a.val] :: r := by
    rw [eq]
    simp [front,word,GameHeaders.bits,← putIndex_append]
  have cursor := InputCursor.start 3 (encodeGame x)
  conv at cursor => rhs; rw [split]
  have next := InputCursor.skip front cursor
  have size : front.length = cut x.players x.atoms x.states := by simp [front,word_length]
  rw [size,Int.zero_add] at next
  obtain ⟨halt,_,tape⟩ := initial (pass call (read next))
  dsimp only
  rw [value]
  exact ⟨t+1,Nat.succ_le_succ (Nat.le_trans le (RowHandoff.quadratic _)),halt,tape⟩

#print axioms promised
end RowCursor
