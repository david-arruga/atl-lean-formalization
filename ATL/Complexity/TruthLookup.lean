import ATL.Complexity.StartRegister

/-! Read any singleton report at the designated state. The traversal
crosses the stack separator and the negative blank without stopping. -/
namespace ATL.Complexity.TruthLookup
open Encoding RegionPass RegionTape DecisionLink StartRegister LabelShuttle AtomSite

variable (x : GameInput) (r : Report x.states.val)

def top := origin (cells [r])
def tape := store (base x) (cells [r])

theorem originEq : top x r = -4-(x.states.val : Int) := by
  simp [top,origin,cells,TapeView.raw]; omega

theorem bit (i : Fin x.states.val) : tape x r (top x r+i.val) = .input (atS r i) := by
  let w := TapeView.raw 21 r.bits.toList
  have l : i.val < w.length := by simp [w,TapeView.raw]
  have e : w = w.take i.val ++ .input (atS r i) :: w.drop (i.val+1) := by
    have e := List.take_append_drop i.val w
    rw [List.drop_eq_getElem_cons l,show w[i.val] = .input (atS r i) by
      simp [w,TapeView.raw,atS]] at e
    exact e.symm
  let u := w.drop (i.val+1) ++ [sep]
  have a : cells [r] = w.take i.val ++ .input (atS r i) :: u := by
    change w ++ [sep] = _
    conv => lhs; rw [e,List.append_assoc,List.cons_append]
  have b : top x r+i.val = origin (.input (atS r i) :: u) := by
    rw [top,a]
    simp [origin,List.length_take,Nat.min_eq_left (Nat.le_of_lt l)]; omega
  rw [tape,a,b]
  exact StripCursor.point ..

theorem separator : tape x r (-4) = sep :=
  StripCursor.point (base x) (TapeView.raw 21 r.bits.toList) [] sep

theorem labels (j : Int) (l : top x r ≤ j) (u : j ≤ top x r+x.start.val) :
    ∃ b, tape x r j = .input b := by
  let i : Fin x.states.val := ⟨(j-top x r).toNat,by omega⟩
  have e := bit x r i
  rw [show top x r+(i.val : Int) = j by unfold i; dsimp; omega] at e
  exact ⟨_,e⟩

theorem clear : gap (tape x r) (top x r) (left x) := by
  intro i l u
  by_cases a : i < -4
  · have := originEq x r
    let j : Fin x.states.val := ⟨(i-top x r).toNat,by omega⟩
    have e := bit x r j
    rw [show top x r+(j.val : Int) = i by unfold j; dsimp; omega] at e
    rw [e,free]; cases atS r j <;> decide
  by_cases b : i = -4
  · rw [b,separator,free]; decide
  have cap := ReadoutPrefix.cap x
  have := room x
  rw [tape,keep _ _ _ (by omega),base,RegionTape.write,if_neg (by omega),ReadoutCut.cut,
    RegionTape.write,if_neg (by omega)]
  by_cases c : i = -3
  · rw [c,StackTravel.indexed _ _ (by omega),free]; decide
  exact RowLookup.freeData x i (by omega) (by omega)

def time := LabelLookup.ticks (top x r) (left x) (codeword x.start).length x.start.val

theorem call :
    Call LabelControl.machine (top x r) (tape x r) (time x r) true
      (top x r+x.start.val) (tape x r) := by
  have := originEq x r
  exact LabelLookup.call _ _ _ _ _ (number x.start) (by omega) (clear x r)
    (beginAt x _) (StartRegister.endAt x _) (labels x r) (digits x _)

end ATL.Complexity.TruthLookup
