import ATL.Complexity.SATWindow

/-! A fixed three-bit test and a displacement by one constructor tag. -/
namespace ATL.Complexity.SATLiteral
open Encoding SATPins SATTracks SATRoute DecisionLink DecisionSeq SATSite SATVirtual SATWindow SATIntervals

def one (b : Option Bool) : Machine 3 21 where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ z := ⟨if b.isNone || (BitTrack.read z).2 == .input (b.getD false)
    then 1 else 2,z,.right⟩

variable (x : FormulaInput) (p : Pins)
local notation "s" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)

theorem read (i : Nat) (h : i < B) (b : Option Bool) :
    Call (one b) i s 1 (b.isNone || (encodeFormula x)[i] == b.getD false) (↑(i+1 : Nat)) s := by
  rw [Int.natCast_add,Int.natCast_one]
  cases b <;> cases v : (encodeFormula x)[i] <;> try rename_i z; cases z
  all_goals
    first
    | exact ⟨1,InputCursor.unchanged (m := .right) rfl rfl
        (by simp [one,SATMarks.unchanged,Machine.initialTape_get _ i h,v] <;> rfl),rfl⟩
    | exact ⟨2,InputCursor.unchanged (m := .right) rfl rfl
        (by simp [one,SATMarks.unchanged,Machine.initialTape_get _ i h,v] <;> rfl),rfl⟩

def skip := onData (follow (one none) (follow (one none) (one none)))
def offset (A : Program) := seq A skip

def literal : Word → Program
  | [] => ⟨_,DecisionSeq.stop width true⟩
  | b :: bs => seq (onData (one (some b))) (literal bs)

theorem check (w : Word) (i : Nat) (h : i+w.length ≤ B) :
    ∃ t ≤ w.length, ∃ l : Nat, l ≤ B ∧ Call (literal w).2 i (box p empty s) t
      (((encodeFormula x).drop i).take w.length == w) l (box p empty s) := by
  induction w generalizing i with
  | nil => exact ⟨0,by simp,i,by simpa using h,stopped _ _ true⟩
  | cons b w ih =>
    rw [List.length_cons] at h ⊢
    have lt : i < B := by omega
    rw [List.drop_eq_getElem_cons lt,List.take_succ_cons,List.cons_beq_cons,literal]
    have a := onData_call x p empty (read x i lt (some b))
    simp only [Option.isNone,Option.getD,Bool.false_or] at a
    cases e : ((encodeFormula x)[i] == b) <;> rw [e] at a
    · exact ⟨1,by omega,i+1,lt,fail _ a⟩
    obtain ⟨_,le,l,hl,path⟩ := ih (i+1) (by omega)
    rw [Bool.true_and]
    exact ⟨_,by omega,l,hl,pass a path⟩

variable {x p} {A : Program} {i c : Nat} {f : InputFormula x.players x.atoms}

theorem shift (a : Hits x p A i c) (u : At x i f) : Hits x p (offset A) (i+3) (c+3) := by
  have le := Nat.le_trans u.bounds.1 u.bounds.2
  refine ⟨le,?_⟩
  intro q j hj
  obtain ⟨_,ht,path⟩ := a.2 q j hj
  have move := pass (read x i (by omega) none) (pass (read x (i+1) (by omega) none)
    (read x (i+2) (by omega) none))
  exact ⟨_,Nat.add_le_add_right ht 3,pass path (onData_call x p q move)⟩

theorem tag (a : Hits x p A i c) (u : At x i f) (w : Word) (len : w.length = 3) :
    Tests x p (seq A (literal w)) ((payload f).take 3 == w) (c+3) := by
  intro j hj
  obtain ⟨_,ht,path⟩ := a.2 empty j hj
  obtain ⟨_,le,l,hl,v⟩ := check x p w i (by rw [len]; exact Nat.le_trans u.bounds.1 u.bounds.2)
  rw [len] at le v
  have lo : 3 ≤ SATIntervals.stop x.players x.atoms (encodeFormula x) i - i :=
    Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact u.bounds.1)
  rw [← u.word,source,slice,List.take_take,Nat.min_eq_left lo]
  exact ⟨_,Nat.add_le_add ht le,l,hl,pass path v⟩

end ATL.Complexity.SATLiteral
