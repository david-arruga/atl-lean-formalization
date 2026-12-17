import ATL.Complexity.SATDigitClock

/-! Advance the unary player argument by moving its final separator
one cell to the right. Rewind over the same dense prefix. -/
namespace ATL.Complexity.SATGuardIndex
open SATProfileStrip SATProfileRepeat SATProfileAppend SATSizeTrack DecisionLink DecisionSeq
open TickPath TapeView

def move : Machine 4 1 where
  start := 0
  answer q := if q == 3 then some true else none
  transition q z := match q.val with
    | 0 => ⟨1,z,.left⟩
    | 1 => ⟨2,.input false,.right⟩
    | _ => ⟨3,sep,.right⟩

def inc := follow (SATDigitPointer.scan .right) (follow move (SATDigitPointer.scan .left))
def reset := follow SATProfileErase.machine
  (follow (SATProfileAppend.machine sep) (SATProfileAppend.machine sep))

theorem form (a : Nat) : arg a 0 = ready (segment a ++ [sep]) := by
  have e : segment a ++ [sep] = body a (code a 1 0) := by
    rw [zero]; simp [segment,body,field,bits]
  rw [e,arg,frame,List.reverse_nil,List.nil_append,← List.cons_append,pad]; rfl

theorem seek (a : Nat) :
    Call (SATDigitPointer.scan .right) 0 (arg a 0) (a+4) true (a+3 : Nat) (arg a 0) := by
  rw [form]
  have p := SATDigitPointer.seek (segment a ++ [sep])
    (by simp [segment,bits,sep,List.mem_replicate])
  rw [show (segment a ++ [sep]).length = a+2 by simp [segment,bits]] at p
  exact p

theorem back (a : Nat) :
    Call (SATDigitPointer.scan .left) (a+3 : Nat) (arg a 0) (a+4) true 0 (arg a 0) := by
  rw [form]
  have p := SATDigitPointer.back (segment a ++ [sep])
    (by simp [segment,bits,sep,List.mem_replicate])
  rw [show (segment a ++ [sep]).length = a+2 by simp [segment,bits]] at p
  exact p

theorem step (a : Nat) :
    Call move (a+3 : Nat) (arg a 0) 3 true (a+4 : Nat) (arg (a+1) 0) := by
  let l := ((.blank : Symbol 1) :: segment a).reverse
  have p := TapeView.left l [] (M := move) (z := sep) (x := .blank) (y := .blank)
    (p := 0) (q := 1) rfl rfl
  have q := TapeView.right l [.blank] (M := move) (x := sep) (y := .input false)
    (p := 1) (q := 2) rfl rfl
  have r := TapeView.right (.input false :: l) [] (M := move) (x := .blank) (y := sep)
    (p := 2) (q := 3) rfl rfl
  have path := join (join p q) r
  have len : l.length = a+2 := by simp [l,segment,bits]
  simp only [TapeView.view,List.length_cons,len,List.reverse_cons,List.append_assoc,
    List.singleton_append,List.append_nil] at path
  have eq : l.reverse = .blank :: segment a := List.reverse_reverse _
  rw [eq,show (Symbol.blank :: segment a) ++ [sep,.blank] = ((Symbol.blank :: segment a) ++ [sep]) ++ [.blank] by simp, pad] at path
  rw [form,form,ready,ready,show segment (a+1) = segment a ++ [.input false] by
    simp only [segment,bits,List.replicate_succ',List.cons_append],List.append_assoc]
  exact ⟨3,path,rfl⟩

theorem advance (a : Nat) :
    Call inc 0 (arg a 0) (a+4+(3+(a+1+4))) true 0 (arg (a+1) 0) :=
  pass (seek a) (pass (step a) (back (a+1)))

theorem clear (a : Nat) :
    Call reset 0 (arg a 0) (2*(1*(a+1))+5+(3+5)) true 0 (arg 0 0) :=
  pass (SATProfileErase.call a 1 0) (pass SATSizeTrack.begin_call (SATSizeTrack.finish 0))

end ATL.Complexity.SATGuardIndex
