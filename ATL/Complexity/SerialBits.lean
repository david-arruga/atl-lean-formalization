import ATL.Complexity.SerialCompiler

/-! The two tracks store the maximum atom index and the pending
operand count minus one, least significant bit first. -/
namespace ATL.Complexity.Serial
open Encoding BinaryCounter

def atHome (j : Nat) := decide (j = 0)
def bank (top : Bool) (x y : Word) (j : Nat) : Ink :=
  if top then ⟨atHome j,x[j]?,y[j]?⟩ else ⟨atHome j,y[j]?,x[j]?⟩

def col (a : Bool) (c : Ink) := if a then c.top else c.low
def setCol (a : Bool) (c : Ink) (b : Bool) : Ink :=
  if a then {c with top := some b} else {c with low := some b}

@[simp] theorem home (a : Bool) (x y : Word) (j : Nat) :
    (bank a x y j).home = atHome j := by cases a <;> rfl
@[simp] theorem get (a : Bool) (x y : Word) (j : Nat) :
    col a (bank a x y j) = x[j]? := by cases a <;> rfl

theorem flipBank (x y : Word) : bank false x y = bank true y x := rfl

theorem place (a : Bool) (x y z : Word) (b : Bool) (q : Word)
    (tail : q.tail = z) :
    put (bank a (x ++ q) y) x.length (setCol a (bank a (x ++ q) y x.length) b) =
      bank a (x ++ b :: z) y := by
  funext i
  have E : (if i = x.length then some b else (x ++ q)[i]?) = (x ++ b :: z)[i]? := by
    rcases Nat.lt_trichotomy i x.length with h|h|h
    · simp [Nat.ne_of_lt h,List.getElem?_append_left h]
    · subst i; simp
    · rw [if_neg (Nat.ne_of_gt h),List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega),← tail]
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i-x.length by omega)
      rw [e,Nat.add_comm]
      simp
  cases a <;> unfold put <;> split <;> rename_i h <;> simp [h] at E ⊢ <;>
    simp [bank,setCol,E]

def back := Prog.loop (.atom fun _ c =>
  {write := c,flag := !c.home,move := if c.home then .stay else .left})

variable {w r : Word} {B : Nat}

theorem back_run (a : Bool) (x y : Word) (j : Nat) (room : j ≤ B) :
    Run w B back ⟨r,j,bank a x y⟩ ⟨r,0,bank a x y⟩ false [] := by
  induction j with
  | zero =>
    apply Run.done
    exact plain room (by simp [atHome])
  | succ j ih =>
    apply Run.more (v := []) (t := ⟨r,j,bank a x y⟩)
    · have h := Run.atom (s := (⟨r,j+1,bank a x y⟩ : State)) (B := B) (w := w)
        (r := fun _ c => {write := c,flag := !c.home,move := if c.home then .stay else .left})
        (a := {write := bank a x y (j+1), flag := true, move := .left})
        (by simp [atHome]) (show j ≤ B by omega)
      simpa [advance,Transducer.move] using h
    · exact ih (by omega)

def grow (a : Bool) := Prog.loop (.atom fun _ c =>
  let b := col a c == some true
  {write := setCol a c (!b),flag := b,move := if b then .right else .stay})

def inc (a : Bool) := seq (grow a) (seq back (pass true))

def bump : Word → Word
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: bump t

theorem bump_eq (x : Word) : bump x = LengthRegister.next x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b
    · simp [bump,LengthRegister.next,digits,flag]
    · rw [bump,ih]
      simp [LengthRegister.next,digits,flag]
      split <;> rfl

theorem grow_run (a : Bool) (y x l : Word) (room : l.length+x.length ≤ B) :
    ∃ j ≤ B, Run w B (grow a) ⟨r,l.length,bank a (l ++ x) y⟩
      ⟨r,j,bank a (l ++ bump x) y⟩ false [] := by
  let f : Rule := fun _ c =>
    let b := col a c == some true
    {write := setCol a c (!b),flag := b,move := if b then .right else .stay}
  induction x generalizing l with
  | nil =>
    have h := Run.atom (r := f) (s := ⟨r,l.length,bank a (l ++ []) y⟩)
      (a := {write := setCol a (bank a (l ++ []) y l.length) true, flag := false})
      (w := w) (B := B) (by simp [f]) (show l.length ≤ B by omega)
    refine ⟨l.length,by omega,.done ?_⟩
    simpa only [f,Bool.false_eq_true,if_false,Option.toList,advance,Transducer.move,
        place a l y [] true [] rfl,bump] using h
  | cons b x ih =>
    cases b
    · have h := Run.atom (r := f) (s := ⟨r,l.length,bank a (l ++ false :: x) y⟩)
        (a := {write := setCol a (bank a (l ++ false :: x) y l.length) true, flag := false})
        (w := w) (B := B) (by simp [f]) (show l.length ≤ B by omega)
      refine ⟨l.length,by omega,.done ?_⟩
      simpa only [f,Bool.false_eq_true,if_false,Option.toList,advance,Transducer.move,
        place a l y x true (false :: x) rfl,bump] using h
    · have h := Run.atom (r := f) (s := ⟨r,l.length,bank a (l ++ true :: x) y⟩)
        (a := {write := setCol a (bank a (l ++ true :: x) y l.length) false, move := .right})
        (w := w) (B := B) (by simp [f]) (show l.length+1 ≤ B by simp at room; omega)
      obtain ⟨j,b,t⟩ := ih (l ++ [false]) (by simp at room ⊢; omega)
      simp only [List.append_assoc,List.length_append,List.length_cons,List.length_nil,
        List.cons_append,List.nil_append] at t
      refine ⟨j,b,.more (v := []) ?_ t⟩
      simpa only [f,Bool.false_eq_true,if_false,Option.toList,advance,Transducer.move,
        place a l y x false (true :: x) rfl] using h

theorem inc_run (a : Bool) (x y : Word) (room : x.length ≤ B) :
    Run w B (inc a) ⟨r,0,bank a x y⟩ ⟨r,0,bank a (bump x) y⟩ true [] := by
  obtain ⟨j,h,g⟩ := grow_run (w := w) (r := r) a y x [] (by simpa)
  exact thenRun g (thenRun (back_run _ _ _ j h) (skip (Nat.zero_le _) true))

end ATL.Complexity.Serial
