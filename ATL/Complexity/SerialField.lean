import ATL.Complexity.SerialDebt

/-! Traverse the atom bound from its most significant end. While bits
agree, no comparison flag other than the program counter is needed. -/
namespace ATL.Complexity.Serial
open Encoding BinaryCounter

def seek := Prog.loop (.atom fun _ c =>
  {write := c,flag := c.top.isSome,move := if c.top.isSome then .right else .stay})

variable {w r x y : Word} {B : Nat}

def point (r x y : Word) (j : Nat) : State := ⟨r,j,bank true x y⟩

theorem seek_run (j : Nat) (le : j ≤ x.length) (h : x.length ≤ B) :
    Run w B seek (point r x y j) (point r x y x.length) false [] := by
  induction m : (x.length - j) generalizing j with
  | zero => have e : j = x.length := by omega
            subst j; exact .done (plain h (by simp [point,bank]))
  | succ n ih =>
    have lt : j < x.length := by omega
    have ih := ih (j+1) lt (by omega)
    refine .more (v := []) ?_ ih
    have g := Run.atom (s := point r x y j) (w := w) (B := B)
      (r := fun _ c => {write := c,flag := c.top.isSome,move := if c.top.isSome then .right else .stay})
      (a := {write := bank true x y j,move := .right})
      (by simp [point,bank,List.getElem?_eq_getElem lt]) (show j+1 ≤ B by omega)
    simpa [advance,point,Transducer.move] using g

def left := Prog.atom fun _ c => {write := c,move := .left}

theorem left_run (j : Nat) (h : j ≤ B) :
    Run w B left (point r x y (j+1)) (point r x y j) true [] := by
  have g := Run.atom (s := point r x y (j+1)) (w := w) (B := B)
    (r := fun _ c => {write := c,move := .left}) rfl h
  simpa [left,advance,point,Transducer.move] using g

def emitWhen (d : Bool) (a : Option Bool) := if d then a else none
def out (d : Bool) (v : Word) := if d then v else []

def eat (d : Bool) := Prog.atom fun i c =>
  {write := c,take := true,flag := i.isSome,emit := emitWhen d i}

theorem eat_run (d : Bool) (a : Bool) {s : State} (h : s.head ≤ B)
    (e : s.rest = a :: r) :
    Run w B (eat d) s {s with rest := r} true (out d [a]) := by
  have g := Run.atom (s := s) (w := w) (B := B)
    (r := fun i c => {write := c,take := true,flag := i.isSome,emit := emitWhen d i})
    (a := {write := s.tape s.head,take := true,emit := emitWhen d (some a)})
    (by simp [e]) h
  cases d <;> simpa [eat,advance,Transducer.move,e,out,emitWhen] using g

def copyBody (d : Bool) := Prog.atom fun i c =>
  {write := c,take := !c.home,flag := !c.home,
   emit := if c.home then none else emitWhen d i,
   move := if c.home then .stay else .left}

def copyFrom (d : Bool) := seq (.loop (copyBody d)) (eat d)

theorem copy_run (d : Bool) (j : Nat) (h : j ≤ B) :
    Run w B (copyFrom d) (point r x y j) (base (r.drop (j+1)) x y)
      (decide (j < r.length)) (out d (r.take (j+1))) := by
  have walk : Run w B (.loop (copyBody d)) (point r x y j)
      (base (r.drop j) x y) false (out d (r.take j)) := by
    induction j generalizing r with
    | zero =>
      simp only [List.take_zero,List.drop_zero,show out d [] = [] by simp [out]]
      exact .done (plain (Nat.zero_le _) (by simp [point,atHome]))
    | succ j ih =>
      have g := Run.atom (s := point r x y (j+1)) (w := w) (B := B)
        (r := fun i c =>
          {write := c,take := !c.home,flag := !c.home,
           emit := if c.home then none else emitWhen d i, move := if c.home then .stay else .left})
        (a := {write := bank true x y (j+1),take := true,move := .left,emit := emitWhen d r.head?})
        (by simp [point,atHome]) (show j ≤ B by omega)
      have a : Run w B (copyBody d) (point r x y (j+1)) (point r.tail x y j)
          true (emitWhen d r.head?).toList := by
        simpa [point,advance,Transducer.move,copyBody] using g
      have z := Run.more a (ih (r := r.tail) (by omega))
      cases r <;> cases d <;> simpa [out,emitWhen] using z
  have g := Run.atom (s := base (r.drop j) x y) (w := w) (B := B)
    (r := fun i c => {write := c,take := true,flag := i.isSome,emit := emitWhen d i})
    rfl (Nat.zero_le _)
  have z := thenRun walk g
  have e : r.take (j+1) = r.take j ++ (r.drop j).head?.toList := by
    rw [List.head?_drop,List.take_add_one]
  rw [e]
  have someEq : r[j]?.isSome = decide (j < r.length) := by
    by_cases h : j < r.length
    · simp [h]
    · simp [h]
  cases d <;> simpa [copyFrom,eat,advance,Transducer.move,base,out,emitWhen,
    List.tail_drop,List.head?_drop,someEq] using z

end ATL.Complexity.Serial
