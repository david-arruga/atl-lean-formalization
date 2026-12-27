import ATL.Complexity.Transducer
import ATL.Complexity.ATSStack

/-! A marked input on two Boolean stacks. The right stack includes
the scanned bit. A control flag distinguishes the left marker from
the first bit (and from the right marker on empty input). -/
namespace ATL.Complexity.StackPort
open ATSStack Transducer

structure Cursor where
  mark : Bool
  prev : List Bool
  rest : List Bool

namespace Cursor
variable {w : List Bool} {i : Position w} {x : Cursor}

def Valid (w : List Bool) (i : Position w) (x : Cursor) : Prop :=
  w = x.prev.reverse ++ x.rest ∧
  (x.mark = true → x.prev = []) ∧
  i.val = if x.mark then 0 else x.prev.length + 1

def symbol (mark : Bool) (r : Option Bool) : InputSymbol :=
  if mark then .left else (r.map InputSymbol.bit).getD .right

theorem scanned (h : Valid w i x) : symbol x.mark x.rest.head? = Transducer.read w i := by
  obtain ⟨e,_,v⟩ := h
  unfold Transducer.read symbol
  rw [v]
  cases x.mark
  · have a : w[x.prev.length]? = x.rest.head? := by
      rw [e,List.getElem?_append_right (by simp)]
      simp
      cases x.rest <;> rfl
    simp [a]
    cases x.rest <;> rfl
  · rfl

def slide (mark : Bool) (l r : Option Bool) : Motion → Bool × Op Bool × Op Bool
  | .stay => (mark,.stay,.stay)
  | .left => match l with
    | none => (true,.stay,.stay)
    | some b => (false,.pop,.push b)
  | .right =>
    if mark then (false,.stay,.stay) else
      match r with
      | none => (false,.stay,.stay)
      | some b => (false,.push b,.pop)

def next (x : Cursor) (m : Motion) : Cursor :=
  let d := slide x.mark x.prev.head? x.rest.head? m
  ⟨d.1,d.2.1.act x.prev,d.2.2.act x.rest⟩

theorem advance (h : Valid w i x) (m : Motion) :
    Valid w (shift i m) (x.next m) := by
  obtain ⟨mark,l,r⟩ := x
  have len := congrArg List.length h.1
  simp only [List.length_append,List.length_reverse] at len
  cases mark <;> cases m <;> cases l <;> cases r <;>
    simp [Valid,next,slide,shift,Op.act] at h len ⊢ <;>
    simp_all <;> omega

end Cursor
end ATL.Complexity.StackPort
