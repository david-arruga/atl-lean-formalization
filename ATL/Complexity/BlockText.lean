import ATL.Satisfiability.BlockInput
import ATL.Complexity.MarkerTimed

/-! Prefix layout for the full ATL block map. The frame is printed
once. Each occurrence then contributes a contiguous word. -/
namespace ATL.Complexity.BlockWriter
open Encoding ATL.Block ATL.Block.Input
open Marker (negBits orBits)
variable {k p : Nat}

def text (f : Tree k) := putTree f []
def copies (n : Nat) (u : Word) := (List.finRange n).flatMap (fun _ => u)
def x (v : Word) := [false,true,true] ++ v
def g (v : Word) := [true,false,false] ++ v
def u (v : Word) := [true,false,true] ++ v
def andLeft (v : Word) := negBits ++ orBits ++ negBits ++ v ++ negBits
def implies (v : Word) := orBits ++ negBits ++ v
def blank (k : Nat) := List.replicate k false
def atom := text (letter (k:=0))
def start (k : Nat) := andLeft atom ++ x (blank k) ++ atom
def tick (k : Nat) := andLeft (negBits ++ start k) ++ x (blank k)
def preamble (k d : Nat) := andLeft (andLeft (start k) ++ g (blank k) ++
  implies (start k) ++ x (blank k) ++ copies d (tick k) ++ start k)

theorem glue (f : Tree k) (v : Word) : putTree f v = text f ++ v := by
  simp only [text,← putTree_append,List.nil_append]

theorem disj (f h : Tree k) : text (.disj f h) = orBits ++ text f ++ text h := by
  change orBits ++ putTree f (text h) = _
  rw [glue,List.append_assoc]

theorem neg (f : Tree k) : text (.neg f) = negBits ++ text f := rfl

theorem conj (f h : Tree k) : text (both f h) = andLeft (text f) ++ text h := by
  simp only [both,neg,disj,andLeft,List.append_assoc]

theorem imp (f h : Tree k) : text (guard f h) = implies (text f) ++ text h := by
  simp only [Input.guard,neg,disj,implies,List.append_assoc]

theorem nextBits (c : Vector Bool k) (f : Tree k) :
    text (.next c f) = x c.toList ++ text f := by simp [text,putTree,x]

theorem alwaysBits (c : Vector Bool k) (f : Tree k) :
    text (.always c f) = g c.toList ++ text f := by simp [text,putTree,g]

theorem untilBits (c : Vector Bool k) (f h : Tree k) :
    text (.until c f h) = u c.toList ++ text f ++ text h := by
  change true :: false :: true :: (c.toList ++ putTree f (text h)) = _
  rw [glue]
  simp [u,List.append_assoc]

theorem repeated (c : Vector Bool k) (f : Tree k) (d : Nat) :
    text (steps c f d) = copies d (x c.toList) ++ text f := by
  induction d with
  | zero => simp [copies,steps]
  | succ d ih =>
    rw [steps,nextBits,ih]
    simp only [copies,List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.append_assoc]

theorem zeros (k : Nat) : (mask k).toList = blank k := by simp [mask,blank]

theorem headText : text (boundary (k:=k)) = start k := by
  rw [boundary,conj,nextBits,zeros,start,List.append_assoc]
  rfl

theorem checkText (d : Nat) : text (check (k:=k) d) = copies d (tick k) ++ start k := by
  induction d with
  | zero => simp [check,headText,copies]
  | succ d ih =>
    rw [check,conj,neg,headText,nextBits,zeros,ih]
    simp only [copies,tick,List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.append_assoc]

theorem layout (f : InputFormula k p) :
    text (out f) = preamble k (2*p+2) ++ text (Input.map f) := by
  rw [out,conj,root,conj,headText,alwaysBits,imp,headText,nextBits,zeros,checkText]
  simp only [preamble,List.append_assoc]

end ATL.Complexity.BlockWriter
