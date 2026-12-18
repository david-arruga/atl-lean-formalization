import ATL.Complexity.ExactControl

/-! Indexed input cells and the invariant between successive passes.
Each field consists of settled positions followed by unprocessed bits. -/
namespace ATL.Complexity.ExactLayout
open Encoding Instructions ExactControl
variable {k p : Nat}

def field (h : Fin k → Bool) (xs ys : List (Fin k)) (v : Fin k → Bool) : Strip21 :=
  xs.map (fun i => save (h i) (v i)) ++ ys.map (fun i => .input (v i))

def sample (h : Fin k → Bool) (xs : List (Fin k)) (i : Fin k) (ys : List (Fin k))
    (v : Fin k → Bool) : Strip21 :=
  xs.map (fun j => save (h j) (v j)) ++ temp (v i) :: ys.map (fun j => .input (v j))

abbrev Mask (k : Nat) := (Fin k → Bool) → Strip21
def values (v : Vector Bool k) (i : Fin k) := v[i.val]

def token (m : Mask k) : Op k p → Strip21
  | .atom a => tag false :: .input false :: .input false :: TapeView.raw 21 (putIndex a [])
  | .neg => [tag false,.input false,.input true]
  | .disj => [tag false,.input true,.input false]
  | .next v => tag false :: .input true :: .input true :: m (values v)
  | .always v => tag true :: .input false :: .input false :: m (values v)
  | .until v => tag true :: .input false :: .input true :: m (values v)

def rest (m : Mask k) (ops : List (Op k p)) : Strip21 :=
  TapeView.raw 21 (putHeader p []) ++ ops.flatMap (token m)

def line (m : Mask k) (ops : List (Op k p)) : Strip21 :=
  m (fun _ => true) ++ .input false :: rest m ops

def aux : Strip21 := [.input true,.input false]

theorem original (h : Fin k → Bool) (v : Fin k → Bool) :
    field h [] (List.finRange k) v = TapeView.raw 21 (List.ofFn v) := by
  simp [field,TapeView.raw]
  apply List.ext_getElem <;> simp

theorem vector (h : Fin k → Bool) (v : Vector Bool k) :
    field h [] (List.finRange k) (values v) = TapeView.raw 21 v.toList := by
  rw [original]
  congr 1
  apply List.ext_getElem <;> simp [values]

theorem header (h : Fin k → Bool) :
    field h [] (List.finRange k) (fun _ => true) ++ [.input false] =
      TapeView.raw 21 (putHeader k []) := by
  have e (n : Nat) : putHeader n [] = List.replicate n true ++ [false] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [putHeader,ih,List.replicate_succ,List.cons_append]
  simp [e,field,TapeView.raw]
  apply List.ext_getElem <;> simp

end ATL.Complexity.ExactLayout
