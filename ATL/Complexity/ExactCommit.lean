import ATL.Complexity.ExactColumn

/-! Resolve all temporary cells using the same Boolean result. -/
namespace ATL.Complexity.ExactCommit
open Encoding Instructions ExactControl ExactLayout
variable {k p : Nat}

theorem raw (b : Bool) (w : Word) :
    (TapeView.raw 21 w).map (commit b) = TapeView.raw 21 w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (List.cons (.input a)) ih

theorem resolve (h : Fin k → Bool) (xs : List (Fin k)) (i : Fin k) (ys : List (Fin k))
    (v : Fin k → Bool) :
    (sample h xs i ys v).map (commit (h i)) = field h (xs ++ [i]) ys v := by
  have a (b c d : Bool) : commit b (save c d) = save c d := by cases b <;> cases c <;> cases d <;> rfl
  have t (b c : Bool) : commit b (temp c) = save b c := by cases b <;> cases c <;> rfl
  have u (b c : Bool) : commit b (.input c) = .input c := rfl
  simp [sample,field,List.map_map,Function.comp_def,a,t,u]

theorem row (m n : Mask k) (os : List (Op k p)) (b : Bool)
    (h : ∀ v, (m v).map (commit b) = n v) :
    (line m os).map (commit b) = line n os := by
  have one (o : Op k p) : (token m o).map (commit b) = token n o := by
    cases o <;> simp only [token,List.map_cons,List.map_nil,h,raw] <;> rfl
  have all : (os.flatMap (token m)).map (commit b) = os.flatMap (token n) := by
    induction os with
    | nil => rfl
    | cons o os ih => rw [List.flatMap_cons,List.map_append,one,ih,List.flatMap_cons]
  simp only [line,rest,List.map_append,List.map_cons,h,raw,all]
  rfl

theorem clean (h : Fin k → Bool) (xs ys : List (Fin k)) (os : List (Op k p)) :
    .blank ∉ line (field h xs ys) os := by
  have a (b c : Bool) : save b c ≠ .blank := by cases b <;> cases c <;> decide
  have u (v : Fin k → Bool) : .blank ∉ field h xs ys v := by simp [field,a]
  have t (o : Op k p) : .blank ∉ token (field h xs ys) o := by
    cases o <;> simp [token,u,TapeView.raw,tag,BitTrack.pack]
  simp [line,rest,u,t,TapeView.raw]

end ATL.Complexity.ExactCommit
