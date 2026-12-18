import ATL.Complexity.ExactSweep

/-! The rightward scan computes the disjunction for a single player
and marks its bit in every strategic field, including zero bits. -/
namespace ATL.Complexity.ExactColumn
open ExactControl ExactLayout ExactSweep ExactCode Encoding Instructions
variable {k p : Nat} (h : Fin k → Bool) (xs : List (Fin k)) (i : Fin k) (ys : List (Fin k))

theorem mask (v : Fin k → Bool) (b : Bool) :
    Go (scan b 5) (field h xs (i :: ys) v) (sample h xs i ys v) (scan (b || v i) 0) := by
  apply append
  · apply skip
    · cases b <;> rfl
    · intro a; cases b <;> cases hj : h a <;> cases vj : v a <;> rfl
  · have t := rawGo (b || v i) (ys.map v)
    simp only [TapeView.raw,List.map_map,Function.comp_def] at t
    apply cons _ _ t <;> cases b <;> rfl

theorem op (o : Op k p) (b : Bool) :
    Go (scan b 0) (token (field h xs (i :: ys)) o)
      (token (sample h xs i ys) o) (scan (b || uses i o) 0) := by
  cases o with
  | atom a =>
    simp only [token,uses,Bool.or_false]
    refine cons (q := scan b 1) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    refine cons (q := scan b 0) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    refine cons (q := scan b 0) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    exact rawGo b (putIndex a [])
  | neg =>
    simp only [token,uses,Bool.or_false]
    refine cons (q := scan b 1) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    refine cons (q := scan b 0) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    refine cons (q := scan b 0) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    exact nil _
  | disj =>
    simp only [token,uses,Bool.or_false]
    refine cons (q := scan b 1) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    refine cons (q := scan b 2) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    refine cons (q := scan b 0) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    exact nil _
  | next v =>
    simp only [token,uses]
    refine cons (q := scan b 1) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    refine cons (q := scan b 2) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    refine cons (q := scan b 5) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    exact mask h xs i ys (values v) b
  | always v =>
    simp only [token,uses]
    refine cons (q := scan b 3) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    refine cons (q := scan b 4) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    refine cons (q := scan b 5) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    exact mask h xs i ys (values v) b
  | «until» v =>
    simp only [token,uses]
    refine cons (q := scan b 3) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    refine cons (q := scan b 4) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    refine cons (q := scan b 5) (by cases b <;> rfl) (by cases b <;> rfl) ?_
    exact mask h xs i ys (values v) b

theorem stream (os : List (Op k p)) (b : Bool) :
    Go (scan b 0) (os.flatMap (token (field h xs (i :: ys))))
      (os.flatMap (token (sample h xs i ys))) (scan (b || os.any (uses i)) 0) := by
  induction os generalizing b with
  | nil => simp only [List.any_nil,Bool.or_false]; exact nil _
  | cons o os ih =>
    rw [List.any_cons,← Bool.or_assoc]
    exact append (op h xs i ys o b) (ih _)

end ATL.Complexity.ExactColumn
