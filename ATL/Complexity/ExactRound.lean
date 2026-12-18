import ATL.Complexity.ExactReturn

/-! One complete pass per original player. The list of committed
positions grows in the original order, whether or not a player occurs. -/
namespace ATL.Complexity.ExactRound
open Encoding Instructions ExactControl ExactLayout ExactSweep ExactReturn ExactCommit TickPath
variable {k p : Nat} (h : Fin k → Bool) (xs : List (Fin k)) (i : Fin k) (ys : List (Fin k))

theorem header :
    Go 16 (xs.map (fun j => save (h j) true)) (xs.map (fun j => save (h j) true)) 16 := by
  apply skip _ _ rfl
  intro j
  change machine.transition 16 (save (h j) true) = _
  cases h j <;> rfl

theorem sweep (f : InputFormula k p) :
    Go 16 (line (field h xs (i :: ys)) (code f)) (line (sample h xs i ys) (code f))
      (scan (f.mentions i) 0) := by
  have t := ExactColumn.stream h xs i ys (code f) false
  rw [ExactCode.support,Bool.false_or] at t
  have a := append (rawGo false (putHeader p [])) t
  have b := append (rawGo false (ys.map fun _ => true)) (cons (x := .input false)
    (y := .input false) (p := scan false 0) rfl rfl a)
  have c := append (header h xs) (cons (x := .input true) (y := temp true) (p := 16) rfl rfl b)
  simpa only [line,field,sample,rest,List.map_cons,List.append_assoc,List.cons_append,
    TapeView.raw,List.map_map,Function.comp_def] using c

theorem round (f : InputFormula k p) :
    let a := line (field f.mentions xs (i :: ys)) (code f)
    let b := line (field f.mentions (xs ++ [i]) ys) (code f)
    a.length = b.length ∧ Path machine (start 16 a) (a.length+(b.length+6)) (start 16 b) := by
  intro a b
  let z := line (sample f.mentions xs i ys) (code f)
  have eq : z.map (commit (f.mentions i)) = b :=
    row _ _ _ _ (resolve f.mentions xs i ys)
  have len : z.length = b.length := by rw [← eq,List.length_map]
  have same : a.length = z.length := by
    have one (o : Op k p) : (token (field f.mentions xs (i :: ys)) o).length =
        (token (sample f.mentions xs i ys) o).length := by
      cases o <;> simp [token,field,sample]
    simp [a,z,line,rest,field,sample,List.length_flatMap,one]
  have t := rewind (f.mentions i) z (by rw [eq]; exact clean _ _ _ _)
  rw [eq,len] at t
  exact ⟨same.trans len,join (sweep f.mentions xs i ys f _ _) t⟩

end ATL.Complexity.ExactRound
