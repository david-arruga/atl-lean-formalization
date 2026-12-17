import ATL.Complexity.SATIntervals

/-! Generate closure words directly from the slices and the leading
token. The mask copied into an X continuation belongs to its G or U. -/
namespace ATL.Complexity.SATClosure
open Encoding SATIntervals SATIndex TypeElimination
variable {k p : Nat}

def neg (w : Word) : Word := false :: false :: true :: w

def emit (k : Nat) (w : Word) : List Word :=
  match w with
  | false :: false :: true :: _ => [w]
  | true :: false :: _ :: r =>
    let next := false :: true :: true :: (r.take k ++ w)
    [w,neg w,next,neg next]
  | _ => [w,neg w]

theorem emit_eq (f : InputFormula k p) :
    emit k (payload f) = (expansion f).map payload := by
  have mask (c : Vector Bool k) (r : Word) : (c.toList ++ r).take k = c.toList := by
    simp
  cases f <;> simp [emit,payload,putTree,expansion,neg,mask]

theorem slices (x : FormulaInput) :
    (positions x).map (slice x.players x.atoms (encodeFormula x)) =
      (preorder x.tree).map payload := by
  let get := fun o : Option (InputFormula x.players x.atoms) => (o.map payload).getD []
  have e := congrArg (List.map get) (preorder_at x)
  simp only [List.map_map] at e
  refine Eq.trans (List.map_congr_left ?_) e
  intro i hi
  have h := (SATMarks.marked_iff x i).mpr ⟨i,hi,rfl⟩
  obtain ⟨f,_,a,b⟩ := SATIntervals.marked x i h
  simp [get,a,b]

def generate (k p : Nat) (w : Word) (js : List Nat) :=
  (js.map (slice k p w)).flatMap (emit k)

theorem generate_eq (x : FormulaInput) :
    generate x.players x.atoms (encodeFormula x) (positions x) =
      ((preorder x.tree).flatMap expansion).map payload := by
  rw [generate,slices,List.flatMap_map,List.map_flatMap]
  simp only [emit_eq]

theorem deduplicate (xs : List (InputFormula k p)) :
    (xs.map payload).eraseDups = xs.eraseDups.map payload := by
  match xs with
  | [] => rfl
  | f :: fs =>
    have e : ((fun b => !(b == payload f)) ∘ payload) = (fun g => !(g == f)) := by
      funext g
      apply Bool.eq_iff_iff.mpr
      simp [payload_inj]
    rw [List.map_cons,List.eraseDups_cons,List.filter_map,e,List.eraseDups_cons,
      List.map_cons,deduplicate]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem closure_eq (x : FormulaInput) :
    (generate x.players x.atoms (encodeFormula x) (positions x)).eraseDups =
      (closure x.tree).map payload := by
  rw [generate_eq,deduplicate,closure_preorder]

end ATL.Complexity.SATClosure
