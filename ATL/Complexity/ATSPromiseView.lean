import ATL.Complexity.ATSPromiseSkipEmit

/-! Indexed access to rows of a binary listed word by physical
rescans. The source indexes the proof and is never a machine input. -/
namespace ATL.Complexity.ATSPromise
open Encoding Listed ATSRetained.Family

structure View {X : Type} (C : Context X) (s : X → Source) : Prop where
  players : Num C (fun x => (s x).players.val)
  atoms : Num C (fun x => (s x).atoms.val)
  states : Num C (fun x => (s x).states.val)
  start : Num C (fun x => (s x).start.val)
  data : Emit C (fun x => body (s x))

theorem view : View inputs decoded := by
  obtain ⟨k,p,q,i,r⟩ := prefixFields
  exact ⟨k,p,q,i,r⟩

namespace View
variable {X : Type} {C : Context X} {s : X → Source}

theorem up (v : View C s) {n : X → Nat} (h : Num C n) : View (extend h) (fun u => s u.1) :=
  ⟨lift h v.players,lift h v.atoms,lift h v.states,lift h v.start,lift h v.data⟩

theorem width (v : View C s) : Num C (fun x => indexWidth (s x).states.val) :=
  Address.width v.states (fun x => (s x).states.property)

def directory (a : Source) := (List.finRange a.states.val).map a.rows

theorem dirLength (a : Source) : (directory a).length = a.states.val := by simp [directory]

theorem layout (a : Source) :
    body a = Skip.lines a.atoms.property (directory a) ++ putTree a.formula [] := by
  unfold Skip.lines directory
  rw [List.flatMap_map]
  rfl

theorem formula (v : View C s) : Emit C (fun x => putTree (s x).formula []) := by
  have d := v.data
  simp only [layout] at d
  exact Skip.rowPrefix (fun x => (s x).atoms.property) d
    (by simpa only [dirLength] using v.states) v.atoms v.players v.width

theorem split {A : Type} (f : A → Word) (xs : List A) (i : Nat) (w : Word) :
    xs.flatMap f ++ w =
      (xs.take i).flatMap f ++ ((xs.drop i).flatMap f ++ w) := by
  rw [← List.append_assoc,← List.flatMap_append,List.take_append_drop]

theorem front {A : Type} (f : A → Word) (xs : List A) (i : Nat) (h : i < xs.length)
    (w : Word) : (xs.drop i).flatMap f ++ w =
      f xs[i] ++ ((xs.drop (i+1)).flatMap f ++ w) := by
  rw [List.drop_eq_getElem_cons h,List.flatMap_cons,List.append_assoc]

def rest (a : Source) (i : Fin a.states.val) :=
  Skip.lines a.atoms.property ((directory a).drop (i.val+1)) ++ putTree a.formula []

theorem atRow (v : View C s) {i : (x : X) → Fin (s x).states.val}
    (b : Num C (fun x => (i x).val)) :
    Emit C (fun x => ((s x).rows (i x)).labels.toList ++
      (Skip.choices (Skip.moves ((s x).rows (i x))) ++ rest (s x) (i x))) := by
  have l (x : X) : (i x).val < (directory (s x)).length := by rw [dirLength]; exact (i x).isLt
  have t := v.data
  have e (x : X) : body (s x) = Skip.lines (s x).atoms.property
      ((directory (s x)).take (i x).val) ++
      (Skip.lines (s x).atoms.property ((directory (s x)).drop (i x).val) ++
        putTree (s x).formula []) := by
    rw [layout]; exact split _ _ _ _
  simp only [e] at t
  have d := Skip.rowPrefix (fun x => (s x).atoms.property) t
    (by simpa only [List.length_take,Nat.min_eq_left (Nat.le_of_lt (l _))] using b)
    v.atoms v.players v.width
  have j (x : X) : (directory (s x))[(i x).val]'(l x) = (s x).rows (i x) := by simp [directory]
  simp only [Skip.lines,front _ _ _ (l _) _,j,Skip.row,List.append_assoc] at d
  exact d

end View
end ATL.Complexity.ATSPromise
