import ATL.Complexity.ATSOracleRoundsControl

/-! A complete visit empties its source, reverses it on the target
and appends the specified bit stream and one optional terminator. -/
namespace ATL.Complexity.ATSOracleRounds
open Encoding ATSStack

theorem single (O : Word → Bool) (j : Stage) (s : Stacks Track Bool) (z : Word)
    (b : Bool) (h : (s (task j).src).head? = some b) :
    Oracle.tick controller O ⟨.visit j,s,z⟩ =
      ⟨.visit j, edit (shift (task j) b) s,z ++ ((task j).emit b).toList⟩ := by
  simp only [Oracle.tick,controller,nextAnswer,Oracle.deliver,Oracle.issue,action,tops,h,
    Oracle.respond]

theorem leave (O : Word → Bool) (j : Stage) (s : Stacks Track Bool) (z : Word)
    (h : (s (task j).src).head? = none) :
    Oracle.tick controller O ⟨.visit j,s,z⟩ =
      ⟨(task j).next,s,z ++ (task j).last.toList⟩ := by
  simp only [Oracle.tick,controller,nextAnswer,Oracle.deliver,Oracle.issue,action,tops,h,
    Oracle.respond]
  rfl

theorem visit (O : Word → Bool) (j : Stage) (arr : Word → Word → Stacks Track Bool)
    (fst : ∀ a b, arr a b (task j).src = a)
    (move : ∀ x a b, edit (shift (task j) x) (arr (x::a) b) = arr a (x::b))
    (a b z : Word) :
    Path O ⟨.visit j,arr a b,z⟩ (a.length+1)
      ⟨(task j).next,arr [] (a.reverse ++ b),
        z ++ a.filterMap (task j).emit ++ (task j).last.toList⟩ := by
  induction a generalizing b z with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.filterMap_nil,List.append_nil]
    exact Oracle.Path.step (leave O j _ z (by rw [fst]; rfl))
  | cons x a ih =>
    have step := single O j (arr (x::a) b) z x (by rw [fst]; rfl)
    rw [move] at step
    have e := (Oracle.Path.step step).trans (ih (x::b) (z ++ ((task j).emit x).toList))
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    rw [show a.length+1+1 = 1+(a.length+1) by omega]
    have eq : z ++ (x::a).filterMap (task j).emit =
        z ++ ((task j).emit x).toList ++ a.filterMap (task j).emit := by
      rw [List.append_assoc,List.filterMap_cons]
      cases (task j).emit x <;> rfl
    rw [eq]
    exact e

theorem copies (b : Bool) (u : Word) :
    u.filterMap (fun _ => some b) = List.replicate u.length b := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [List.filterMap_cons,ih,List.length_cons,List.replicate_succ]

theorem skips (u : Word) : u.filterMap (fun _ => (none : Option Bool)) = [] := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [List.filterMap_cons,ih]

end ATL.Complexity.ATSOracleRounds
