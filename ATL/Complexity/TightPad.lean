import ATL.Complexity.FixedComplete

/-! The disjunct ¬(X a ∨ ¬X a) names the sole player without imposing
any constraint on the model. Reuse an existing atom. -/
namespace ATL.Complexity.TightPad
open Encoding HardLogic HardDeadline HardCompose FixedMask
variable {p : Nat}

def mark (v : Fin p) : InputFormula 1 p := .next #v[true] (.atom v)
def pad (v : Fin p) (f : InputFormula 1 p) : InputFormula 1 p :=
  .disj (.neg (.disj (mark v) (.neg (mark v)))) f

theorem full (v : Fin p) (f : InputFormula 1 p) :
    ¬ (pad v f).decode.HasOutsider id := by
  rintro ⟨x,h⟩
  apply h x _ rfl
  have eq : x = 0 := Subsingleton.elim _ _
  subst x
  exact Or.inl (Or.inl (Or.inl rfl))

theorem same (v : Fin p) (f : InputFormula 1 p) :
    FiniteSatisfiable (pad v f).decode ↔ FiniteSatisfiable f.decode := by
  constructor
  · rintro ⟨q,S,s,h⟩
    let P := S.toModel.Satisfies (mark v).decode s
    change (¬ (P ∨ ¬ P)) ∨ S.toModel.Satisfies f.decode s at h
    exact ⟨q,S,s,h.resolve_left (fun bad => bad (Classical.em P))⟩
  · rintro ⟨q,S,s,h⟩
    exact ⟨q,S,s,Or.inr h⟩

theorem tight (v : Fin p) (f : InputFormula 1 p) :
    (pad v f).decode.TightSatisfiable ↔ FiniteSatisfiable f.decode := by
  rw [Formula.tight_iff (i := id) (by decide : 0 < 1) (fun _ _ _ _ h => h) (full v f),
    Formula.renamePlayers_id,same]

def modal (v : Fin p) := [false,true,true,true] ++ tree (.atom v)
def bits (v : Fin p) :=
  orBits ++ (negBits ++ (orBits ++ (modal v ++ (negBits ++ modal v))))

theorem split (v : Fin p) (f : InputFormula 1 p) :
    putTree (pad v f) [] = bits v ++ putTree f [] := by
  have step (tail : Word) : putTree (mark v) tail = modal v ++ tail := by
    rw [modal,tree,List.append_assoc,← putTree_append,List.nil_append]
    rfl
  change orBits ++ (negBits ++ (orBits ++ putTree (mark v)
    (negBits ++ putTree (mark v) (putTree f [])))) = _
  rw [step,step]
  simp only [bits,List.append_assoc]

end ATL.Complexity.TightPad
