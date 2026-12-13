import ATL.Satisfiability.Agreement
import ATL.Satisfiability.Support

/-! General satisfiability on explicit masks. Shift every existing name
up by one and leave player zero outside every coalition. -/

namespace ATL.InputFormula
variable {k p : Nat}

private def shift (v : Vector Bool k) : Vector Bool (k + 1) :=
  Vector.ofFn (Fin.cases false (fun a => v[a.val]))

private theorem members_shift (v : Vector Bool k) :
    members (shift v) = Formula.imagePlayers Fin.succ (members v) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [members, shift, Formula.imagePlayers, Fin.succ_ne_zero]
  | succ a => simp [members, shift, Formula.imagePlayers]

/-- Add one fresh player without changing the existing coalition memberships. -/
def withOutsider : InputFormula k p → InputFormula (k + 1) p
  | .atom a => .atom a
  | .neg f => .neg f.withOutsider
  | .disj f g => .disj f.withOutsider g.withOutsider
  | .next C f => .next (shift C) f.withOutsider
  | .always C f => .always (shift C) f.withOutsider
  | .until C f g => .until (shift C) f.withOutsider g.withOutsider

theorem decode_withOutsider (f : InputFormula k p) :
    f.withOutsider.decode = f.decode.renamePlayers Fin.succ := by
  induction f <;> simp_all only [withOutsider, decode, Formula.renamePlayers, members_shift]

/-- Decide general satisfiability even if the original namespace was empty.
It is harmless to retain unused positions because all strict extensions agree. -/
def checkGeneral (f : InputFormula k p) : Bool :=
  !TypeElimination.rejects f.withOutsider

theorem checkGeneral_correct (f : InputFormula k p) :
    f.checkGeneral = true ↔ f.decode.GenerallySatisfiable := by
  rw [checkGeneral, Bool.not_eq_true', TypeElimination.accepts_iff_finiteSatisfiable
    (Nat.succ_pos k), decode_withOutsider, Formula.general_iff_one_more]

end ATL.InputFormula
