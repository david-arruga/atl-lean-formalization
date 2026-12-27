import ATL.Satisfiability.BlockPrimitive

/-! A left inverse for the compact primitive input. A zero alphabet
still permits formulas built solely from falsity. -/
namespace ATL.Block.Paper
variable {k p : Nat}

def parse : InputFormula k (p+1) → Option (Expr (Fin k) (Fin p))
  | .atom a => some (Fin.cases .bot Expr.atom a)
  | .neg _ => none
  | .disj f g => return .imp (← parse f) (← parse g)
  | .next c f => return .next (InputFormula.members c) (← parse f)
  | .always c f => return .always (InputFormula.members c) (← parse f)
  | .until c f g => return .until (InputFormula.members c) (← parse f) (← parse g)

theorem parse_wire (f : Expr (Fin k) (Fin p)) : parse (wire f) = some f := by
  induction f <;> simp [parse,wire,members, *]

theorem wire_injective {f g : Expr (Fin k) (Fin p)} (h : wire f = wire g) : f = g := by
  have e := congrArg parse h
  rwa [parse_wire,parse_wire,Option.some.injEq] at e

theorem mask_members (v : Vector Bool k) : mask (InputFormula.members v) = v := by
  apply Vector.ext
  intro i hi
  simp [mask,InputFormula.members]
  apply Bool.eq_iff_iff.mpr
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem wire_parse {t : InputFormula k (p+1)} {f : Expr (Fin k) (Fin p)}
    (h : parse t = some f) : wire f = t := by
  induction t generalizing f with
  | atom a =>
    cases a using Fin.cases with
    | zero => simp [parse] at h; subst f; rfl
    | succ i => simp [parse] at h; subst f; rfl
  | neg t => contradiction
  | next c t ih | always c t ih =>
    cases e : parse t with
    | none => simp [parse,e] at h
    | some a =>
      simp [parse,e] at h
      subst f
      simp only [wire,mask_members,ih e]
  | disj t u ih jh | «until» _ t u ih jh =>
    cases e : parse t <;> cases b : parse u <;> simp [parse,e,b] at h
    subst f
    simp [wire,mask_members,ih e,jh b]

end ATL.Block.Paper
