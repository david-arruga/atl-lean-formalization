import ATL.Satisfiability.BlockPaperMap

/-! Compact input presentation for primitive falsity and implication.
Reserve index zero for falsity. Binary Boolean nodes denote implication.
The other proposition fields are shifted by one. The syntax still uses
three-bit tags, fixed-width indices and full coalition masks. -/
namespace ATL.Block.Paper
open Model.Moore
variable {k p : Nat}

open Classical in
noncomputable def mask (C : Fin k → Prop) : Vector Bool k := Vector.ofFn fun a => decide (C a)

theorem members (C : Fin k → Prop) : InputFormula.members (mask C) = C := by
  funext a
  simp [mask,InputFormula.members]

noncomputable def wire : Expr (Fin k) (Fin p) → InputFormula k (p+1)
  | .atom a => .atom a.succ
  | .bot => .atom 0
  | .imp f g => .disj (wire f) (wire g)
  | .next C f => .next (mask C) (wire f)
  | .always C f => .always (mask C) (wire f)
  | .until C f g => .until (mask C) (wire f) (wire g)

def leaf (a : Fin p) : InputFormula k p :=
  if a.val = 0 then .neg (.disj (.atom a) (.neg (.atom a))) else .atom a

def expand : InputFormula k p → InputFormula k p
  | .atom a => leaf a
  | .neg f => .neg (expand f)
  | .disj f g => .disj (.neg (expand f)) (expand g)
  | .next c f => .next c (expand f)
  | .always c f => .always c (expand f)
  | .until c f g => .until c (expand f) (expand g)

theorem wire_size (f : Expr (Fin k) (Fin p)) :
    (wire f).decode.nodeCount = nodes f := by
  induction f <;> simp only [wire,InputFormula.decode,Formula.nodeCount,nodes, *]

theorem wire_truth {S : Type} (M : Model (Fin k) S (Fin (p+1))) (f : Expr (Fin k) (Fin p)) :
    M.Satisfies (expand (wire f)).decode =
      holds M.toGame (fun s a => M.label s a.succ) f := by
  induction f with
  | atom a => simp [wire,expand,leaf,InputFormula.decode,holds]; rfl
  | bot => exact funext fun s => propext (iff_false_intro (M.not_satisfies_falsity 0 s))
  | imp f g ih jh =>
    funext s
    change M.Satisfies (.imp (expand (wire f)).decode (expand (wire g)).decode) s = _
    rw [M.satisfies_imp,ih,jh,holds]
  | next C f ih =>
    funext s
    rw [wire,expand,InputFormula.decode,members,M.satisfies_next_iff_cpre,ih,holds]
  | always C f ih =>
    rw [wire,expand,InputFormula.decode,members,holds,← ih]; rfl
  | «until» C f g ih jh =>
    rw [wire,expand,InputFormula.decode,members,holds,← ih,← jh]; rfl

theorem wire_sat (pos : 0 < k) (f : Expr (Fin k) (Fin p)) :
    FiniteSatisfiable (expand (wire f)).decode ↔ Sat pos f := by
  rw [← finite pos]
  constructor
  · rintro ⟨S,F,V,s,h⟩
    rw [wire_truth] at h
    exact ⟨S,F,fun t a => V t a.succ,s,h⟩
  · rintro ⟨S,F,V,s,h⟩
    let W : S → Fin (p+1) → Prop := fun t i => Fin.cases (motive:=fun _ => Prop) False (V t) i
    refine ⟨S,F,W,s,?_⟩
    rw [wire_truth]
    exact h

end ATL.Block.Paper
