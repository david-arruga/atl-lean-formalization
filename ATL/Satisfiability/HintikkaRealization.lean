import ATL.Satisfiability.HintikkaTableau

/-! GS09 Definition 4.7. Permit an arbitrary legal order at each internal
node of a witness. Failure even with this freedom obstructs every fixed
ordering. The live set V can be any remaining subset of the initial graph. -/
namespace ATL.Hintikka.Tableau
open Form
variable {n : Nat} {P : Type}

inductive Realizes (V : Label n P → Prop) (p : P) (C : Fin n → Prop)
    (a b : Form (Fin n) P) : Label n P → Prop where
  | now {D} : V D → D («until» C a b) → D b → Realizes V p C a b D
  | later {D} : V D → D («until» C a b) → D a →
      (o : Order D) → (i : o.Low) → o.pos.get i = (C,«until» C a b) →
      (child : ∀ v : o.Profile, o.fires v i → Label n P) →
      (∀ v h, SR p (o.prestate p v) (child v h)) →
      (∀ v h, Realizes V p C a b (child v h)) → Realizes V p C a b D

/-- A necessary condition for a nonempty terminal graph in which E3
no longer applies. No requirement about negative G is needed here. -/
def SurvivesUntil (f : Form (Fin n) P) (p : P) :=
  ∃ V : Label n P → Prop, (∃ D, V D ∧ D f) ∧ (∀ D, V D → Generated f p D) ∧
    ∀ D, V D → ∀ C a b, D («until» C a b) → Realizes V p C a b D

theorem no_target {V : Label n P → Prop} {p : P} {C : Fin n → Prop}
    {a b : Form (Fin n) P} {D : Label n P} (miss : ∀ E, V E → ¬ E b)
    (r : Realizes V p C a b D) : False := by
  induction r with
  | now h _ e => exact miss _ h e
  | later _ _ _ o i _ _ _ _ ih =>
    let v : o.Profile := fun _ => ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right ..)⟩
    have e : o.fires v i := fun _ _ => rfl
    exact ih v e

end ATL.Hintikka.Tableau
