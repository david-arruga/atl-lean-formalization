import ATL.Model.FiniteCheck
import ATL.Deduction.Consistency

namespace ATL

/-- Finite input syntax on k players and p atoms. Bit i records membership of player i. -/
inductive InputFormula (k p : Nat) where
  | atom (a : Fin p)
  | neg (f : InputFormula k p)
  | disj (f g : InputFormula k p)
  | next (members : Vector Bool k) (f : InputFormula k p)
  | always (members : Vector Bool k) (f : InputFormula k p)
  | until (members : Vector Bool k) (f g : InputFormula k p)
  deriving DecidableEq

namespace InputFormula
variable {k p : Nat}

private def members (v : Vector Bool k) (a : Fin k) : Prop := v[a.val] = true

/-- Interpret the explicit membership bits in the original ATL grammar. -/
def decode : InputFormula k p → Formula (Fin k) (Fin p)
  | .atom a => .atom a
  | .neg f => .neg f.decode
  | .disj f g => .disj f.decode g.decode
  | .next v f => .next (members v) f.decode
  | .always v f => .always (members v) f.decode
  | .until v f g => .until (members v) f.decode g.decode

private def bits (C : Fin k → Prop) (d : DecidablePred C) : Vector Bool k :=
  Vector.ofFn fun a => @decide (C a) (d a)

@[simp] private theorem members_bits (C : Fin k → Prop) (d : DecidablePred C) :
    members (bits C d) = C := by
  letI : DecidablePred C := d
  funext a
  simp [members, bits]

/-- Reuse the coalition decisions consumed by the finite model checker. -/
def encode : (f : Formula (Fin k) (Fin p)) → f.CoalitionDecisions → InputFormula k p
  | .atom a, _ => .atom a
  | .neg f, d => .neg (encode f d)
  | .disj f g, d => .disj (encode f d.1) (encode g d.2)
  | .next C f, d => .next (bits C d.1) (encode f d.2)
  | .always C f, d => .always (bits C d.1) (encode f d.2)
  | .until C f g, d => .until (bits C d.1) (encode f d.2.1) (encode g d.2.2)

@[simp] theorem decode_encode (f : Formula (Fin k) (Fin p)) (d : f.CoalitionDecisions) :
    (encode f d).decode = f := by
  induction f <;> simp_all [encode, decode]
  case neg _ ih => exact ih d

/-- The semantic grammar may use arbitrary predicates. Classically every such
formula over a finite signature has an explicit representative. -/
theorem exists_input (f : Formula (Fin k) (Fin p)) : ∃ t : InputFormula k p, t.decode = f := by
  classical
  suffices d : Nonempty f.CoalitionDecisions by
    obtain ⟨choices⟩ := d
    exact ⟨encode f choices, decode_encode f choices⟩
  induction f with
  | atom => exact ⟨()⟩
  | neg _ ih => exact ih
  | disj _ _ ih jh => exact ⟨Classical.choice ih, Classical.choice jh⟩
  | next _ _ ih | always _ _ ih => exact ⟨fun _ => inferInstance, Classical.choice ih⟩
  | «until» _ _ _ ih jh => exact ⟨fun _ => inferInstance, Classical.choice ih, Classical.choice jh⟩

def decisions : (f : InputFormula k p) → f.decode.CoalitionDecisions
  | .atom _ => ()
  | .neg f => f.decisions
  | .disj f g => (f.decisions, g.decisions)
  | .next v f => (fun a => inferInstanceAs (Decidable (v[a.val] = true)), f.decisions)
  | .always v f => (fun a => inferInstanceAs (Decidable (v[a.val] = true)), f.decisions)
  | .until v f g =>
    (fun a => inferInstanceAs (Decidable (v[a.val] = true)), f.decisions, g.decisions)

private theorem bits_members (v : Vector Bool k) (d : DecidablePred (members v)) :
    bits (members v) d = v := by
  apply Vector.ext
  intro i hi
  simp [bits, members]
  have same (b : Bool) (inst : Decidable (b = true)) : @decide _ inst = b := by
    cases b <;> cases inst <;> simp_all
  exact same _ _

@[simp] theorem encode_decode (f : InputFormula k p) (d : f.decode.CoalitionDecisions) :
    encode f.decode d = f := by
  induction f <;> simp_all [encode, decode, bits_members]
  case neg _ ih => exact ih d

theorem decode_inj {f g : InputFormula k p} (h : f.decode = g.decode) : f = g := by
  have rep (x : Formula (Fin k) (Fin p)) (d : x.CoalitionDecisions) (a : InputFormula k p)
      (eq : x = a.decode) : encode x d = a := by
    subst x
    exact encode_decode a _
  exact (encode_decode f f.decisions).symm.trans (rep _ f.decisions g h)

/-- Test a proposed finite pointed model using only its atomic label decisions. -/
def check (f : InputFormula k p) {q : Nat} (S : FiniteCGS k q p)
    (labels : ∀ s, DecidablePred (S.label s)) (s : Fin q) : Bool :=
  S.check labels f.decode f.decisions s

theorem check_correct (f : InputFormula k p) {q : Nat} (S : FiniteCGS k q p)
    (labels : ∀ s, DecidablePred (S.label s)) (s : Fin q) :
    f.check S labels s = true ↔ S.toModel.Satisfies f.decode s :=
  S.check_correct labels f.decode f.decisions s

/-- Existence of an accepted candidate is exactly finite satisfiability. -/
theorem finiteSatisfiable_iff (f : InputFormula k p) :
    FiniteSatisfiable f.decode ↔
      ∃ q, ∃ S : FiniteCGS k q p, ∃ labels : ∀ s, DecidablePred (S.label s),
        ∃ s, f.check S labels s = true := by
  classical
  constructor
  · rintro ⟨q, S, s, h⟩
    exact ⟨q, S, fun _ _ => inferInstance, s, (f.check_correct S _ s).mpr h⟩
  · rintro ⟨q, S, labels, s, h⟩
    exact ⟨q, S, s, (f.check_correct S labels s).mp h⟩

end InputFormula
end ATL
