import ATL.Completeness.NormalForm

/-! The finite closure of a normal formula (Goranko and van Drimmelen,
Definition 23). Lists enumerate members and may repeat an occurrence. -/
namespace ATL.NormalForm
variable {Agent Atom : Type}

/-- Nodes of the normal syntax tree, including its root. The sign of a modal
head is part of the node. Its opposite sign is supplied by normalized negation. -/
def subformulas (x : NormalForm Agent Atom) : List (NormalForm Agent Atom) :=
  x :: match x with
  | .atom .. => []
  | .next _ _ φ | .always _ _ φ => subformulas φ
  | .conj φ ψ | .disj φ ψ | .until _ _ φ ψ => subformulas φ ++ subformulas ψ

/-- Temporal one-step obligations. A negative G or U adds a negative X
whose operand is the positive G or U with the original operands. -/
def continuation : NormalForm Agent Atom → Option (NormalForm Agent Atom)
  | .always b A φ => some (.next b A (.always false A φ))
  | .until b A φ ψ => some (.next b A (.until false A φ ψ))
  | _ => none

private theorem continuation_dual (x : NormalForm Agent Atom) : x.dual.continuation = x.continuation.map dual := by
  cases x <;> rfl

private theorem continuation_done {x y : NormalForm Agent Atom} (h : x.continuation = some y) :
    y.continuation = none := by
  cases x <;> simp_all [continuation] <;> subst y <;> rfl

private def block (x : NormalForm Agent Atom) : List (NormalForm Agent Atom) :=
  [x, x.dual] ++ x.continuation.toList ++ x.continuation.toList.map dual

private theorem mem_block (x y : NormalForm Agent Atom) :
    y ∈ block x ↔ y = x ∨ y = x.dual ∨ x.continuation = some y ∨
      ∃ z, x.continuation = some z ∧ y = z.dual := by
  cases h : x.continuation <;> simp [block, h] <;> grind

/-- An explicit finite list for cl(x). Each subformula contributes at most
four entries, including its sign variants and any next-step obligations. -/
def closure (x : NormalForm Agent Atom) := x.subformulas.flatMap block

/-- The three groups of closure rules: original subformulas, normalized
negations, and the four positive/negative G/U continuation clauses. -/
structure ClosedFor (root : NormalForm Agent Atom) (S : NormalForm Agent Atom → Prop) : Prop where
  sub : ∀ x ∈ root.subformulas, S x
  neg : ∀ x, S x → S x.dual
  step : ∀ x y, S x → x.continuation = some y → S y

theorem closure_closed (root : NormalForm Agent Atom) : ClosedFor root (· ∈ root.closure) := by
  constructor
  · intro x hx
    exact List.mem_flatMap.mpr ⟨x, hx, (mem_block x x).mpr (.inl rfl)⟩
  · intro x hx
    obtain ⟨w, hw, hx⟩ := List.mem_flatMap.mp hx
    refine List.mem_flatMap.mpr ⟨w, hw, (mem_block ..).mpr ?_⟩
    rcases (mem_block ..).mp hx with rfl | rfl | h | ⟨z, h, rfl⟩
    · exact .inr (.inl rfl)
    · simp
    · exact .inr (.inr (.inr ⟨_, h, rfl⟩))
    · simp [h]
  · intro x y hx hstep
    obtain ⟨w, hw, hx⟩ := List.mem_flatMap.mp hx
    refine List.mem_flatMap.mpr ⟨w, hw, (mem_block ..).mpr ?_⟩
    rcases (mem_block ..).mp hx with rfl | rfl | h | ⟨z, h, rfl⟩
    · exact .inr (.inr (.inl hstep))
    · rw [continuation_dual] at hstep
      cases h : w.continuation <;> simp_all
    · simp [continuation_done h] at hstep
    · simp [continuation_dual, continuation_done h] at hstep

/-- Leastness excludes arbitrary additional formulas from the enumeration. -/
theorem closure_least {root : NormalForm Agent Atom} {S : NormalForm Agent Atom → Prop} (hS : ClosedFor root S)
    {x} (hx : x ∈ root.closure) : S x := by
  obtain ⟨w, hw, hx⟩ := List.mem_flatMap.mp hx
  have start := hS.sub w hw
  rcases (mem_block ..).mp hx with rfl | rfl | h | ⟨z, h, rfl⟩
  · exact start
  · exact hS.neg _ start
  · exact hS.step _ _ start h
  · exact hS.neg _ (hS.step _ _ start h)

private theorem sub_self (x : NormalForm Agent Atom) : x ∈ x.subformulas := by
  cases x <;> simp [subformulas]

private theorem sub_trans {y z : NormalForm Agent Atom} (x : NormalForm Agent Atom)
    (hy : y ∈ x.subformulas) (hz : z ∈ y.subformulas) : z ∈ x.subformulas := by
  induction x with
  | atom => simp only [subformulas, List.mem_singleton] at hy; subst y; exact hz
  | next | always =>
    simp only [subformulas, List.mem_cons] at hy ⊢
    grind [subformulas]
  | conj | disj | «until» =>
    simp only [subformulas, List.mem_cons, List.mem_append] at hy ⊢
    grind [subformulas]

private theorem next_sub_operand {b A φ} (x : NormalForm Agent Atom)
    (h : next b A φ ∈ x.subformulas) : φ ∈ x.subformulas :=
  sub_trans x h (by simp [subformulas, sub_self])

/-- An X-head in the closure brings its operand into the same closure,
including heads introduced by temporal continuation or normalized negation. -/
theorem next_operand_mem_closure {x : NormalForm Agent Atom} {b A φ}
    (h : next b A φ ∈ x.closure) : φ ∈ x.closure := by
  obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
  have mem := (closure_closed x).sub w hw
  rcases (mem_block ..).mp h with eq | eq | step | ⟨z, step, eq⟩
  · exact (closure_closed x).sub φ (next_sub_operand x (eq.symm ▸ hw))
  · cases w <;> simp_all [dual]
    case next => exact (closure_closed x).sub _ (next_sub_operand x hw)
  · cases w with
    | always c B y | «until» c B y _ =>
      cases c <;> cases step
      · exact mem
      · exact (closure_closed x).neg _ mem
    | _ => contradiction
  · cases w with
    | always c B y | «until» c B y _ =>
      cases c <;> cases step <;> cases eq
      · exact mem
      · exact (closure_closed x).neg _ mem
    | _ => contradiction

/-- Operands of extended temporal heads. Changing their outer sign leaves
the operands themselves unchanged. -/
def temporalOperands : NormalForm Agent Atom → List (NormalForm Agent Atom)
  | .always _ _ φ => [φ]
  | .until _ _ φ ψ => [φ, ψ]
  | _ => []

private theorem temporal_sub {y z : NormalForm Agent Atom} (h : z ∈ y.temporalOperands) :
    z ∈ y.subformulas := by
  cases y <;> simp_all [temporalOperands, subformulas, sub_self]
  rcases h with rfl | rfl <;> simp [sub_self]

private theorem dual_operands (y : NormalForm Agent Atom) : y.dual.temporalOperands = y.temporalOperands := by
  cases y <;> rfl

theorem temporal_operand_mem_closure {x y z : NormalForm Agent Atom} (hy : y ∈ x.closure)
    (hz : z ∈ y.temporalOperands) : z ∈ x.closure := by
  obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp hy
  rcases (mem_block ..).mp h with rfl | rfl | step | ⟨v, step, rfl⟩
  · exact (closure_closed x).sub z (sub_trans x hw (temporal_sub hz))
  · rw [dual_operands] at hz
    exact (closure_closed x).sub z (sub_trans x hw (temporal_sub hz))
  · cases w <;> simp_all [continuation, temporalOperands] <;> cases step <;> contradiction
  · rw [dual_operands] at hz
    cases w <;> simp_all [continuation, temporalOperands] <;> cases step <;> contradiction

/-- The immediate Boolean operands of a formula. -/
def booleanOperands : NormalForm Agent Atom → List (NormalForm Agent Atom)
  | .disj φ ψ | .conj φ ψ => [φ, ψ]
  | _ => []

private theorem boolean_sub {y z : NormalForm Agent Atom} (h : z ∈ y.booleanOperands) :
    z ∈ y.subformulas := by
  cases y <;> simp_all [booleanOperands, subformulas]
  all_goals rcases h with rfl | rfl <;> simp [sub_self]

theorem boolean_operand_mem_closure {x y z : NormalForm Agent Atom} (hy : y ∈ x.closure)
    (hz : z ∈ y.booleanOperands) : z ∈ x.closure := by
  obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp hy
  rcases (mem_block ..).mp h with rfl | rfl | step | ⟨v, step, rfl⟩
  · exact (closure_closed x).sub z (sub_trans x hw (boolean_sub hz))
  · have eq : w.dual.booleanOperands = w.booleanOperands.map dual := by cases w <;> rfl
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (eq ▸ hz)
    exact (closure_closed x).neg _ ((closure_closed x).sub _ (sub_trans x hw (boolean_sub hu)))
  · cases w <;> simp_all [continuation] <;> cases step <;> contradiction
  · cases w <;> simp_all [continuation] <;> cases step <;> contradiction

theorem closure_length_le (x : NormalForm Agent Atom) : x.closure.length ≤ 4 * x.subformulas.length := by
  unfold closure
  induction x.subformulas with
  | nil => simp
  | cons a xs ih =>
    have bound : (block a).length ≤ 4 := by cases h : a.continuation <;> simp [block, h]
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

end ATL.NormalForm
