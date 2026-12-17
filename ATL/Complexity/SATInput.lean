import ATL.Encoding.FormulaLanguages
import ATL.Complexity.Decision

/-! Supplied signatures on arbitrary words. The parser consumes unary
headers and the full prefix tree before admitting a positive signature. -/
namespace ATL.Complexity.SATInput
open Encoding TypeElimination TypeElimination.Voting

def language : Language := fun w =>
  ∃ x, w = encodeFormula x ∧ FiniteSatisfiable x.tree.decode

def parse (w : Word) : Option FormulaInput :=
  (decodeFormula w).filter fun x => decide (0 < x.players)

theorem parse_iff (w : Word) (x : FormulaInput) :
    parse w = some x ↔ w = encodeFormula x ∧ 0 < x.players := by
  simp [parse, Option.filter_eq_some_iff, decodeFormula_iff]

theorem rejected {w : Word} (h : parse w = none) : suppliedSAT w = false := by
  unfold parse at h
  unfold suppliedSAT onFormula
  cases e : decodeFormula w with
  | none => rfl
  | some x =>
    rw [e] at h
    by_cases pos : 0 < x.players
    · simp at h
      omega
    · simp [FormulaInput.sat, pos]

/-- A sufficient machine obligation for SAT-009, including invalid words. -/
theorem transfer {n a : Nat} (M : Machine n a) (d : Nat)
    (run : ∀ w : Word, M.observe w (2^((w.length + 2)^d)) = some (suppliedSAT w)) :
    InEXPTIME language := by
  refine ⟨d,n,a,M,(M.decidesWithin_iff ..).mpr ?_⟩
  exact fun w => ⟨_,run w,suppliedSAT_iff w⟩

variable {k p : Nat}

/-- One vote slot per strategic occurrence before duplicates are removed. -/
def occurrences : InputFormula k p → List (Slot k p)
  | .atom _ => []
  | .neg a => occurrences a
  | .disj a b => occurrences a ++ occurrences b
  | .next c a => (c,a) :: occurrences a
  | f@(.always c a) => (c,f) :: occurrences a
  | f@(.until c a b) => (c,f) :: (occurrences a ++ occurrences b)

theorem slots_le (f : InputFormula k p) :
    (slots f).length ≤ (occurrences f).length := by
  apply (slots_size f).1.length_le_of_subset
  rintro ⟨c,a⟩ h
  have mem := (mem_slots f c a).mp h
  have stable : Closed (fun g => (c,a) ∈ occurrences g → (c,a) ∈ occurrences f) := by
    intro x hx y hy
    cases x <;> simp [obligations] at hy <;>
      rcases hy with rfl | rfl | rfl | rfl <;> simp [occurrences] at * <;> grind
  exact (mem_closure_iff ..).mp mem _ (fun h => h) stable (by simp [occurrences])

theorem payload (f : InputFormula k p) (b : Nat) :
    3 * f.decode.nodeCount + k * (occurrences f).length ≤ f.payloadBits b := by
  induction f <;>
    simp only [InputFormula.decode, Formula.nodeCount, InputFormula.payloadBits,
      occurrences, List.length_append, List.length_cons, List.length_nil, Nat.mul_add,
      Nat.mul_one, Nat.mul_zero] <;> omega

theorem size {w : Word} {x : FormulaInput} (ok : parse w = some x) :
    x.players + x.atoms + 2 + 3 * x.tree.decode.nodeCount +
      x.players * (slots x.tree).length ≤ w.length := by
  rw [((parse_iff ..).mp ok).1, encodeFormula_length]
  have := payload x.tree (indexWidth x.atoms)
  have := Nat.mul_le_mul_left x.players (slots_le x.tree)
  omega

end ATL.Complexity.SATInput
