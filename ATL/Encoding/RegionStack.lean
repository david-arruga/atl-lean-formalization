import ATL.Encoding.Instructions
import ATL.Encoding.RegionEval

/-! Execute the reversed prefix program with a stack of stored regions. -/
namespace ATL.Encoding.RegionStack
open Instructions RegionPass RegionEval

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "Tree" => InputFormula x.players.val x.atoms.val
local notation "Instr" => Op x.players.val x.atoms.val
local notation "Stack" => List (Report Q)

def step : Instr → Stack → Option Stack
  | .atom a, st => some (atom x a :: st)
  | .neg, r :: st => some (neg r :: st)
  | .disj, r :: t :: st => some (disj r t :: st)
  | .next c, r :: st => some (RegionPass.next x c r :: st)
  | .always c, r :: st => some (safety x c r Q :: st)
  | .until c, r :: t :: st => some (reach x c r t Q :: st)
  | _, _ => none

def run : List Instr → Stack → Option Stack
  | [], st => some st
  | op :: ops, st => (step x op st).bind (run ops)

theorem run_append (a b : List Instr) (st : Stack) :
    run x (a ++ b) st = (run x a st).bind (run x b) := by
  induction a generalizing st with
  | nil => rfl
  | cons op a ih =>
    rw [List.cons_append,run,run,Option.bind_assoc,funext ih]

/-- At every operand boundary the stack below the result is unchanged.
The right child is processed first, so the guard of U is on top. -/
theorem compiled (f : Tree) (st : Stack) :
    run x (code f).reverse st = some (eval x f :: st) := by
  induction f generalizing st <;>
    simp [code,run_append, *,run,step,eval]

def execute (w : Word) : Option (Report Q) := do
  let ops ← load x.players.val x.atoms.val w
  let [r] ← run x ops [] | none
  some r

theorem execute_tree (f : Tree) : execute x (putTree f []) = some (eval x f) := by
  simp [execute,load_tree,compiled]

theorem growth {op : Instr} {st out : Stack} (h : step x op st = some out) :
    out.length ≤ st.length + 1 := by
  unfold step at h
  split at h <;> cases h <;> simp

theorem size {ops : List Instr} {st out : Stack} (h : run x ops st = some out) :
    out.length ≤ st.length + ops.length := by
  induction ops generalizing st with
  | nil => cases h; exact Nat.le_refl _
  | cons op ops ih =>
    rw [run,Option.bind_eq_some_iff] at h
    obtain ⟨mid,e,j⟩ := h
    have := growth x e
    have := ih j
    rw [List.length_cons]
    omega

/-- Each prefix succeeds and the live stack contains at most one region
per instruction processed. This counts stack entries between instructions. -/
theorem prefix_safe (f : Tree) (a b : List Instr) (eq : (code f).reverse = a ++ b) :
    ∃ st, run x a [] = some st ∧ st.length ≤ a.length ∧
      run x b st = some [eval x f] := by
  have h := compiled x f []
  rw [eq,run_append,Option.bind_eq_some_iff] at h
  obtain ⟨st,left,right⟩ := h
  exact ⟨st,left,by simpa using size x left,right⟩

end ATL.Encoding.RegionStack
