import ATL.Satisfiability.Preservation
import ATL.Model.FiniteLayers

/-! Finite witnesses for positive until and negated always in a candidate
family, following Walther et al., Definition 4.5. Trees stop at the first
fulfilled goal and branch on the signed profiles of the continuation. -/
namespace ATL.TypeElimination.Voting

variable {n p : Nat}

inductive Eventuality (n p : Nat) where
  | reach (c : Vector Bool n) (guard goal : InputFormula n p)
  | escape (c : Vector Bool n) (invariant : InputFormula n p)

namespace Eventuality

def ofFormula : InputFormula n p → Option (Eventuality n p)
  | .until c a b => some (.reach c a b)
  | .neg (.always c a) => some (.escape c a)
  | _ => none


def claim : Eventuality n p → InputFormula n p
  | .reach c a b => .until c a b
  | .escape c a => .neg (.always c a)

def goal : Eventuality n p → InputFormula n p
  | .reach _ _ b => b
  | .escape _ a => opposite a

def pending (e : Eventuality n p) (row : List (InputFormula n p)) : Bool :=
  match e with
  | .reach c a b => decide (a ∈ row ∧ .next c (.until c a b) ∈ row)
  | .escape c a => decide (.neg (.next c (.always c a)) ∈ row)

private def assignments (xs : List α) : (k : Nat) → List (Fin k → α)
  | 0 => [fun i => Fin.elim0 i]
  | k+1 => xs.flatMap fun x => (assignments xs k).map fun tail => Fin.cases x tail

private theorem assignments_length (xs : List α) (k : Nat) :
    (assignments xs k).length = xs.length ^ k := by
  induction k with
  | zero => simp [assignments]
  | succ k ih =>
    have count (ys : List α) :
        (ys.flatMap fun x => (assignments xs k).map fun tail => (Fin.cases x tail : Fin (k+1) → α)).length =
          ys.length * xs.length ^ k := by
      induction ys with
      | nil => simp
      | cons x ys hy => simp [hy, ih, Nat.succ_mul, Nat.add_comm]
    simpa [assignments, Nat.pow_succ, Nat.mul_comm] using count xs

private theorem covers_assignments (xs : List α) (all : ∀ x, x ∈ xs)
    (k : Nat) (f : Fin k → α) : f ∈ assignments xs k := by
  induction k with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ k ih =>
    exact List.mem_flatMap.mpr ⟨f 0, all _, List.mem_map.mpr
      ⟨fun i => f i.succ, ih _, funext (Fin.cases rfl fun _ => rfl)⟩⟩

private def alphabet (m : Nat) : List (Sum (Fin m) (Fin m)) :=
  (List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr

def triggers (root : InputFormula n p) (e : Eventuality n p) (v : RootProfile root) : Bool :=
  let table := slots root
  (List.finRange table.length).any fun i =>
    match e with
    | .reach c a b => decide (table[i.val] = (c, .until c a b) ∧
        ∀ x : Fin n, c[x.val] = true → v x = .inl i)
    | .escape c a => decide (table[i.val] = (c, .always c a) ∧
        negativeMatch (fun j => table[j.val].1) v i)

def directions (root : InputFormula n p) (e : Eventuality n p) :=
  (assignments (alphabet (slots root).length) n).filter (triggers root e)

/-- The witness direction filter inspects this many signed profiles before
retaining those triggered by the eventuality. -/
theorem directions_length_le (root : InputFormula n p) (e : Eventuality n p) :
    (directions root e).length ≤ (2 * (slots root).length) ^ n := by
  apply Nat.le_trans (List.length_filter_le ..)
  simp [assignments_length, alphabet, Nat.two_mul]

theorem mem_directions (root : InputFormula n p) (e : Eventuality n p) (v : RootProfile root) :
    v ∈ directions root e ↔ triggers root e v = true := by
  have all (x : Sum (Fin (slots root).length) (Fin (slots root).length)) :
      x ∈ alphabet (slots root).length := by cases x <;> simp [alphabet, List.mem_finRange]
  simp [directions, covers_assignments _ all n v]

variable (root : InputFormula n p) (e : Eventuality n p) (rows : List (List (InputFormula n p)))

/-- A witness using at most h nodes on each branch. Every required edge
has a matching child, whose remaining height strictly decreases. -/
inductive Witness : Nat → Fin rows.length → Prop where
  | leaf {h i} : e.claim ∈ rows[i.val] → e.goal ∈ rows[i.val] → Witness (h+1) i
  | branch {h i} : e.claim ∈ rows[i.val] → pending e rows[i.val] = true →
      (directions root e).isEmpty = false →
      (child : (v : RootProfile root) → v ∈ directions root e → Fin rows.length) →
      (∀ v hv, Matches root rows[i.val] rows[(child v hv).val] v) →
      (∀ v hv, Witness h (child v hv)) → Witness (h+1) i

private def growWith (ds : List (RootProfile root)) (prev : Fin rows.length → Bool) (i : Fin rows.length) : Bool :=
  decide (e.claim ∈ rows[i.val]) && (decide (e.goal ∈ rows[i.val]) ||
    (pending e rows[i.val] && !ds.isEmpty && ds.all fun v =>
      (List.finRange rows.length).any fun j => decide (Matches root rows[i.val] rows[j.val] v) && prev j))

private def grow := growWith root e rows (directions root e)

def layer : Nat → Fin rows.length → Bool
  | 0 => fun _ => false
  | h+1 => grow root e rows (layer h)

theorem layer_correct (h : Nat) (i : Fin rows.length) :
    layer root e rows h i = true ↔ Witness root e rows h i := by
  induction h generalizing i with
  | zero => constructor <;> intro hyp <;> cases hyp
  | succ h ih =>
    simp only [layer, grow, growWith, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', List.all_eq_true, List.any_eq_true, List.mem_finRange, true_and, ih]
    constructor
    · rintro ⟨hc, hg | ⟨⟨hp, hd⟩, kids⟩⟩
      · exact .leaf hc hg
      · exact .branch hc hp hd (fun v hv => (kids v hv).choose)
          (fun v hv => (kids v hv).choose_spec.1) (fun v hv => (kids v hv).choose_spec.2)
    · intro w
      cases w with
      | leaf hc hg => exact ⟨hc, Or.inl hg⟩
      | branch hc hp hd child hm kids =>
        exact ⟨hc, Or.inr ⟨⟨hp,hd⟩, fun v hv => ⟨child v hv, hm v hv, kids v hv⟩⟩⟩

private theorem liftWitness {h i} (w : Witness root e rows h i) :
    Witness root e rows (h+1) i := by
  induction h generalizing i with
  | zero => cases w
  | succ h ih =>
    cases w with
    | leaf hc hg => exact .leaf hc hg
    | branch hc hp hd child hm kids =>
      exact .branch hc hp hd child hm (fun v hv => ih (kids v hv))

/-- Decide finite witness existence after one layer per candidate index. -/
def hasWitness := layer root e rows rows.length

theorem hasWitness_iff (i : Fin rows.length) :
    hasWitness root e rows i = true ↔ ∃ h, Witness root e rows h i := by
  let L := layer root e rows
  have stable := finiteLayer_stable (fun h j => L h j = true)
    (fun h j yes => (layer_correct ..).mpr (liftWitness _ _ _ ((layer_correct ..).mp yes)))
    (by
      intro h eq
      have same : L h = L (h+1) := by
        funext j
        have atJ := congrFun eq j
        cases a : L h j <;> cases b : L (h+1) j <;> simp_all
      change (fun j => grow root e rows (L h) j = true) =
        (fun j => grow root e rows (L (h+1)) j = true)
      rw [same])
  constructor
  · intro yes
    exact ⟨_, (layer_correct ..).mp yes⟩
  · rintro ⟨h, wh⟩
    have cap (k j) (w : Witness root e rows k j) : Witness root e rows rows.length j := by
      induction k generalizing j with
      | zero => cases w
      | succ k ih =>
        apply (layer_correct ..).mp
        change (fun j => L rows.length j = true) j
        rw [stable]
        apply (layer_correct ..).mpr
        cases w with
        | leaf hc hg => exact .leaf hc hg
        | branch hc hp hd child hm kids =>
          exact .branch hc hp hd child hm (fun v hv => ih _ (kids v hv))
    exact (layer_correct ..).mpr (cap h i wh)

/-- Execute one bulk update per height, in increasing order. -/
private def sweep (step : α → α) (initial : α) : Nat → α
  | 0 => initial
  | h+1 => step (sweep step initial h)

private def fill (ds : List (RootProfile root)) (previous : Vector Bool rows.length) :=
  Vector.ofFn fun i => growWith root e rows ds (fun j => previous[j.val]) i

/-- All answers for one eventuality. Directions are computed once and each
height reads the materialized vector for its predecessor. -/
def witnessTable (height : Nat) : Vector Bool rows.length :=
  let step := fill root e rows (directions root e)
  sweep step (Vector.replicate rows.length false) height

theorem witnessTable_correct (height : Nat) (i : Fin rows.length) :
    (witnessTable root e rows height)[i.val] = layer root e rows height i := by
  induction height generalizing i with
  | zero => simp [witnessTable, sweep, layer]
  | succ h ih =>
    have prev : (fun j : Fin rows.length => (witnessTable root e rows h)[j.val]) =
        layer root e rows h := funext ih
    change (fill root e rows (directions root e) (witnessTable root e rows h))[i.val] = _
    simp only [fill, Vector.getElem_ofFn]
    exact congrArg (fun last => growWith root e rows (directions root e) last i) prev

/-- Charge one cell update per output index of each fill. Direction
enumeration, initialization and the work inside a cell are outside this count. -/
theorem witnessTable_cell_count (height : Nat) :
    let step := fill root e rows (directions root e)
    let run := sweep (fun (t : Vector Bool rows.length × Nat) => (step t.1, t.2 + rows.length))
      (Vector.replicate rows.length false, 0) height
    run = (witnessTable root e rows height, height * rows.length) := by
  induction height with
  | zero => simp [sweep, witnessTable]
  | succ h ih =>
    dsimp only at ih ⊢
    simp only [sweep, ih, Nat.succ_mul]
    rfl

/-- The locally admissible until loop from Preservation has no witness in
isolation. Adding a child that meets the goal admits a two-node branch. -/
example :
    let a : InputFormula 1 2 := .atom 0
    let b : InputFormula 1 2 := .atom 1
    let e := Eventuality.reach #v[true] a b
    let u := e.claim
    let row := (closure u).filter fun x => decide (x ∈ [a, .neg b, u, .next #v[true] u])
    survivesNext u row [row] = true ∧
      hasWitness u e [row] 0 = false ∧ hasWitness u e [row, [u,b]] 0 = true := by decide

/-- A grand-coalition negative always requires a failure of the invariant
on every relevant branch. -/
example :
    let a : InputFormula 1 1 := .atom 0
    let c := #v[true]
    let e := Eventuality.escape c a
    let row := [e.claim, a, .neg (.next c (.always c a))]
    hasWitness e.claim e [row] 0 = false ∧
      hasWitness e.claim e [row, [e.claim, .neg a]] 0 = true := by decide

end Eventuality
end ATL.TypeElimination.Voting
