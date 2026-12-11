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

def claim : Eventuality n p → InputFormula n p
  | .reach c a b => .until c a b
  | .escape c a => .neg (.always c a)

def goal : Eventuality n p → InputFormula n p
  | .reach _ _ b => b
  | .escape _ a => opposite a

private def pending (e : Eventuality n p) (row : List (InputFormula n p)) : Bool :=
  match e with
  | .reach c a b => decide (a ∈ row ∧ .next c (.until c a b) ∈ row)
  | .escape c a => decide (.neg (.next c (.always c a)) ∈ row)

private def assignments (xs : List α) : (k : Nat) → List (Fin k → α)
  | 0 => [fun i => Fin.elim0 i]
  | k+1 => xs.flatMap fun x => (assignments xs k).map fun tail => Fin.cases x tail

private theorem covers_assignments (xs : List α) (all : ∀ x, x ∈ xs)
    (k : Nat) (f : Fin k → α) : f ∈ assignments xs k := by
  induction k with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ k ih =>
    exact List.mem_flatMap.mpr ⟨f 0, all _, List.mem_map.mpr
      ⟨fun i => f i.succ, ih _, funext (Fin.cases rfl fun _ => rfl)⟩⟩

private def alphabet (m : Nat) : List (Sum (Fin m) (Fin m)) :=
  (List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr

private def triggers (root : InputFormula n p) (e : Eventuality n p) (v : RootProfile root) : Bool :=
  let table := slots root
  (List.finRange table.length).any fun i =>
    match e with
    | .reach c a b => decide (table[i.val] = (c, .until c a b) ∧
        ∀ x : Fin n, c[x.val] = true → v x = .inl i)
    | .escape c a => decide (table[i.val] = (c, .always c a) ∧
        negativeMatch (fun j => table[j.val].1) v i)

private def directions (root : InputFormula n p) (e : Eventuality n p) :=
  (assignments (alphabet (slots root).length) n).filter (triggers root e)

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
      (∀ v ∈ directions root e, ∃ j : Fin rows.length,
        Matches root rows[i.val] rows[j.val] v ∧ Witness h j) → Witness (h+1) i

private def grow (prev : Fin rows.length → Bool) (i : Fin rows.length) : Bool :=
  let ds := directions root e
  decide (e.claim ∈ rows[i.val]) && (decide (e.goal ∈ rows[i.val]) ||
    (pending e rows[i.val] && !ds.isEmpty && ds.all fun v =>
      (List.finRange rows.length).any fun j => decide (Matches root rows[i.val] rows[j.val] v) && prev j))

def layer : Nat → Fin rows.length → Bool
  | 0 => fun _ => false
  | h+1 => grow root e rows (layer h)

theorem layer_correct (h : Nat) (i : Fin rows.length) :
    layer root e rows h i = true ↔ Witness root e rows h i := by
  induction h generalizing i with
  | zero => constructor <;> intro hyp <;> cases hyp
  | succ h ih =>
    simp only [layer, grow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', List.all_eq_true, List.any_eq_true, List.mem_finRange, true_and, ih]
    constructor
    · rintro ⟨hc, hg | ⟨⟨hp, hd⟩, kids⟩⟩
      · exact .leaf hc hg
      · exact .branch hc hp hd kids
    · intro w
      cases w with
      | leaf hc hg => exact ⟨hc, Or.inl hg⟩
      | branch hc hp hd kids => exact ⟨hc, Or.inr ⟨⟨hp,hd⟩,kids⟩⟩

private theorem liftWitness {h i} (w : Witness root e rows h i) :
    Witness root e rows (h+1) i := by
  induction h generalizing i with
  | zero => cases w
  | succ h ih =>
    cases w with
    | leaf hc hg => exact .leaf hc hg
    | branch hc hp hd kids =>
      refine .branch hc hp hd ?_
      intro v hv
      obtain ⟨j, hm, wj⟩ := kids v hv
      exact ⟨j, hm, ih wj⟩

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
        | branch hc hp hd kids =>
          refine .branch hc hp hd ?_
          intro v hv
          obtain ⟨t, hm, wt⟩ := kids v hv
          exact ⟨t, hm, ih t wt⟩
    exact (layer_correct ..).mpr (cap h i wh)

end Eventuality
end ATL.TypeElimination.Voting
