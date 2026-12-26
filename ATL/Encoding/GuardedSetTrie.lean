import ATL.Encoding.GuardedChoicesGame

/-! Billed normalization of listed proposals. One scan computes both
the increasing support and its membership bits. A persistent binary
trie tests and inserts that bit string in a single traversal. A new
trie is built separately for each state and each player. -/
namespace ATL.Encoding.Guarded.FromATS.Canonical

inductive Trie
  | empty
  | node (mark : Bool) (zero one : Trie)

namespace Trie

def parts : Trie → Bool × Trie × Trie
  | .empty => (false,.empty,.empty)
  | .node m l r => (m,l,r)

def has : List Bool → Trie → Bool
  | [], t => t.parts.1
  | false :: bs, t => has bs t.parts.2.1
  | true :: bs, t => has bs t.parts.2.2

/-- Return the old membership bit and the updated trie. Six units
cover the list and trie inspections, the two pairs in parts, a node
and the returned pair. Reserve two more for branching on a bit and
following the chosen child. The other subtree stays shared. -/
def put : List Bool → Trie → Bill (Bool × Trie)
  | [], t =>
    let p := t.parts
    ⟨(p.1,.node true p.2.1 p.2.2),6⟩
  | false :: bs, t =>
    let p := t.parts
    let u := put bs p.2.1
    ⟨(u.out.1,.node p.1 u.out.2 p.2.2),u.cost+8⟩
  | true :: bs, t =>
    let p := t.parts
    let u := put bs p.2.2
    ⟨(u.out.1,.node p.1 p.2.1 u.out.2),u.cost+8⟩

theorem absent (bs : List Bool) : has bs .empty = false := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp only [has,parts,ih]

theorem previous (bs : List Bool) (t : Trie) : (put bs t).out.1 = has bs t := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih => cases b <;> simp only [has,put,ih]

theorem updated (bs cs : List Bool) (t : Trie) :
    has cs (put bs t).out.2 = true ↔ cs = bs ∨ has cs t = true := by
  induction bs generalizing cs t with
  | nil =>
    cases cs with
    | nil => simp [has,put,parts]
    | cons c cs => cases c <;> simp [has,put,parts]
  | cons b bs ih =>
    cases cs with
    | nil => cases b <;> simp [has,put,parts]
    | cons c cs => cases b <;> cases c <;> simp [has,put,parts,ih]

theorem put_cost (bs : List Bool) (t : Trie) :
    (put bs t).cost = 8*bs.length+6 := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih => cases b <;> simp only [put,ih,List.length_cons] <;> omega
end Trie

variable {q : Nat}

def key (x : List (Fin q)) := (List.finRange q).map fun t => decide (t ∈ x)

theorem key_eq (x y : List (Fin q)) :
    key x = key y ↔ Listed.Sets.support x = Listed.Sets.support y := by
  rw [key,key,List.map_inj_left,Listed.Sets.same]
  simp [List.mem_finRange]

/-- Each target uses the same full probe as the guard compiler. The
five additional units cover the target list inspection, condition,
up to two cons cells and pairing the bit string with the support. -/
def scan (x : List (Fin q)) : List (Fin q) → Bill (List Bool × List (Fin q))
  | [] => ⟨([],[]),2⟩
  | t :: ts =>
    let b := Listed.probe t x
    let ys := scan x ts
    ⟨(b.1 :: ys.out.1,if b.1 then t :: ys.out.2 else ys.out.2),3*b.2+ys.cost+5⟩

theorem scan_out (x ts : List (Fin q)) :
    (scan x ts).out = (ts.map fun t => decide (t ∈ x),ts.filter fun t => decide (t ∈ x)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h : (Listed.probe t x).1 = decide (t ∈ x) := by
      exact Bool.eq_iff_iff.mpr (by simp [Listed.probe_spec])
    simp only [scan,ih,List.map_cons,List.filter_cons,h]

theorem scan_cost (x ts : List (Fin q)) :
    (scan x ts).cost = ts.length*(3*x.length+8)+2 := by
  induction ts with
  | nil => simp [scan]
  | cons t ts ih =>
    simp only [scan,Listed.probe_cost,ih,List.length_cons,Nat.succ_mul]
    omega

/-- Generate the target indices afresh for each proposal. -/
def inspect (x : List (Fin q)) : Bill (List Bool × List (Fin q)) :=
  let ids := indices q
  let ys := scan x ids.out
  ⟨ys.out,ids.cost+ys.cost⟩

theorem inspect_out (x : List (Fin q)) :
    (inspect x).out = (key x,Listed.Sets.support x) := by
  simp only [inspect,indices_spec,scan_out,key,Listed.Sets.support]

theorem inspect_cost (x : List (Fin q)) :
    (inspect x).cost = q*(3*x.length+11)+3 := by
  simp only [inspect,indices_spec,scan_cost,List.length_finRange,Nat.mul_add,Nat.mul_comm q 8,
    Nat.mul_comm q 11]
  omega

end ATL.Encoding.Guarded.FromATS.Canonical
