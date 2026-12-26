import ATL.Complexity.ATSQueryMenu

/-! Direct CNF generation with an offset carried from one menu to
the next. The masks, row and individual player menus are available
by index. The tariff charges list operations and arithmetic on
indices. Its output is a list of clauses with numbered variables. -/
namespace ATL.Complexity.ATSQuery
open Encoding Encoding.Guarded ATSClauses.CNF

variable {k p q : Nat} (r : Listed.Row k p q)
    (c : Fin k → Bool) (u : Fin q → Bool)

def first (k j : Nat) (h : j ≤ k) : List (Fin k) :=
  (List.finRange j).map fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩

theorem first_succ (j : Nat) (h : j+1 ≤ k) :
    first k (j+1) h = first k j (Nat.le_of_succ_le h) ++ [⟨j,h⟩] := by
  rw [first,List.finRange_succ_last,List.map_append,List.map_map]
  rfl

theorem first_last (k : Nat) : first k k (Nat.le_refl k) = List.finRange k := by
  change (List.finRange k).map id = _
  rw [List.map_id]

structure Cursor (j : Nat) where
  offset : Nat
  known : offset = before r j
  emitted : Bill (Form (variables r))

/-- The extra advance charge includes reading the menu length
from the same traversal used in numbering its proposals. -/
def extend (j : Nat) (h : j < k) (s : Cursor r j) : Cursor r (j+1) :=
  let a : Fin k := ⟨j,h⟩
  let f := push r c a s.offset s.known s.emitted
  ⟨s.offset+(r.menus a).val,by rw [s.known]; exact (before_succ r a).symm,
    ⟨f.out,f.cost+2*(r.menus a).val+8⟩⟩

def cursor (tail : Bill (Form (variables r))) : (j : Nat) → j ≤ k → Cursor r j
  | 0,_ => ⟨0,rfl,tail⟩
  | j+1,h => extend r c j h (cursor tail j (Nat.le_of_succ_le h))

theorem cursor_spec (tail : Bill (Form (variables r))) (j : Nat) (h : j ≤ k) :
    let b := (cursor r c tail j h).emitted
    let as := first k j h
    b.out = as.reverse.flatMap (player r c) ++ tail.out ∧
    b.cost = tail.cost + 26*(as.map fun a => (r.menus a).val).sum +
      16*(as.map fun a => Listed.mass (r.moves a)).sum + 24*j := by
  dsimp only
  induction j with
  | zero =>
    simp [cursor,first]
  | succ j ih =>
    let s := cursor r c tail j (Nat.le_of_succ_le h)
    let a : Fin k := ⟨j,h⟩
    obtain ⟨e,g⟩ := push_spec r c a s.offset s.known s.emitted
    obtain ⟨eo,go⟩ := ih (Nat.le_of_succ_le h)
    unfold s a at e g
    simp only [cursor,extend,e,g,eo,go,first_succ,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.singleton_append,List.flatMap_cons,
      List.append_assoc,List.map_append,List.map_singleton,List.sum_append,
      List.sum_singleton,true_and]
    omega

/-- Only undesirable states receive a clause. The initial scan reads
all q mask entries, including the ones for omitted clauses. -/
def targets : Bill (Form (variables r)) :=
  let bs := bad u
  ⟨bs.map (prevent r),10*q+8+(12*k+8)*bs.length⟩

def write : Bill (Form (variables r)) :=
  (cursor r c (targets r u) k (Nat.le_refl k)).emitted

theorem write_out : (write r c u).out = formula r c u := by
  rw [write,(cursor_spec ..).1,first_last]
  rfl

theorem write_cost :
    (write r c u).cost = 10*q+8+(12*k+8)*(bad u).length +
      26*Listed.choices r.menus + 16*r.weight + 24*k := by
  rw [write,(cursor_spec ..).2,first_last]
  rfl

end ATL.Complexity.ATSQuery
