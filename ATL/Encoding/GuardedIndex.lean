import ATL.Encoding.GuardedSparseClock

/-! REP-005(2,5). A finite *supplied* inverse table gives a different
access model from an unindexed positional list. A probe reads one
optional position by direct address. This file proves realizability,
not a bound on building the table. The highest legal name may make
the direct-address representation very large. -/
namespace ATL.Encoding.Guarded.Sparse
open Compression

structure Index (m : Menu) where
  length : Block.Positive
  table : Array (Option Nat)
  arity : length = m.count
  correct : ∀ v, table[v]?.join = (lookup v m.names).out

namespace Index

private theorem le_sum {v : Nat} {xs : List Nat} (h : v ∈ xs) : v ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e|e
    · exact e.symm ▸ Nat.le_add_right _ _
    · exact Nat.le_trans (ih e) (Nat.le_add_left ..)

/-- Existence only. The compiler receives this information with
the input, and never invokes this constructor. -/
def direct (m : Menu) : Index m where
  length := m.count
  table := Array.ofFn fun i : Fin (m.names.sum+1) => (lookup i.val m.names).out
  arity := rfl
  correct v := by
    by_cases h : v < m.names.sum+1
    · rw [Array.getElem?_eq_getElem (by simpa using h)]
      simp
    · have a : v ∉ m.names := fun l => h (Nat.lt_succ_of_le (le_sum l))
      rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt h),(absent _ _).mpr a]
      rfl

variable {k p q : Nat} {r : Named k p q} (idx : ∀ a, Index (r.moves a))

/-- Index the player, read the address with bounds check, inspect
the option and write at most two guard nodes. -/
def replace (a : Fin k) (v : Nat) : Bill (Guard k) :=
  match (idx a).table[v]?.join with
  | some i => ⟨.atom a i,7⟩
  | none => ⟨.neg .top,7⟩

theorem same_atom (a : Fin k) (v : Nat) :
    (replace idx a v).out = (substitute r a v).out := by
  simp only [replace,substitute,(idx a).correct]
  cases (lookup v (r.moves a).names).out <;> rfl

theorem same_guard (g : Guard k) :
    (rewriteGuard (replace idx) g).out = (rewriteGuard (substitute r) g).out := by
  induction g <;> simp only [rewriteGuard,same_atom, *]

theorem same_rules (xs : Rules k q) :
    (rewriteRules (replace idx) xs).out = (rewriteRules (substitute r) xs).out := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨g,_⟩ := z
    simp only [rewriteRules,same_guard,ih]

def counts := batch fun a => (⟨(idx a).length,2⟩ : Bill Block.Positive)

theorem sizes : (counts idx).out = (lengths r).out := by
  simp only [counts,lengths,batch_out,measure_out,dims,Index.arity]

def package : Bill (FromATS.Entry k p q) :=
  let d := counts idx
  let t := rewriteProgram (replace idx) r.program
  ⟨⟨r.labels,d.out,by rw [sizes]; exact lengths_length r,t.out⟩,d.cost+t.cost+3⟩

theorem same_package : (package idx).out = (Sparse.package r).out := by
  simp only [package,Sparse.package,sizes,rewriteProgram,same_rules]

theorem charge : (package idx).cost ≤ 6*k+5+30*formulaSize r.program := by
  have b (a v) : (replace idx a v).cost ≤ 7 := by
    unfold replace
    split <;> exact Nat.le_refl _
  have f := rewriteProgram_cost (replace idx) r.program _ b
  have l := size_le r.program
  have e : (counts idx).cost = 6*k+2 := by
    simp only [counts,batch_cost,sum,List.map_const',List.sum_replicate_nat,List.length_finRange]
    omega
  simp only [package,e]
  omega

end Index
end ATL.Encoding.Guarded.Sparse
