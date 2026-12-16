import ATL.Complexity.IndexedBounds

/-! A row handle records the live length of two disjoint word banks.
The overlay describes their contents after construction. -/
namespace ATL.Complexity.MenuBanks
open ActiveMenus IndexMemory

structure Row where
  size : Nat
  player : Bank
  radix : Bank

abbrev Table := Nat → Row

def overlay (r : Row) (v : Array Entry) : Row :=
  ⟨v.size,fun j => if h : j < v.size then v[j].player else r.player j,
   fun j => if h : j < v.size then v[j].radix else r.radix j⟩

def append (r : Row) (i n : Nat) : Row :=
  ⟨r.size+1,put r.player r.size i,put r.radix r.size n⟩

theorem push (r : Row) (v : Array Entry) (x : Entry) :
    overlay r (v.push x) = append (overlay r v) x.player x.radix := by
  simp only [overlay,append,Array.size_push,Row.mk.injEq,true_and]
  constructor <;> funext j <;> by_cases e : j = v.size
  all_goals first
    | subst j; simp [put]
    | by_cases l : j < v.size
      · simp [put,e,l,Nat.lt_succ_of_lt l,Array.getElem_push]
      · simp [put,e,l,show ¬j < v.size+1 by omega]

theorem live (r : Row) (v : Array Entry) (j : Nat) (h : j < v.size) :
    (overlay r v).player j = v[j].player ∧ (overlay r v).radix j = v[j].radix := by
  simp [overlay,h]

theorem outside (r : Row) (v : Array Entry) (j : Nat) (h : v.size ≤ j) :
    (overlay r v).player j = r.player j ∧ (overlay r v).radix j = r.radix j := by
  simp [overlay,Nat.not_lt_of_le h]

def set (u : Table) (i : Nat) (r : Row) : Table := fun j => if j = i then r else u j

end ATL.Complexity.MenuBanks
