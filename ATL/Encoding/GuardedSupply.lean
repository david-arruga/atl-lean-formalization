import ATL.Encoding.GuardedBoundary
import ATL.Completeness.MoveTable

/-! A root with binary choices and one absorbing location for every
valuation. The root is separate, so its label can be chosen freely.
Count one table entry per joint move and one unit per location. -/
namespace ATL.Encoding.Guarded.Cube
open MoveTable Block

def root (k : Nat) : GameRow k k (2^k+1) where
  labels := Vector.replicate k false
  menus _ := ⟨2,by decide⟩
  next j := (childIndex (k := 2) j).succ

def leaf {k : Nat} (i : Fin (2^k)) : GameRow k k (2^k+1) where
  labels := Vector.ofFn fun a => profileOfIndex (k := 2) (by decide) i a == 1
  menus _ := ⟨1,by decide⟩
  next _ := i.succ

def rows (k : Nat) : Fin (2^k+1) → GameRow k k (2^k+1) :=
  Fin.cases (root k) leaf

theorem repeated (k : Nat) (d : Positive) :
    entries (k := k) (fun _ => d) = d.val^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [entries,Nat.pow_succ]
    exact congrArg (· * d.val) ih

theorem mass (k : Nat) :
    2^k+1 + sum (fun i => entries ((rows k i).menus)) = 3*2^k+1 := by
  have x : entries ((rows k 0).menus) = 2^k := repeated k ⟨2,by decide⟩
  have y (i : Fin (2^k)) : entries ((rows k i.succ).menus) = 1 := by
    rw [rows,Fin.cases_succ]
    change entries (k := k) (fun _ => (⟨1,by decide⟩ : Positive)) = 1
    rw [repeated]
    exact Nat.one_pow _
  rw [sum,List.finRange_succ,List.map_cons,List.sum_cons,x,List.map_map]
  simp only [Function.comp_def,y,List.map_const',List.sum_replicate_nat,List.length_finRange]
  omega

theorem label (k : Nat) (j : Fin k → Fin 2) (a : Fin k) :
    (rows k (childIndex j).succ).labels[a.val] = (j a == 1) := by
  simp [rows,leaf,profile_index]

theorem forces (k : Nat) (hk : 0 < k) (a : Fin k) (b : Bool) :
    (game hk (rows k)).toModel.cpre
      (fun i => i = a) (fun u => (rows k u).labels[a.val] = b) 0 := by
  let x : Fin 2 := if b then 1 else 0
  refine ⟨fun _ _ => x,?_⟩
  intro j h
  refine (label k j a).trans ?_
  have e : (j a : Fin 2) = x := h a rfl
  refine (congrArg (fun y : Fin 2 => y == 1) e).trans ?_
  cases b <;> rfl

end ATL.Encoding.Guarded.Cube
