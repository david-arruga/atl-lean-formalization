import ATL.Complexity.TableBudget

/-! Indexed preparation by a dense row scan. Each step reads one
absolute player index. The specification's nested tail functions are
absent from the executable code. Labels and endpoints are retained. -/
namespace ATL.Complexity.DirectoryScan
open Encoding
variable {k q p : Nat}
open SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val

open ActiveMenus

def keep (j : Nat) (r : Block.Positive) : Option Entry :=
  if h : 2 ≤ r.val then some ⟨j,r.val,h⟩ else none

def scan (v : Vector Block.Positive k) :=
  (List.finRange k).filterMap fun i => keep i.val v[i.val]

theorem same (d : Menus k) (b : Nat) :
    (List.finRange k).filterMap (fun i => keep (b+i.val) (d i)) = directory d b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ,List.filterMap_cons,List.filterMap_map,directory]
    have eq : (fun i => keep (b+i.val) (d i)) ∘ (Fin.succ : Fin k → Fin (k+1)) =
        fun i => keep (b+1+i.val) (tailMenus d i) := by
      funext i; simp [tailMenus,Nat.add_assoc,Nat.add_comm 1]
    rw [eq,ih]
    simp only [keep,Fin.val_zero,Nat.add_zero]
    by_cases h : 2 ≤ (d 0).val <;> simp [h]

theorem row (v : Vector Block.Positive k) :
    scan v = directory (fun i : Fin k => v[i.val]) 0 := by
  simpa only [scan,Nat.zero_add] using same (fun i : Fin k => v[i.val]) 0

def compile (u : Dense k q p) : Table q p := ⟨u.menus.map scan,u.labels,u.targets⟩

theorem eq (u : Dense k q p) : compile u = prepare u := by
  unfold compile prepare
  rw [show (scan (k := k)) = fun v => directory (fun i : Fin k => v[i.val]) 0 from funext row]

def decisions (u : Dense k q p) :=
  (u.menus.toList.map (fun _ => (List.finRange k).length)).sum

theorem tests (u : Dense k q p) : decisions u = q*k := by
  have h (l : List (Vector Block.Positive k)) :
      (l.map (fun _ => (List.finRange k).length)).sum = l.length*k := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,List.length_finRange,
        Nat.add_comm]
  rw [decisions,h,Vector.length_toList]

def run (u : Dense k q p) (f : InputFormula k p) :=
  let d := compile u
  WordEval.eval d f

theorem semantic (f : InputFormula K x.atoms.val) (s : Fin Q) :
    (run (dense x) f)[s.val] = true ↔ x.game.toModel.Satisfies f.decode s := by
  rw [run,eq]
  exact WordEval.semantic x f s

end ATL.Complexity.DirectoryScan
