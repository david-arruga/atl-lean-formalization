import ATL.Complexity.DenseTrace

/-! Recover the volume and every reversed directory from indexed
input. Labels and successor arrays remain shared. -/
namespace ATL.Complexity.DenseSetup
open Encoding ActiveMenus SharedTable WordPath DenseMachine DenseTrace EndpointDirectory
variable {k q p : Nat}

theorem radix (d : Menus k) (i : Fin k) : (d i).val ≤ entries d := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [entries]
    cases i using Fin.cases with
    | zero => exact Nat.le_mul_of_pos_left _ (entries_pos _)
    | succ i =>
      exact Nat.le_trans (ih (tailMenus d) i) (Nat.le_mul_of_pos_right _ (d 0).property)

def setup (d : Dense k q p) : Option (Nat × Data q p) :=
  match execute (machine d) (q*(k+2)+1) start with
  | .done a =>
    if h : a.rows.size = q then some (a.m,⟨⟨a.rows,h⟩,d.labels,d.targets⟩) else none
  | _ => none

theorem dirs (d : Dense k q p) :
    ((List.finRange q).map (row d)).toArray = (pack (DirectoryScan.compile d)).dirs.toArray := by
  apply Array.ext
  · simp
  · intro j h h'
    simp [pack,DirectoryScan.compile,row]

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val
local notation "M" => x.game.transitionCount
local notation "D" => dense x

theorem total : count (D) (List.finRange Q) = M := by
  rw [count,GameBounds.count_eq]
  congr 1
  apply List.map_congr_left
  intro s _
  exact SharedTable.length x s

theorem path :
    Path (machine D) (M+K) start (Q*(K+2)+1)
      (.done ⟨(pack (spec x)).dirs.toArray,M⟩) := by
  have sm := DenseArena.states x.game
  have h := rows D (B := M+K) (by omega) (by omega)
    (by intro s i
        simp only [dense,Vector.getElem_ofFn,Fin.eta]
        exact Nat.le_trans (radix _ _) (Nat.le_trans (GameBounds.local_entries x s) (by omega)))
    (List.finRange Q) ⟨Array.emptyWithCapacity Q,0⟩
    (by simp [total]) (by simp) (by simp)
  simp only [List.length_finRange,total,Nat.zero_add] at h
  rw [show (Array.emptyWithCapacity Q : Array (Array Entry)).toList = [] from rfl,
    List.nil_append,dirs,DirectoryScan.eq] at h
  exact h

theorem correct : setup D = some (M,pack (spec x)) := by
  rw [setup,stops (path x) rfl (Nat.le_refl _)]
  simp [pack,spec,prepare]

def run (d : Dense k q p) (u : IndexKernel.Input) (f : InputFormula k p) :=
  (setup d).bind fun z => EndpointSchedule.run z.2 z.1 u (SharedSchedule.emit f []) []

theorem agreement (u : IndexKernel.Input) (f : InputFormula K x.atoms.val) :
    run D u f = some [SparseEval.eval x f] := by
  rw [run,correct]
  have h := EndpointSchedule.agreement u x f
  rwa [EndpointSchedule.execute,DirectoryScan.eq] at h

end ATL.Complexity.DenseSetup
