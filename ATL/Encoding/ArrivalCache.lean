import ATL.Encoding.ArrivalCursor

/-! One shared action-list enumeration for the destination directory
and all of a source state's proposals. -/
namespace ATL.Encoding.Listed.Forward.Cache
open Wire.Pull.Path
variable (x : GameInput) {u : Nat}

def results (s : State x) (fallback : Fin u) (b : Nat) (js : List Spine) (a : Player x) :=
  (List.finRange (x.game.moveCount s a)).map fun i => visit a.val i.val fallback b js

structure Batch (x : GameInput) (u : Nat) where
  destinations : List (State x)
  data : Row x.players.val x.atoms.val u
  generated : Nat
  reads : Nat

def batch (fallback : Fin u) (s : State x) : Batch x u :=
  let cache := build (x.rows s).menus
  let b := Direct.base x s
  let f := results x s fallback b cache.items
  let rs := Field.pack ((List.finRange x.players.val).map f) (by simp)
  { destinations := cache.items.map fun l => (x.rows s).next (vector _ l)
    data := {
      labels := (x.rows s).labels
      moves := fun a => (rs a).map Prod.fst
      positive := by
        intro a
        have h : rs = f := Field.pack_map _
        rw [h]
        simpa [f,results] using x.game.moves_pos s a }
    generated := cache.cells
    reads := ((List.finRange x.players.val).map fun a => ((rs a).map Prod.snd).sum).sum }

def work (s : State x) :=
  ((List.finRange x.players.val).map fun a =>
    x.game.moveCount s a * (entries (x.rows s).menus * (a.val+1))).sum

theorem results_eq (s : State x) (a : Player x) :
    results x s (Direct.first x) (Direct.base x s) (build (x.rows s).menus).items a =
      (List.finRange (x.game.moveCount s a)).map fun i =>
        (proposal x s a i, entries (x.rows s).menus*(a.val+1)) := by
  rw [results,order]
  apply List.map_congr_left
  intro i _
  rw [visit_eq (d := (x.rows s).menus) a i,fullProfiles_length]
  have h := congrArg Prod.fst (Direct.cell_eq x s a i)
  exact Prod.ext h rfl

theorem data_eq (s : State x) : (batch x (Direct.first x) s).data = row x s := by
  simp only [batch,Field.pack_map,results_eq,List.map_map,Function.comp_def,row]

theorem reads_eq (s : State x) : (batch x (Direct.first x) s).reads = work x s := by
  simp only [batch,Field.pack_map,results_eq,List.map_map,Function.comp_def,
    List.map_const',List.sum_replicate_nat,List.length_finRange,work]

theorem destinations_eq (s : State x) (fallback : Fin u) :
    (batch x fallback s).destinations =
      (fullProfiles (x.rows s).menus).map (x.rows s).next := by
  simp only [batch,order,List.map_map,Function.comp_def,vector_eq]

theorem read_bound (s : State x) : work x s ≤ x.players.val * Direct.testsAt x s := by
  rw [Direct.exact_tests,work,choices]
  simp only [arity]
  generalize List.finRange x.players.val = as
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_add x.players.val]
    apply Nat.add_le_add _ ih
    rw [← Nat.mul_assoc,Nat.mul_comm x.players.val]
    exact Nat.mul_le_mul_left _ a.isLt

end ATL.Encoding.Listed.Forward.Cache
