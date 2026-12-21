import ATL.Encoding.ArrivalReuse

/-! Charges for all suffix layers and for moving validated successor
fields by take, drop and append. These are bit and record reservations. -/
namespace ATL.Encoding.Listed.Forward.Generate
open Slices

structure Work where
  layerBits : Nat
  layerRecords : Nat
  cutBits : Nat
  deriving Repr, DecidableEq

def work (y : Ready) : Work :=
  ⟨(y.batches.map fun t => t.layer.written).sum,
    (y.batches.map fun t => t.layer.records).sum,
    3*(y.batches.map fun t => t.row.dest.length).sum⟩

theorem charges (x : GameInput) :
    let t := work (ready (view x))
    let N := (encodeGame x).length
    t.layerBits ≤ N^3 ∧ t.layerRecords ≤ N^2 ∧ t.cutBits ≤ 3*N := by
  let N := (encodeGame x).length
  have fit := GameBounds.joint x
  have all (ss : List (State x)) :
      (ss.map fun s => (produce (x.rows s).menus).written).sum ≤
        x.players.val*((ss.map fun s => entries (x.rows s).menus).sum*N) ∧
      (ss.map fun s => (produce (x.rows s).menus).records).sum ≤
        (x.players.val+1)*(ss.map fun s => entries (x.rows s).menus).sum ∧
      (ss.map fun s => (strip (x.rows s)).dest.length).sum ≤
        (ss.map fun s => (x.rows s).size).sum := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      have h := written (x.rows s).menus
      rw [words] at h
      have c : choices (x.rows s).menus ≤ N := by
        have e := Direct.choices_fit x s
        simp only [choices,arity] at e
        exact e
      have b := Nat.le_trans h (Nat.mul_le_mul_left _
        (Nat.le_trans (ActionBits.storage _) (Nat.mul_le_mul_left _ c)))
      have a : (strip (x.rows s)).dest.length ≤ (x.rows s).size := by
        rw [strip,GameRow.size]
        simp only [tableBlock_length]
        exact Nat.le_add_left ..
      simp only [List.map_cons,List.sum_cons,Nat.add_mul _ _ N,Nat.mul_add x.players.val,
        Nat.mul_add (x.players.val+1),records]
      simp only [records] at ih
      exact ⟨Nat.add_le_add b ih.1,Nat.add_le_add (Cache.cells _) ih.2.1,
        Nat.add_le_add a ih.2.2⟩
  obtain ⟨a,b,c⟩ := all (List.finRange x.states.val)
  rw [← GameBounds.count_eq] at a b
  have q : x.game.transitionCount ≤ N := by unfold N; omega
  have k : x.players.val+1 ≤ N := by unfold N; omega
  have r : ((List.finRange x.states.val).map fun s => (x.rows s).size).sum ≤ N := by
    unfold N
    rw [encodeGame_length]
    omega
  simp only [work,ready,view,parts,List.map_map,Function.comp_def,prepare]
  rw [Nat.pow_succ _ 2,Nat.pow_two,Nat.mul_comm (_ * _)]
  exact ⟨Nat.le_trans a (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ q)),
    Nat.le_trans b (Nat.mul_le_mul k q),Nat.mul_le_mul_left _ (Nat.le_trans c r)⟩

end ATL.Encoding.Listed.Forward.Generate
