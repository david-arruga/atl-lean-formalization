import ATL.Encoding.ArrivalLayerCost

/-! A uniform simulation budget computed from the original word length.
On an accepted game the bound pays for the sum over all rows. -/
namespace ATL.Encoding.Listed.Forward.Layer
open Slices

def budget (N : Nat) := 30*N^3 + 15*N^2 + 3*N

def total (x : GameInput) :=
  ((List.finRange x.states.val).map fun s => time (x.rows s).menus).sum

theorem input_le (r : GameRow k p q) : (MenuControl.input r.menus).length ≤ r.size := by
  simp only [MenuControl.input,Block.seq_length,Block.positive,putHeader_length,
    List.length_nil,Nat.add_zero,GameRow.size]
  omega

theorem aggregate (x : GameInput) : total x ≤ budget (encodeGame x).length := by
  let d := fun s => (x.rows s).menus
  have bound (ss : List (Forward.State x)) :
      (ss.map fun s => time (d s)).sum ≤
      (ss.map fun s => (x.rows s).size).sum + 2*ss.length +
      15*(2*(ss.map fun s => (Generate.produce (d s)).written).sum +
        (ss.map fun s => (Generate.produce (d s)).records).sum) := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      have a := layers (d s)
      have b : (MenuControl.input (d s)).length ≤ (x.rows s).size := input_le _
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [time]
      omega
  have b := bound (List.finRange x.states.val)
  rw [List.length_finRange] at b
  obtain ⟨p,r,_⟩ := Generate.charges x
  simp only [Generate.work,Generate.ready,view,parts,List.map_map,Function.comp_def,
    Generate.prepare,strip] at p r
  have h : ((List.finRange x.states.val).map fun s => (x.rows s).size).sum ≤
      (encodeGame x).length := by rw [encodeGame_length]; omega
  have f := (GameBounds.decoded (decodeGame_encode x)).states
  unfold d at b
  unfold total budget
  omega

theorem single (x : GameInput) (s : Forward.State x) :
    time (x.rows s).menus ≤ budget (encodeGame x).length :=
  Nat.le_trans (GameBounds.one_le_sum _ (fun j => time (x.rows j).menus)
    (List.mem_finRange s)) (aggregate x)

def compute (N : Nat) (s : Word) := (Local.execute prog (budget N) (boot s)).data.right

theorem result (x : GameInput) (s : Forward.State x) :
    compute (encodeGame x).length (MenuControl.input (x.rows s).menus) =
      stream (ActionBits.store (x.rows s).menus) := by
  rw [compute,Local.agrees,Local.extend _ (generated _) rfl (single x s)]
  rfl

end ATL.Encoding.Listed.Forward.Layer
