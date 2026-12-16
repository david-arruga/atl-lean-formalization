import ATL.Complexity.SparseWork

/-! Indexed input already contains the successor arrays in joint-profile
order. Only the specification constructs these arrays from functions.
Preparation reads each dense menu once and keeps the original arrays. -/
namespace ATL.Complexity.SharedTable
open Encoding
variable {k q p : Nat}

structure Dense (k q p : Nat) where
  menus : Vector (Vector Block.Positive k) q
  labels : Vector (Vector Bool p) q
  targets : Vector (Array (Fin q)) q

structure Table (q p : Nat) where
  active : Vector (List ActiveMenus.Entry) q
  labels : Vector (Vector Bool p) q
  targets : Vector (Array (Fin q)) q

def prepare (d : Dense k q p) : Table q p :=
  ⟨d.menus.map (fun v => ActiveMenus.directory (fun i : Fin k => v[i.val]) 0),d.labels,d.targets⟩

variable (x : GameInput)
local notation "Q" => x.states.val
def dense : Dense x.players.val Q x.atoms.val :=
  ⟨Vector.ofFn (fun s => Vector.ofFn (x.rows s).menus),
    Vector.ofFn (fun s => (x.rows s).labels),
    Vector.ofFn (fun s => ((x.game.jointProfiles s).map (x.game.transition s)).toArray)⟩

abbrev spec := prepare (dense x)

theorem active (s : Fin Q) : (spec x).active[s.val] =
    ActiveMenus.directory (ProposalMove.menus x.game s) 0 := by
  simp only [spec,prepare,dense,Vector.getElem_map,Vector.getElem_ofFn,Fin.eta]
  rfl

theorem labels (s : Fin Q) : (spec x).labels[s.val] = (x.rows s).labels := by
  simp [spec,prepare,dense]

theorem targets (s : Fin Q) : (spec x).targets[s.val] =
    ((x.game.jointProfiles s).map (x.game.transition s)).toArray := by
  simp [spec,prepare,dense]

theorem length (s : Fin Q) : (spec x).targets[s.val].size =
    entries (ProposalMove.menus x.game s) := by
  rw [targets,List.size_toArray,List.length_map,FiniteCGS.length_jointProfiles]
  exact GameBounds.product_eq _

theorem cell (s : Fin Q) (j : Joint (x.rows s).menus) :
    (spec x).targets[s.val][ProfileRank.rank (x.rows s).menus j]? =
      some (x.game.transition s j) := by
  rw [targets]
  change ((fullProfiles (x.rows s).menus).map (fun u : Joint (x.rows s).menus => x.game.transition s u)).toArray[_]? = _
  simp [List.getElem?_map,ProfileRank.at_rank]

end ATL.Complexity.SharedTable
