import ATL.Complexity.ClaimSize

/-! A two-player row with one inactive player is ordered by the owner's
action alone. Projection retains one occurrence per move, even at sinks. -/
namespace ATL.Encoding

private theorem singleton_range {m : Nat} (h : m = 1) :
    List.finRange m = [⟨0,by omega⟩] := by subst m; rfl

private theorem flat_id {α : Type} (l : List α) : l.flatMap (fun x => [x]) = l := by
  induction l <;> simp [*]

theorem owner_order (d : Menus 2) (o : Fin 2)
    (inactive : ∀ b, b ≠ o → (d b).val = 1) :
    (fullProfiles d).map (fun j => j o) = List.finRange (d o).val := by
  have two : o = 0 ∨ o = 1 := by omega
  rw [fullProfiles_succ, fullProfiles_succ]
  have zero : fullProfiles (tailMenus (tailMenus d)) = [fun i => Fin.elim0 i] := rfl
  rw [zero]
  rcases two with rfl | rfl
  · rw [singleton_range (m := (tailMenus d 0).val) (inactive 1 (by decide))]
    simp [joinMove, List.map_flatMap]
    exact flat_id (List.finRange (d 0).val)
  · rw [singleton_range (inactive 0 (by decide))]
    simp [joinMove, List.map_flatMap]
    exact flat_id (List.finRange (d 1).val)

end ATL.Encoding

namespace ATL.Complexity.ClaimGame
open Encoding Circular

variable {n a H : Nat} (M : Machine n a) (G : Board n a H)

abbrev StateId (n a H : Nat) := Fin (stateCount n a H)

def ownerCount (s : Node n a H) := moves s (owner s)

theorem ownerCount_eq (s : Node n a H) : ownerCount s = menu s := by
  simp [ownerCount,moves]

/-- Compute one successor without constructing any joint profiles. -/
def target (s : Node n a H) (u : Fin (ownerCount s)) : StateId n a H :=
  (states n a H).encode (step M G s ((actions s (owner s)).decode u rfl))

theorem row_targets (j : StateId n a H) :
    let s := (states n a H).decode j
    let row := (input M G).rows j
    (tableBlock (stateCount n a H) row.menus).bits row.next =
      (List.finRange (ownerCount s)).flatMap fun u => putIndex (target M G s u) [] := by
  let s := (states n a H).decode j
  let d : Menus 2 := fun p => ⟨moves s p,(numbered M G).moves_pos j p⟩
  have order := owner_order d (owner s) (fun _ h => if_neg h)
  change (tableBlock (stateCount n a H) d).bits (fun f : Joint d => target M G s (f (owner s))) =
    (List.finRange (d (owner s)).val).flatMap (fun u => putIndex (target M G s u) [])
  rw [tableBlock_order, ← order]
  exact (List.flatMap_map (fun j : Joint d => j (owner s)) (fun u => putIndex (target M G s u) []) (fullProfiles d)).symm

theorem row_fields (j : StateId n a H) :
    let s := (states n a H).decode j
    ((input M G).rows j).bits =
      [decide (s = .win)] ++ (putHeader (moves s 0) [] ++ putHeader (moves s 1) []) ++
        (List.finRange (ownerCount s)).flatMap (fun u => putIndex (target M G s u) []) := by
  dsimp only
  unfold GameRow.bits
  rw [← row_targets M G j]
  congr 1
  congr 1
  · let s := (states n a H).decode j
    change putHeader (moves s 0) [] ++ (putHeader (moves s 1) [] ++ []) = _
    rw [List.append_nil]

end ATL.Complexity.ClaimGame
