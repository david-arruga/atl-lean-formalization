import ATL.Complexity.ImplicitComplete
import ATL.Complexity.ATSCellComplete

/-! Share the suffix addresses with listed games. Every guarded row pays for both blocks independently. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
abbrev Source := Wire.Query
abbrev Tree (s : Source) := InputFormula s.players.val s.atoms.val
abbrev Mask (s : Source) := Vector Bool s.players.val
abbrev View {X : Type} (C : Context X) (s : X → Source) :=
  Access.Frame C (fun x => (s x).toInput) (fun x => putTree (s x).formula [])
def wire (s : Source) := Wire.encode s
def rad (s : Source) := base (wire s)
def width (s : Source) := s.states.val
def size (s : Source) := (putTree s.formula []).length

theorem width_lt (s : Source) : width s < rad s := by
  unfold width rad base wire Wire.encode Wire.frame
  simp only [List.length_append,Listed.Field.positive,Block.positive,putHeader_length]
  omega

theorem size_lt (s : Source) : size s < rad s := by
  unfold size rad base wire Wire.encode
  rw [List.length_append]
  omega

theorem fitsAt (x : Wire.Query) (i : Fin x.states.val) :
    Listed.choices (x.rows i).menus ≤ (Wire.encode x).length+2 := by
  let f := fun t => (Wire.row x.players.val x.atoms.val x.states.val x.atoms.property).bits (x.rows t)
  have h : (f i).length ≤ ((List.finRange x.states.val).flatMap f).length := by
    obtain ⟨l,r,a⟩ := List.append_of_mem (List.mem_finRange i)
    rw [a,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append]
    omega
  have e : Listed.choices (x.rows i).menus ≤ (f i).length :=
    row_size _ x.atoms.property
  unfold Wire.encode Wire.frame
  simp only [List.length_append]
  change _ ≤ _ + (_ + (_ + (_ + ((List.finRange x.states.val).flatMap f).length))) + _ + 2
  omega


def Both (n : Nat) (P : Word → Word → Prop) :=
  ∃ x : Word, x.length = n ∧ ∀ y : Word, y.length = n → P x y

theorem fixed (n : Nat) (p : Prop) : Both n (fun _ _ => p) ↔ p := by
  constructor
  · rintro ⟨x,l,h⟩; exact h x l
  · exact fun h => ⟨List.replicate n false,List.length_replicate,fun _ _ => h⟩

end ATL.Complexity.Implicit.Cells
