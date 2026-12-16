import ATL.Complexity.DirectoryBridge

/-! The two lists consumed by the row cursor are consecutive slices of
the encoded input. The first is cut into singletons and the second into
positive unary menu fields. -/
namespace ATL.Complexity.DirectoryFields
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView BoundaryBoard
variable (x : GameInput) (s : Fin x.states.val) (i : Nat) (st : List (Report x.states.val))
local notation "A" => WordAddress.start x s
local notation "B" => FieldDirectory.finish (GameStream.row true x s)
local notation "H" => ReadoutPrefix.pos x
local notation "R" => ReadoutPrefix.limit x
local notation "N" => List.length (encodeGame x)
local notation "G" => WindowAddress.base x s
open Block DecisionSeq BoundaryPositions DirectoryCursor
local notation "K" => x.players.val
local notation "P" => x.atoms.val
local notation "J" => RowLookup.first x s
local notation "U" => (J+P)

def labels := (x.rows s).labels.toList.map (fun b => [b])
def menus := (List.finRange K).map (fun j => positive.bits ((x.rows s).menus j))

theorem labelBits : (labels x s).flatten = (x.rows s).labels.toList := by
  unfold labels; induction (x.rows s).labels.toList <;> simp_all

theorem menuBits : (menus x s).flatten = WindowAddress.menu x s := by
  rw [menus,WindowAddress.menu,FrameLayout.menus,seq_bits,List.flatMap_def]

theorem labelSize : (labels x s).length = P ∧ (labels x s).flatten.length = P := by
  rw [labelBits]; simp [labels]

theorem menuSize : (menus x s).length = K ∧ U+(menus x s).flatten.length = A := by
  rw [menuBits,← address x s]
  simp [menus]

theorem menuValid : ∀ w ∈ menus x s, DirectoryRound.Valid true w := by
  intro w h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  have g := ((x.rows s).menus j).property
  exact ⟨((x.rows s).menus j).val-1,by
    rw [Nat.sub_add_cancel g]; rfl⟩

theorem labelStart :
    ∃ v, (encodeGame x).drop (J) = (labels x s).flatten ++ v := by
  obtain ⟨w,e⟩ := LabelAddress.row x s
  rw [ProgramIndex.split,e,RowLookup.first,List.append_assoc _ (_ ++ w),List.drop_left,labelBits]
  exact ⟨_,List.append_assoc ..⟩

theorem menuStart :
    ∃ v, (encodeGame x).drop (U) = (menus x s).flatten ++ v := by
  obtain ⟨a,b,e,l⟩ := WindowAddress.locate x s
  have y := address x s
  unfold WindowAddress.base at l
  rw [show U = a.length by omega,e,List.drop_left,menuBits]
  exact ⟨_,rfl⟩

theorem head :
    ∃ w, encodeGame x = putHeader K (putHeader P w) := by
  have e : encodeGame x = GameHeaders.bits x.players x.atoms x.states
      (GameHeaders.suffixWord x) := rfl
  rw [e]
  simp only [GameHeaders.bits,positive,← putHeader_append,List.nil_append]
  exact ⟨_,rfl⟩

def clear : Tape 3 := fun _ => .blank
def guard := change clear (G) MenuCarry.guardCell

theorem guardPos : G = ((U : Nat) : Int)-1 := by
  unfold WindowAddress.base
  have := address x s
  omega

theorem afterLabels :
    DirectoryBridge.after false clear (U) = change (guard x s) (U) MenuWindow.flag := by
  funext k
  simp only [DirectoryBridge.after,Bool.false_eq_true,if_false,guard,guardPos,change]
  by_cases e : k = ((U : Nat) : Int)
  · simp [e]; omega
  simp only [if_neg e, if_neg (show k ≠ (J : Int)+P by omega)]

theorem afterMenus :
    DirectoryBridge.after true (guard x s) A = QueryCleanup.emptyMarks x s := by
  have g : G < A := by unfold WindowAddress.base; omega
  funext k
  by_cases h : k = A
  · subst k
    simp [DirectoryBridge.after,change,QueryCleanup.emptyMarks,MenuWindow.layout,
      show (A : Int) ≠ G by omega]
  simp [DirectoryBridge.after,change,guard,clear,QueryCleanup.emptyMarks,MenuWindow.layout,
    h,Machine.initialTape]

end ATL.Complexity.DirectoryFields
