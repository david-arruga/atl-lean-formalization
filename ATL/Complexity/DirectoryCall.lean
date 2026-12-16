import ATL.Complexity.DirectoryFields

/-! A single selected row-start flag suffices. Read k to reach the label
count, consume labels, rewind and consume k complete unary menu fields. -/
namespace ATL.Complexity.DirectoryCall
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

open DirectoryFields
def input := work x st empty (change DirectoryFields.clear J MenuWindow.flag) blank
def middle := work x st empty (change (guard x s) U MenuWindow.flag) blank

abbrev labelPass := follow (follow BoundarySeek.rewind BoundarySeek.one) (DirectoryBridge.body false)
abbrev menuPass := follow BoundarySeek.rewind (DirectoryBridge.body true)
abbrev machine := follow labelPass menuPass

def cost (n : Nat) := (n+1)*(2*n+3)+3*n+9

theorem labelCall (h : i ∈ ProgramIndex.startsAt x) :
    ∃ t ≤ cost N, Call labelPass i (input x s st) t true i (middle x s st) := by
  obtain ⟨a,b,c,d,e,f⟩ := order x s i h
  have y := address x s
  have k : K+1 < J := by unfold ReadoutPrefix.pos GameHeaders.consumed at a; omega
  obtain ⟨w,z⟩ := DirectoryFields.head x
  let m := change DirectoryFields.clear J MenuWindow.flag
  have p := BoundarySeek.toZero x st empty m i f
  have g := cursor x st empty m (ret i)
  rw [z] at g
  obtain ⟨u,_⟩ := BoundarySeek.field _ _ _ _ g
  rw [Int.zero_add] at u
  obtain ⟨v,t⟩ := labelStart x s
  have l := labelSize x s
  have len : (encodeGame x).drop (K+1) = putHeader (labels x s).length w := by
    have f := putHeader_append K [] (putHeader P w)
    rw [List.nil_append] at f
    rw [z,l.1,f,← show (putHeader K []).length = K+1 by simp [putHeader_length],List.drop_left]
  obtain ⟨n,lt,q⟩ := DirectoryBridge.call x st i DirectoryFields.clear false
    (labels x s) (K+1) J w v len t (by
      intro word hw
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
      rfl) k (by omega) (by omega) (fun _ => nofun) (fun _ _ => rfl)
  rw [l.2,afterLabels] at q
  have bound := Nat.mul_le_mul_right (2*N+3) (show (labels x s).length+1 ≤ N+1 by omega)
  exact ⟨_,by unfold cost; omega,pass (pass p u) q⟩

theorem menuCall (h : i ∈ ProgramIndex.startsAt x) :
    ∃ t ≤ cost N, Call menuPass i (middle x s st) t true i (BoundaryCall.input x s st) := by
  obtain ⟨a,b,c,d,e,f⟩ := order x s i h
  have k : K+1 < J := by unfold ReadoutPrefix.pos GameHeaders.consumed at a; omega
  obtain ⟨w,z⟩ := DirectoryFields.head x
  have p := BoundarySeek.toZero x st empty (change (guard x s) U MenuWindow.flag) i f
  obtain ⟨v,t⟩ := menuStart x s
  have l := menuSize x s
  obtain ⟨n,lt,q⟩ := DirectoryBridge.call x st i (guard x s) true
    (menus x s) 0 U (putHeader P w) v (by rw [List.drop_zero,l.1,z]) t (menuValid x s)
    (by omega) (by omega) (by omega) (by
      intro j
      unfold DirectoryFields.guard change
      split <;> exact nofun) (by
        intro j le
        rw [DirectoryFields.guard,guardPos,change,if_neg (by omega)]; rfl)
  rw [l.2,afterMenus] at q
  have bound := Nat.mul_le_mul_right (2*N+3) (show (menus x s).length+1 ≤ N+1 by omega)
  exact ⟨_,by unfold cost; omega,pass p q⟩

theorem call (h : i ∈ ProgramIndex.startsAt x) :
    ∃ t ≤ 2*cost N, Call machine i (input x s st) t true i (BoundaryCall.input x s st) := by
  obtain ⟨a,b,c⟩ := labelCall x s i st h
  obtain ⟨d,e,f⟩ := menuCall x s i st h
  exact ⟨_,by omega,pass c f⟩

end ATL.Complexity.DirectoryCall
