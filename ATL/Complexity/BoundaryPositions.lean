import ATL.Complexity.BoundarySeek

/-! The first row terminates the start index. For a final table the
first opcode takes the place of the following row mark. -/
namespace ATL.Complexity.BoundaryPositions
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView BoundaryBoard
variable (x : GameInput) (s : Fin x.states.val) (i : Nat) (st : List (Report x.states.val))
local notation "A" => WordAddress.start x s
local notation "B" => FieldDirectory.finish (GameStream.row true x s)
local notation "H" => ReadoutPrefix.pos x
local notation "R" => ReadoutPrefix.limit x
local notation "N" => List.length (encodeGame x)
local notation "G" => WindowAddress.base x s

open Block LabelAddress RowOrder

theorem first : RowLookup.first x s = R +
    (((List.finRange x.states.val).take s.val).map fun j => (x.rows j).size).sum := by
  simp only [RowLookup.first,LabelAddress.header,earlier,List.length_append,List.length_flatMap,
    GameRow.bits_length,positive,putHeader_length,index,putIndex_length,List.length_nil,
    ReadoutPrefix.limit,ReadoutPrefix.pos,GameHeaders.consumed]
  omega

theorem address : A = RowLookup.first x s+x.atoms.val+(WindowAddress.menu x s).length := by
  simp only [first,WordAddress.start,WordAddress.directoryBits,ReadoutPrefix.limit,
    ReadoutPrefix.pos,GameHeaders.consumed,WindowAddress.menu,FrameLayout.menus,
    seq_length,positive,putHeader_length,List.length_nil,Nat.add_zero]
  omega

theorem endEq : B = cut x (s.val+1) := by
  rw [RowOrder.step,← atRow]
  simp only [FieldDirectory.finish,FieldDirectory.addr,GameStream.row,address,
    GameRow.bits,List.length_append,Vector.length_toList,tableBlock_length,
    WindowAddress.menu,FrameLayout.menus]
  omega

theorem order (h : i ∈ ProgramIndex.startsAt x) :
    H < R ∧ R ≤ RowLookup.first x s ∧ RowLookup.first x s < A ∧ A < B ∧ B ≤ i ∧ i < N := by
  have a := DistanceStream.room x s
  have b := indexWidth_pos x.states.val
  have d := address x s
  have p := x.atoms.property
  have f : A < B := by
    have e := FieldDirectory.range (GameStream.row true x s) (show 0 < (GameStream.row true x s).count from entries_pos _)
    exact Nat.lt_of_lt_of_le e.1 e.2
  have g := ((OpPositions.ordered (ProgramIndex.data x).length (Instructions.code x.formula)).2 i h).1
  have m := mono x (show s.val+1 ≤ x.states.val from s.isLt)
  rw [endRows,← endEq] at m
  have l := (RemainingMarks.initial x).below i (List.mem_reverse.mpr h)
  have e := first x s
  unfold ReadoutPrefix.limit at *
  omega

theorem rowAt : RowOffsets.marks x R = true := by
  rw [RowOffsets.marked]
  exact ⟨⟨0,x.states.property⟩,by simp [first]⟩

theorem before (j : Int) (l : j < R) : RowOffsets.marks x j = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne,RowOffsets.marked]
  rintro ⟨t,rfl⟩
  rw [first] at l; omega

variable (a : Layer) (m : Tape 3) (p : Tape 72)
theorem last :
    endpoint (work x st a m p (B)) = true := by
  rw [BoundaryBoard.edge,endEq]
  by_cases h : s.val+1 < x.states.val
  · left; rw [RowOffsets.marked]
    exact ⟨⟨_,h⟩,by rw [atRow]⟩
  right; left
  rw [show s.val+1 = x.states.val by omega,endRows,ProgramIndex.startsAt]
  cases x.formula <;> simp [Instructions.code,OpPositions.starts]

theorem interior (j : Int) (l : RowLookup.first x s < j) (u : j < B) :
    endpoint (work x st a m p j) = false := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
  rw [endEq] at u
  have b := between x s n l u
  have g := mono x (show s.val+1 ≤ x.states.val from s.isLt)
  rw [endRows] at g
  have e := (ReadoutPrefix.cap x).2
  apply Bool.eq_false_iff.mpr
  rw [Ne,BoundaryBoard.edge]
  rintro (z|z|z)
  · simp [b] at z
  · have := ((OpPositions.ordered (ProgramIndex.data x).length (Instructions.code x.formula)).2 n z).1
    omega
  · omega

end ATL.Complexity.BoundaryPositions
