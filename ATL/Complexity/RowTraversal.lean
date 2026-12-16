import ATL.Complexity.RowSelect

/-! Three restoring navigation contracts for the physical row query.
Selection success is independent of the truth value at that row. -/
namespace ATL.Complexity.RowTraversal
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView BoundaryBoard
variable (x : GameInput) (s : Fin x.states.val) (i : Nat) (st : List (Report x.states.val))
local notation "A" => WordAddress.start x s
local notation "B" => FieldDirectory.finish (GameStream.row true x s)
local notation "H" => ReadoutPrefix.pos x
local notation "R" => ReadoutPrefix.limit x
local notation "N" => List.length (encodeGame x)
local notation "G" => WindowAddress.base x s
local notation "J" => RowLookup.first x s
local notation "V" => DirectoryCall.input x s st
local notation "Z" => WorkReset.clean x st
local notation "L" => HitField.top x.states.val

open ReturnPins RowSelect

theorem reach (last : Bool) (u : Nat) (l : J < u) (b : u ≤ i) (h : i < N)
    (miss : ∀ k : Int, J < k → k < u → RowOffsets.marks x k = false) :
    Path (machine last) ⟨2,(u : Int)-1,tape (single i) (Z)⟩ (u-J+(i-J))
      ⟨5,i,ReturnPins.input x s st⟩ := by
  have p := scan x i st last u J (by omega) (by omega) (by omega) miss
  have a : Path (machine last) ⟨2,J,tape (single i) (Z)⟩ 1
      ⟨3,(J : Int)+1,tape (single i) (V)⟩ := by
    apply write (m := .right) rfl
    · have r : row (Z J) = true := by
        simp only [row,WorkReset.clean,tape,unpack,IndexedAtom.layoutAt,RowTrack.tape,RowTrack.unpack]
        exact (RowOffsets.marked ..).mpr ⟨s,rfl⟩
      simp [RowSelect.machine,tape,unpack,r,restore]
    · intro k ne; simp [tape,same x s st k ne]
  have z := back i last true (V) ((J : Int)+1) (by omega)
  rw [show u-J+(i-J) = ((u : Int)-1-J).toNat+1+(((i : Int)-(J+1 : Int)).toNat+1) by omega]
  exact join (join p a) z

theorem last (h : i ∈ ProgramIndex.startsAt x) (e : s.val+1 = x.states.val) :
    Call (machine true) i (clean x st) (2*(i-J)+1) true i (ReturnPins.input x s st) := by
  obtain ⟨_,_,a,b,d,f⟩ := BoundaryPositions.order x s i h
  have p := pin i true (Z)
  have z := reach x s i st true i (by omega) (by omega) f (by
    intro k l _
    apply Bool.eq_false_iff.mpr
    rw [Ne,RowOffsets.marked]
    rintro ⟨v,rfl⟩
    have g := RowOrder.mono x (show v.val ≤ s.val by omega)
    rw [← RowOrder.atRow,← RowOrder.atRow] at g
    omega)
  rw [show 2*(i-J)+1 = 1+(i-J+(i-J)) by omega]
  exact ⟨5,join p z,rfl⟩

theorem previous (h : i ∈ ProgramIndex.startsAt x) (t : Fin x.states.val) (e : t.val+1 = s.val) :
    Call (machine false) i (ReturnPins.input x s st) (2*(i-RowLookup.first x t)+1)
      true i (ReturnPins.input x t st) := by
  obtain ⟨_,_,a,b,d,f⟩ := BoundaryPositions.order x s i h
  have l := RowOrder.strict x t s (by omega)
  have p := remove x s i st (by omega)
  have z := reach x t i st false J l (by omega) f (by
    intro k y u
    apply RowOrder.between x t k y
    rw [e,← RowOrder.atRow]; exact u)
  rw [show 2*(i-RowLookup.first x t)+1 = i-J+1+(J-RowLookup.first x t+(i-RowLookup.first x t)) by omega]
  exact ⟨5,join p z,rfl⟩

theorem done (h : i ∈ ProgramIndex.startsAt x) (e : s.val = 0) :
    Call (machine false) i (ReturnPins.input x s st) (2*i+7) false i (clean x st) := by
  obtain ⟨_,_,a,b,d,f⟩ := BoundaryPositions.order x s i h
  have p := remove x s i st (by omega)
  have z := scan x i st false J (-3) (by omega) (by omega) (by omega) (by
    intro k _ u
    apply BoundaryPositions.before
    simpa [BoundaryPositions.first,e] using u)
  have y : Path (machine false) ⟨2,-3,tape (single i) (Z)⟩ 1
      ⟨4,-2,tape (single i) (Z)⟩ := by
    apply InputCursor.unchanged (m := .right) rfl rfl
    have q : RegionTape.layout x st (-3) = .blank :=
      StackTravel.delimiter _ _ (StackTravel.indexed x)
    have g := BoundaryPositions.before x (-3) (by omega)
    simp [RowSelect.machine,tape,unpack,row,ReportShuttle.src,WorkReset.clean,IndexedAtom.layoutAt,
      RowTrack.tape,RowTrack.unpack,g,q]
  have w := back i false false (Z) (-2) (by omega)
  rw [show 2*i+7 = i-J+1+((J : Int)-1- -3).toNat+1+(((i : Int)- -2).toNat+1) by omega]
  exact ⟨6,join (join (join p z) y) w,rfl⟩

end ATL.Complexity.RowTraversal
