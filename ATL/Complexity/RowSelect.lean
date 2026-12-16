import ATL.Complexity.RestoringQuery

/-! Enter at the indexed operator. Start with the last row, or drop
the current flag and select the preceding row. The blank at minus three
terminates the traversal. Both paths rewind to the pinned operator. -/
namespace ATL.Complexity.RowSelect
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

open ReturnPins
def clean := tape emptyPin (Z)
def retState (b : Bool) : Fin 7 := if b then 3 else 4
def halt (b : Bool) : Fin 7 := if b then 5 else 6

def machine (last : Bool) : Machine 7 ReturnPins.width where
  start := 0
  answer p := if p == 5 then some true else if p == 6 then some false else none
  transition p z :=
    let (b,y) := read 0 alphabet z
    if p == 0 then ⟨if last then 2 else 1,pack (.input true : Symbol 0) y,.left⟩
    else if p == 1 then
      if rowFlag y then ⟨2,pack b (WorkReset.erase y),.left⟩ else ⟨1,z,.left⟩
    else if p == 2 then
      if row y then ⟨3,pack b (ReturnPins.mark y),.right⟩
      else if ReportShuttle.src y == .blank then ⟨4,z,.right⟩ else ⟨2,z,.left⟩
    else if b == .input true then ⟨halt (p == 3),pack (.blank : Symbol 0) y,.stay⟩
      else ⟨p,z,.right⟩

theorem pin (last : Bool) (v : Tape alphabet) :
    Path (machine last) ⟨0,i,tape emptyPin v⟩ 1
      ⟨if last then 2 else 1,(i : Int)-1,tape (single i) v⟩ := by
  apply write (m := .left) rfl
  · simp [machine,tape,unpack,single]
  · intro j ne; simp [tape,single,emptyPin,ne]

theorem back (last b : Bool) (v : Tape alphabet) (j : Int) (l : j ≤ i) :
    Path (machine last) ⟨retState b,j,tape (single i) v⟩ (((i : Int)-j).toNat+1)
      ⟨halt b,i,tape emptyPin v⟩ := by
  let u := tape (single i) v
  have p : Path (machine last) ⟨retState b,j,u⟩ (((i : Int)-j).toNat) ⟨retState b,i,u⟩ := by
    apply ascend _ _ l
    · cases b <;> rfl
    intro k _ h
    cases b <;> simp [machine,u,tape,unpack,single,show k ≠ i by omega,retState]
  have z : Path (machine last) ⟨retState b,i,u⟩ 1
      ⟨halt b,(i : Int)+Motion.stay.offset,tape emptyPin v⟩ := by
    apply write
    · cases b <;> rfl
    · cases b <;> simp [machine,u,tape,unpack,single,emptyPin,retState,halt]
    · intro k ne; simp [u,tape,single,emptyPin,ne]
  rw [show (i : Int)+Motion.stay.offset = i by simp [Motion.offset]] at z
  exact join p z

theorem remove (lt : J < i) :
    Path (machine false) ⟨0,i,ReturnPins.input x s st⟩ (i-J+1)
      ⟨2,(J : Int)-1,tape (single i) (Z)⟩ := by
  have a := pin i false (V)
  have b : Path (machine false) ⟨1,(i : Int)-1,tape (single i) (V)⟩
      (((i : Int)-1-J).toNat) ⟨1,J,tape (single i) (V)⟩ := by
    apply descend _ _ (by omega) rfl
    intro k l _
    simp [machine,tape,unpack,selected,show k ≠ J by omega]
  have c : Path (machine false) ⟨1,J,tape (single i) (V)⟩ 1
      ⟨2,(J : Int)-1,tape (single i) (Z)⟩ := by
    apply write (m := .left) rfl
    · simp [machine,tape,unpack,selected]
      simp only [WorkReset.erase,DirectoryCall.input,work,board,tape,unpack,WorkReset.clean]
    · intro k ne; simp [tape,same x s st k ne]
  rw [show i-J+1 = 1+((i : Int)-1-J).toNat+1 by omega]
  exact join (join a b) c

theorem scan (last : Bool) (u j : Int) (le : j < u) (lo : -3 ≤ j) (hi : u ≤ N)
    (miss : ∀ k : Int, j < k → k < u → RowOffsets.marks x k = false) :
    Path (machine last) ⟨2,u-1,tape (single i) (Z)⟩ ((u-1-j).toNat)
      ⟨2,j,tape (single i) (Z)⟩ := by
  apply descend _ _ (by omega) rfl
  intro k l t
  have g : RegionTape.layout x st k ≠ .blank := by
    rw [RegionTape.layout,RegionTape.keep _ _ _ (by omega)]
    intro h
    have d := (RemainingMarks.initial x).dense k (by omega) (by omega)
    rw [h] at d
    exact d rfl
  simp [machine,tape,unpack,row,ReportShuttle.src,WorkReset.clean,IndexedAtom.layoutAt,
    RowTrack.tape,RowTrack.unpack,miss k l (by omega),g]

end ATL.Complexity.RowSelect
