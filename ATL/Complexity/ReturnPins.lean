import ATL.Complexity.WorkReset

/-! Remember the opcode and selected row during the destructive query.
The outer component uses only the blank and the two input symbols. -/
namespace ATL.Complexity.ReturnPins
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

abbrev width := size 0 alphabet
def rowFlag (z : Symbol alphabet) := sign z == MenuWindow.flag
def mark (z : Symbol alphabet) :=
  paint z zero MenuWindow.flag .blank
def pair (j i : Nat) : Tape 0 := fun k =>
  if k = j then .input false else if k = i then .input true else .blank
def single (i : Nat) : Tape 0 := fun k => if k = i then .input true else .blank
def emptyPin : Tape 0 := fun _ => .blank
def input := tape emptyPin (V)

def enter : Machine 4 width where
  start := 0
  answer p := if p == 3 then some true else none
  transition p z :=
    let (b,y) := read 0 alphabet z
    if p == 0 then ⟨1,pack (.input true : Symbol 0) y,.left⟩
    else if p == 1 then
      if rowFlag y then ⟨2,pack (.input false : Symbol 0) y,.right⟩ else ⟨1,z,.left⟩
    else if b == .input true then ⟨3,z,.stay⟩ else ⟨2,z,.right⟩

def exit : Machine 2 width where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ z :=
    let (b,y) := read 0 alphabet z
    if b == .input false then ⟨0,pack (.blank : Symbol 0) (mark y),.right⟩
    else if b == .input true then ⟨1,pack (.blank : Symbol 0) y,.stay⟩
    else ⟨0,z,.right⟩

theorem selected (k : Int) : rowFlag (V k) = true ↔ k = J := by
  unfold rowFlag DirectoryCall.input
  rw [(projections ..).2.1]
  by_cases e : k = J <;> simp [change,e,DirectoryFields.clear,MenuWindow.flag]

theorem same (k : Int) (ne : k ≠ J) : V k = Z k := by
  simp only [DirectoryCall.input,work,board,tape,change,if_neg ne,DirectoryFields.clear,
    empty,FieldCell.tape,zero,blank,WorkReset.clean]
  rfl

theorem restore : mark (Z J) = V J := by
  simp only [mark,paint,DirectoryCall.input,work,board,tape,change,
    empty,FieldCell.tape,zero,blank,WorkReset.clean,unpack]
  rfl

theorem beginCall (lt : J < i) :
    Call enter i (input x s st) (2*(i-J)+1) true i (tape (pair J i) (V)) := by
  let u := tape (single i) (V)
  let v := tape (pair J i) (V)
  have a : Path enter ⟨0,i,input x s st⟩ 1 ⟨1,(i : Int)-1,u⟩ := by
    apply write (m := .left) rfl
    · simp [enter,input,u,tape,unpack,single]
    · intro k ne; simp [input,u,tape,single,emptyPin,ne]
  have b : Path enter ⟨1,(i : Int)-1,u⟩ (((i : Int)-1-J).toNat) ⟨1,J,u⟩ := by
    apply descend _ _ (by omega) rfl
    intro k l _
    simp [enter,u,tape,unpack,selected,show k ≠ J by omega]
  have c : Path enter ⟨1,J,u⟩ 1 ⟨2,(J : Int)+1,v⟩ := by
    apply write (m := .right) rfl
    · simp [enter,u,v,tape,unpack,selected,pair]
    · intro k ne; simp [u,v,tape,single,pair,ne]
  have d : Path enter ⟨2,(J : Int)+1,v⟩ (((i : Int)-(J+1 : Int)).toNat) ⟨2,i,v⟩ := by
    apply ascend _ _ (by omega) rfl
    intro k l g
    simp [enter,v,tape,unpack,pair,show k ≠ J by omega,show k ≠ i by omega]
  have e : Path enter ⟨2,i,v⟩ 1 ⟨3,(i : Int)+Motion.stay.offset,v⟩ := by
    apply InputCursor.unchanged rfl rfl
    simp [enter,v,tape,unpack,pair,show (i : Int) ≠ J by omega]
  rw [show (i : Int)+Motion.stay.offset = i by simp [Motion.offset]] at e
  rw [show 2*(i-J)+1 = 1+((i : Int)-1-J).toNat+1+((i : Int)-(J+1 : Int)).toNat+1 by omega]
  exact ⟨3,join (join (join (join a b) c) d) e,rfl⟩

theorem endCall (lt : J < i) :
    Call exit (L-1) (tape (pair J i) (Z)) (i+x.states.val+2) true i (input x s st) := by
  let u := tape (pair J i) (Z)
  let v := tape (single i) (V)
  have l : L ≤ 0 := by unfold HitField.top; omega
  have a : Path exit ⟨0,L-1,u⟩ (((J : Int)-(L-1)).toNat) ⟨0,J,u⟩ := by
    apply ascend _ _ (by omega) rfl
    intro k _ h
    simp [exit,u,tape,unpack,pair,show k ≠ J by omega,show k ≠ i by omega]
  have b : Path exit ⟨0,J,u⟩ 1 ⟨0,(J : Int)+1,v⟩ := by
    apply write (m := .right) rfl
    · simp [exit,u,v,tape,unpack,pair,single,restore,show (J : Int) ≠ i by omega]
    · intro k ne; simp [u,v,tape,single,pair,ne,same x s st k ne]
  have c : Path exit ⟨0,(J : Int)+1,v⟩ (((i : Int)-(J+1 : Int)).toNat) ⟨0,i,v⟩ := by
    apply ascend _ _ (by omega) rfl
    intro k _ h
    simp [exit,v,tape,unpack,single,show k ≠ i by omega]
  have d : Path exit ⟨0,i,v⟩ 1 ⟨1,(i : Int)+Motion.stay.offset,input x s st⟩ := by
    apply write rfl
    · simp [exit,input,v,tape,unpack,single,emptyPin]
    · intro k ne; simp [input,v,tape,single,ne,emptyPin]
  rw [show (i : Int)+Motion.stay.offset = i by simp [Motion.offset]] at d
  rw [show i+x.states.val+2 = ((J : Int)-(L-1)).toNat+1+((i : Int)-(J+1 : Int)).toNat+1 by
    unfold HitField.top; omega]
  exact ⟨1,join (join (join a b) c) d,rfl⟩

end ATL.Complexity.ReturnPins
