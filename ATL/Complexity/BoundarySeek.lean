import ATL.Complexity.BoundaryBoard

/-! Record the opcode on scratch and locate the first size field.
A two-state scan advances past one unary field at a time. -/
namespace ATL.Complexity.BoundarySeek
open Encoding DecisionLink DecisionSeq TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView BoundaryBoard

def rewind : Machine 5 alphabet where
  start := 0
  answer p := if p == 4 then some true else none
  transition p z :=
    if p == 0 then ⟨1,paint z (ink z) (sign z) (.input true),.left⟩
    else if p == 1 then
      if ReportShuttle.src z == .blank then ⟨2,z,.right⟩ else ⟨1,z,.left⟩
    else if p == 2 then ⟨3,z,.right⟩ else ⟨4,z,.right⟩

def one : Machine 2 alphabet where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ z := ⟨if WordStage.original z == .input false then 1 else 0,z,.right⟩

variable (x : GameInput) (st : List (Report x.states.val)) (a : Layer) (m : Tape 3) (i : Nat)
local notation "V" => work x st a m (ret i)
local notation "N" => List.length (encodeGame x)

theorem toZero (lt : i < N) :
    Call rewind i (work x st a m blank) (i+6) true 0 V := by
  have g : Path rewind ⟨0,i,work x st a m blank⟩ 1 ⟨1,(i : Int)-1,V⟩ := by
    apply writeAt x st a m blank (move := .left) _ _ _ _ rfl
    · obtain ⟨e,h,_⟩ := projections x st a m blank i
      simp [rewind,e,h,ret,change]
    · intro k ne; simp [ret,change,ne]
  have z : Path rewind ⟨1,(i : Int)-1,V⟩ (((i : Int)-1- -3).toNat) ⟨1,-3,V⟩ := by
    apply descend _ _ (by omega) rfl
    intro k l u
    have ne : RegionTape.layout x st k ≠ .blank := by
      rw [RegionTape.layout,RegionTape.keep _ _ _ (by omega)]
      intro h
      have f := (RemainingMarks.initial x).dense k l (by omega)
      rw [h] at f
      exact f rfl
    simp [rewind,(projections x st a m (ret i) k).2.2.2.2,ne]
  have b : Path rewind ⟨1,-3,V⟩ 1 ⟨2,-2,V⟩ := by
    apply InputCursor.unchanged (m := .right) rfl rfl
    have e : RegionTape.layout x st (-3) = .blank :=
      StackTravel.delimiter _ _ (StackTravel.indexed x)
    simp [rewind,(projections x st a m (ret i) (-3)).2.2.2.2,e]
  have c : Path rewind ⟨2,-2,V⟩ 1 ⟨3,-1,V⟩ := InputCursor.unchanged (m := .right) rfl rfl rfl
  have d : Path rewind ⟨3,-1,V⟩ 1 ⟨4,0,V⟩ := InputCursor.unchanged (m := .right) rfl rfl rfl
  rw [show i+6 = 1+((i : Int)-1- -3).toNat+1+1+1 by omega]
  exact ⟨4,join (join (join (join g z) b) c) d,rfl⟩

theorem field (v : Tape alphabet) (j : Int) (n : Nat) (w : Word)
    (h : InputCursor.At (fun k => WordStage.original (v k)) j (putHeader n w)) :
    Call one j v (n+1) true (j+(n+1 : Nat)) v ∧
    InputCursor.At (fun k => WordStage.original (v k)) (j+(n+1 : Nat)) w := by
  have aux : Path one ⟨0,j,v⟩ (n+1) ⟨1,j+(n+1 : Nat),v⟩ ∧
      InputCursor.At (fun k => WordStage.original (v k)) (j+(n+1 : Nat)) w := by
    induction n generalizing j with
    | zero =>
      have e : WordStage.original (v j) = .input false := InputCursor.head h
      exact ⟨InputCursor.unchanged (m := .right) rfl rfl (by simp [one,e]),InputCursor.tail h⟩
    | succ n ih =>
      have e : WordStage.original (v j) = .input true := InputCursor.head h
      have u : Path one ⟨0,j,v⟩ 1 ⟨0,j+1,v⟩ :=
        InputCursor.unchanged (m := .right) rfl rfl (by simp [one,e])
      obtain ⟨q,g⟩ := ih (j+1) (InputCursor.tail h)
      rw [show j+((n+1+1 : Nat) : Int) = j+1+(n+1 : Nat) by omega]
      exact ⟨by simpa only [Nat.add_comm 1 (n+1)] using join u q,g⟩
  exact ⟨⟨1,aux.1,rfl⟩,aux.2⟩

abbrev headers := follow (follow one one) one

theorem three :
    Call headers 0 V (ReadoutPrefix.pos x) true (ReadoutPrefix.pos x) V := by
  have g : InputCursor.At (fun k => WordStage.original (V k)) 0
      (GameHeaders.bits x.players x.atoms x.states (GameHeaders.suffixWord x)) :=
    cursor x st a m (ret i)
  simp only [GameHeaders.bits,Block.positive,← putHeader_append,List.nil_append] at g
  obtain ⟨p,h⟩ := field _ _ _ _ g
  obtain ⟨q,f⟩ := field _ _ _ _ h
  obtain ⟨z,_⟩ := field _ _ _ _ f
  have t := pass (pass p q) z
  simpa only [ReadoutPrefix.pos,GameHeaders.consumed,Int.natCast_add,Int.zero_add] using t

end ATL.Complexity.BoundarySeek
