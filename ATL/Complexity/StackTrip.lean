import ATL.Complexity.ReturnMark

/-! Shuttle between the instruction and the stack. The stack may
change height between the outbound and inbound sweeps. -/
namespace ATL.Complexity.StackTrip
open Encoding RegionTape StackTravel ReturnMark ProgramIndex DecisionLink DecisionSeq TickPath

def leave : Machine 3 21 where
  start := 0
  answer p := if p == 2 then some true else none
  transition p x :=
    if p == 0 then ⟨1,flag,.left⟩
    else if x = .blank then ⟨2,x,.stay⟩ else ⟨1,x,.left⟩

def restoreCell (y : Cell) : Machine 2 21 where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ x :=
    if x = flag then ⟨1,y,.stay⟩ else ⟨0,x,.right⟩

abbrev resume (b : Bool) := restoreCell (BitTrack.pack true (.input b))

variable (x : GameInput) (j : Nat) (xs : Strip)

theorem outbound (lt : j < (encodeGame x).length) :
    Call leave j (store (result x) xs) (j+4) true (-3) (store (park x j) xs) := by
  have a := CellSweep.changeCell (M := leave) (p := 0) (q := 1) (m := .left)
    (s := store (result x) xs) (i := j) (y := flag) rfl rfl rfl
  rw [commute,show (j : Int)+Motion.left.offset = -3+((j+2 : Nat) : Int) by
    simp [Motion.offset]; omega] at a
  let v := store (park x j) xs
  have z := CellSweep.left (M := leave) (p := 1) (s := v) (-3) (j+2) rfl (by
    intro k l u
    have ne := (safe x k l (by omega)).1
    rw [show v k = result x k by
      unfold v; rw [keep _ _ _ (by omega),park,RegionTape.write,if_neg (by omega)]]
    simp [leave,ne])
  have e : v (-3) = .blank := by
    unfold v; rw [keep _ _ _ (by omega),clearPark _ _ _ (by omega)]
  have c := InputCursor.unchanged (M := leave) (p := 1) (q := 2) (m := .stay) rfl e rfl
  rw [show j+4 = 1+(j+2)+1 by omega]
  exact ⟨_,join (join a z) c,rfl⟩

theorem inboundCell (y : Cell) (lt : j < (encodeGame x).length)
    (bit : result x j = y) :
    Call (restoreCell y) (-3) (store (park x j) xs) (j+4) true j (store (result x) xs) := by
  let v := store (park x j) xs
  have a := CellSweep.right (M := restoreCell y) (p := 0) (s := v) (-3) (j+3) rfl (by
    intro k l u
    have ne : result x k ≠ flag := by
      rcases Int.lt_or_eq_of_le l with h | h
      · exact (safe x k h (by omega)).2
      · rw [← h,indexed x _ (by omega)]; decide
    rw [show v k = result x k by
      unfold v; rw [keep _ _ _ l,park,RegionTape.write,if_neg (by omega)]]
    simp [restoreCell,ne])
  rw [show (-3 : Int)+((j+3 : Nat) : Int) = j by omega] at a
  have e : v j = flag := by unfold v; rw [keep _ _ _ (by omega),park,RegionTape.write,if_pos rfl]
  have z := CellSweep.changeCell (M := restoreCell y) (p := 0) (q := 1) (m := .stay)
    (y := result x j) rfl e (by simp [restoreCell,bit])
  unfold v at z
  rw [restore,show (j : Int)+Motion.stay.offset = j by simp [Motion.offset]] at z
  exact ⟨_,join (t := j+3) (u := 1) a z,rfl⟩

theorem inbound (b : Bool) (lt : j < (encodeGame x).length)
    (bit : result x j = BitTrack.pack true (.input b)) :
    Call (resume b) (-3) (store (park x j) xs) (j+4) true j (store (result x) xs) :=
  inboundCell x j xs _ lt bit

abbrev trip {n : Nat} (b : Bool) (M : Machine n 21) := follow leave (follow M (resume b))

theorem roundTrip {n : Nat} {M : Machine n 21} {t : Nat} {ys : Strip}
    (b : Bool) (lt : j < (encodeGame x).length)
    (bit : result x j = BitTrack.pack true (.input b))
    (h : Call M (-3) (store (park x j) xs) t true (-3) (store (park x j) ys)) :
    Call (trip b M) j (store (result x) xs) (t+2*j+8) true j (store (result x) ys) := by
  rw [show t+2*j+8 = j+4+(t+(j+4)) by omega]
  exact pass (outbound x j xs lt) (pass h (inbound x j ys b lt bit))

end ATL.Complexity.StackTrip
