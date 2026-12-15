import ATL.Complexity.CellSweep

/-! Enter the leftmost stack cell and return to the delimiter.
An empty stack causes a two-tick round trip to the adjacent blank. -/
namespace ATL.Complexity.StackTravel
open Encoding RegionPass RegionTape DecisionLink TickPath ProgramIndex

def enter : Machine 3 21 where
  start := 0
  answer p := if p == 2 then some true else none
  transition p x :=
    if p == 0 then ⟨1,x,.left⟩
    else if x = .blank then ⟨2,x,.right⟩ else ⟨1,x,.left⟩

def home : Machine 2 21 where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ x := if x = .blank then ⟨1,x,.stay⟩ else ⟨0,x,.right⟩

def clear (s : Tape 21) := ∀ i : Int, i ≤ -3 → s i = .blank

theorem indexed (x : GameInput) : clear (result x) := by
  intro i h
  rcases Int.lt_or_eq_of_le h with lt | rfl
  · exact vacant x i lt
  unfold result IndexPass.output BitTrack.tape
  have a := (RemainingMarks.initial x).stop.1
  unfold result IndexPass.output BitTrack.tape at a
  rw [BitTrack.unpack] at a
  dsimp only at a
  rw [a]; rfl

variable {q : Nat} (s : Tape 21) (st : List (Report q))

def onTape := store s (cells st)

theorem delimiter (base : clear s) : onTape s st (-3) = .blank := by
  rw [onTape,keep _ _ _ (by omega)]
  exact base _ (by omega)

theorem top (base : clear s) :
    Call enter (-3) (onTape s st) ((cells st).length+2) true
      (origin (cells st)) (onTape s st) := by
  let j := origin (cells st)
  have a := InputCursor.unchanged (M := enter) (p := 0) (q := 1) (m := .left)
    rfl (delimiter s st base) rfl
  have b := CellSweep.left (M := enter) (p := 1) (s := onTape s st)
    (j-1) (cells st).length rfl (by
      intro k l u
      have ne := CellSweep.occupied st s k (by unfold j at l; omega)
        (by unfold j origin at u; omega)
      simp [enter,onTape,ne])
  rw [show j-1+↑(cells st).length = -3+Motion.left.offset by
    simp [j,origin,Motion.offset]; omega] at b
  have empty : onTape s st (j-1) = .blank := by
    rw [onTape,store,outside _ _ _ _ (.inl (by unfold j; omega))]
    exact base _ (by unfold j origin; omega)
  have c := InputCursor.unchanged (M := enter) (p := 1) (q := 2) (m := .right) rfl empty rfl
  rw [show j-1+Motion.right.offset = j by simp [Motion.offset]] at c
  rw [show (cells st).length+2 = 1+(cells st).length+1 by omega]
  exact ⟨_,join (join a b) c,rfl⟩

theorem back (base : clear s) (i : Int) (l : origin (cells st) ≤ i) (u : i ≤ -3) :
    Call home i (onTape s st) ((-3-i).toNat+1) true (-3) (onTape s st) := by
  have a := CellSweep.right (M := home) (p := 0) (s := onTape s st)
    i (-3-i).toNat rfl (by
      intro k h b
      have ne := CellSweep.occupied st s k (by omega) (by omega)
      simp [home,onTape,ne])
  rw [show i+((-3-i).toNat : Int) = -3 by omega] at a
  have b := InputCursor.unchanged (M := home) (p := 0) (q := 1) (m := .stay)
    rfl (delimiter s st base) rfl
  rw [show (-3 : Int)+Motion.stay.offset = -3 by rfl] at b
  exact ⟨_,join a b,rfl⟩

end ATL.Complexity.StackTravel
