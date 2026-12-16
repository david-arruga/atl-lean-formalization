import ATL.Complexity.RowWriter

namespace ATL.Complexity.RowCalls
open EndpointDirectory EndpointPair WordPath RowWriter PathEmbedding
open StrategicJob (Mode)
open PrefixMachine (Stack)
variable {k q p : Nat} (d : Data q p) (a : Fin k → Bool)
  (s : RegionProgram.State) (mode : Mode) (m : Nat)
local notation "W" => machine d a s mode m
variable (i : Fin q) (b : Nat) (c : Cursor) (t : Stack) {B : Nat}

theorem read : Embeds (GuardCode.cpu s i) W B B (Reg.read i b c t) where
  live _ _ := rfl
  legal _ _ h := fun _ => h
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem width (keep : Bool) (l : 8*m+k ≤ B) :
    Embeds (WidthCode.cpu (row d a m i b keep)) W (8*m+k) B (Reg.width i b c t keep) where
  live _ _ := rfl
  legal _ _ h := ⟨l,fun _ => h⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem walk (w : Nat) (keep : Bool) (l : 8*m+k ≤ B) :
    Embeds (WalkCode.cpu (row d a m i b keep)) W (8*m+k) B (Reg.walk i b w keep) where
  live _ _ := rfl
  legal _ _ h := ⟨l,fun _ => h⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem exit (r : Nat) :
    Embeds (RowExit.cpu i.val b) W B B (Reg.exit i b r) where
  live _ _ := rfl
  legal _ _ h := fun _ => h
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

end ATL.Complexity.RowCalls
