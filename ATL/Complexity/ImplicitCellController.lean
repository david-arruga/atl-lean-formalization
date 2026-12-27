import ATL.Complexity.ImplicitCellTrace

/-! Submit each history and return the final reply using the existing physical oracle controller. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
open ATSStack ATSOracleRounds

theorem controller {O : Word → Bool} {R : Rule} {L : Language}
    (oracleOk : Implements R O)
    (sound : ∀ {w h}, R.Stable w h → (bit h (span w-1) = true ↔ L w)) :
    Oracle.DecidesWithin (program 4) O L (fun n => (n+2)^(degree 4)) := by
  intro w
  obtain ⟨i,hi,ok⟩ := ATSOracleTape.Setup.single 4 w
  obtain ⟨a,h⟩ := exists_replies O w (span w)
  have pos : 0 < span w := Nat.zero_lt_of_lt (spare w)
  have tail := final_path h pos
  have eq := sound (Rule.stable oracleOk h)
  have l : span w - 1 < span w := by omega
  rw [show bit (List.ofFn a) (span w-1) = a ⟨_,l⟩ by simp [bit,l]] at eq
  unfold span base at tail
  rw [← entry 4 w _ ok] at tail
  obtain ⟨t,ht,final⟩ := Oracle.join_path (ATSOracleTape.Setup.one 4) ATSOracleRounds.controller ATSOracleRounds.wire O
    w i ok.1 tail
  rw [Oracle.runFrom_initial] at final
  refine ⟨t,Nat.le_trans (Nat.le_trans ht ?_) (bound_power 4 w.length),
    _,?_,eq⟩
  · unfold bound
    dsimp only
    omega
  · rw [Oracle.observe,program,final]; rfl


theorem adaptive {L : Language} (R : Rule)
    (sound : ∀ {w h}, R.Stable w h → (bit h (span w-1) = true ↔ L w)) :
    InDelta3P L := by
  obtain ⟨O,p,g⟩ := oracle R
  exact ⟨O,p,_,_,_,_,Oracle.polynomial _ _ _ (controller g sound)⟩

end ATL.Complexity.Implicit.Cells
