import ATL.Complexity.SATProfileRead

/-! Append one symbol to a dense strip on a blank workspace.
The guard remains at address zero. -/
namespace ATL.Complexity.SATProfileAppend
open SATProfileStrip TapeView TapeSweep TickPath DecisionLink

def machine (y : Symbol 1) : Machine 4 1 where
  start := 0
  answer q := if q == 3 then some true else none
  transition q z := match q.val,z with
    | 0,_ => ⟨1,z,.right⟩
    | 1,.blank => ⟨2,y,.left⟩
    | 1,_ => ⟨1,z,.right⟩
    | _,.blank => ⟨3,z,.stay⟩
    | _,_ => ⟨2,z,.left⟩

def ready (s : Strip) := tape (.blank :: s)

theorem pad (s : Strip) : tape (s ++ [.blank]) = tape s := by
  funext i
  simp only [tape]
  rw [List.getElem?_append]
  split
  · rfl
  · split
    · rfl
    · rename_i h
      rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
      cases i.toNat - s.length <;> rfl

theorem sweep (y : Symbol 1) (s l : Strip) (ok : Symbol.blank ∉ s) (ne : l ≠ []) :
    Path (machine y) (view 1 l (s ++ [.blank])) (2*s.length+1)
      (prev 2 l (s ++ [y])) := by
  induction s generalizing l with
  | nil => exact back [] ne rfl rfl
  | cons z s ih =>
    simp only [List.mem_cons,not_or] at ok
    have p := TapeView.right l (s ++ [.blank]) (M := machine y)
      (p := 1) (q := 1) (x := z) (y := z) rfl (by cases z <;> first | rfl | exact (ok.1 rfl).elim)
    have q := back (s ++ [y]) ne (M := machine y)
      (p := 2) (q := 2) (x := z) (y := z) rfl (by cases z <;> first | rfl | exact (ok.1 rfl).elim)
    rw [List.length_cons,show 2*(s.length+1)+1 = 1+(2*s.length+1)+1 by omega]
    exact join (join p (ih _ ok.2 (by simp))) q

theorem call (y : Symbol 1) (s : Strip) (ok : Symbol.blank ∉ s) :
    Call (machine y) 0 (ready s) (2*s.length+3) true 0 (ready (s ++ [y])) := by
  have p := TapeView.right [] (s ++ [.blank]) (M := machine y)
    (p := 0) (q := 1) (x := .blank) (y := .blank) rfl rfl
  have q := sweep y s [.blank] ok (by simp)
  have a := TapeView.stay [] (s ++ [y]) (M := machine y)
    (p := 2) (q := 3) (x := .blank) (y := .blank) rfl rfl
  unfold ready
  rw [← pad (.blank :: s),show 2*s.length+3 = 1+(2*s.length+1)+1 by omega]
  exact ⟨3,join (join p q) a,rfl⟩

end ATL.Complexity.SATProfileAppend
