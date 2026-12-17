import ATL.Complexity.SATProfileBuild

/-! Return a formatted workspace to the blank tape on either exit. -/
namespace ATL.Complexity.SATProfileErase
open SATProfileStrip TapeView TapeSweep TickPath DecisionLink

def machine : Machine 4 1 where
  start := 0
  answer q := if q == 3 then some true else none
  transition q z := match q.val,z with
    | 0,_ => ⟨1,z,.right⟩
    | 1,.blank => ⟨2,z,.left⟩
    | 1,_ => ⟨1,z,.right⟩
    | _,.blank => ⟨3,z,.stay⟩
    | _,_ => ⟨2,.blank,.left⟩

theorem sweep (s l r : Strip) (ok : Symbol.blank ∉ s) (ne : l ≠ []) :
    Path machine (view 1 l (s ++ .blank :: r)) (2*s.length+1)
      (prev 2 l (List.replicate s.length .blank ++ .blank :: r)) := by
  induction s generalizing l with
  | nil => exact back r ne rfl rfl
  | cons z s ih =>
    simp only [List.mem_cons,not_or] at ok
    have p := TapeView.right l (s ++ .blank :: r) (M := machine)
      (p := 1) (q := 1) (x := z) (y := z) rfl (by cases z <;> first | rfl | exact (ok.1 rfl).elim)
    have q := back (List.replicate s.length .blank ++ .blank :: r) ne (M := machine)
      (p := 2) (q := 2) (x := z) (y := .blank) rfl
      (by cases z <;> first | rfl | exact (ok.1 rfl).elim)
    rw [List.length_cons,show 2*(s.length+1)+1 = 1+(2*s.length+1)+1 by omega]
    exact join (join p (ih _ ok.2 (by simp))) q

theorem empty (n : Nat) :
    tape ((.blank : Symbol 1) :: (List.replicate n .blank ++ [.blank])) =
      SATProfileAppend.ready [] := by
  funext i
  simp [SATProfileAppend.ready,tape]
  cases i.toNat <;> simp [List.getElem?_append,List.getElem?_replicate] <;> grind

theorem call (w n i : Nat) :
    Call machine 0 (frame [] [] w (code w n i)) (2*(n*(w+1))+5)
      true 0 (SATProfileAppend.ready []) := by
  let s := body w (code w n i)
  have p := TapeView.right [] (s ++ [.blank]) (M := machine)
    (p := 0) (q := 1) (x := .blank) (y := .blank) rfl rfl
  have q := sweep s [.blank] [] (SATProfileReset.internal w (code w n i)) (by simp)
  have a := TapeView.stay [] (List.replicate s.length .blank ++ [.blank]) (M := machine)
    (p := 2) (q := 3) (x := .blank) (y := .blank) rfl rfl
  have path := join (join p q) a
  rw [← empty s.length,show 2*(n*(w+1))+5 = 1+(2*s.length+1)+1 by
    unfold s; rw [width]; omega]
  exact ⟨3,path,rfl⟩

end ATL.Complexity.SATProfileErase
