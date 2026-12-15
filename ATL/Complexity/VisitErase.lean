import ATL.Complexity.MenuFrame

/-! Shift a suffix containing visited bits as well as ordinary input.
Reserve work symbol 2 for the cell to be deleted. Work symbols 0 and
1 move with the data, so the unread boundary survives each deletion. -/
namespace ATL.Complexity.VisitErase
open Encoding TickPath TapeView TapeSweep WidthControl WidthReturn MenuCarry BitSlot

abbrev P := Fin 8
def keep : Cell3 → P
  | .blank => 2
  | .input b => if b then 4 else 3
  | .work a => if a == 0 then 5 else 6

def send (p : P) : Cell3 :=
  match p.val with
  | 2 => .blank
  | 3 => .input false
  | 4 => .input true
  | 5 => .work 0
  | _ => .work 1

def eraseTM : Machine 8 3 where
  start := 0
  answer p := if p == 7 then some true else none
  transition p x :=
    if p == 0 then ⟨1,x,.right⟩
    else if p == 1 then
      if x == .blank then ⟨2,x,.left⟩ else ⟨1,x,.right⟩
    else if x == stopCell then ⟨7,send p,.stay⟩ else ⟨keep x,send p,.left⟩

def Safe (s : Strip) := ∀ x ∈ s, x ≠ Symbol.blank ∧ x ≠ stopCell

theorem data (u v w : Word) : Safe (raw 3 u ++ (v.map seen ++ raw 3 w)) := by
  intro x h
  simp only [raw,List.mem_append,List.mem_map] at h
  rcases h with ⟨b,_,rfl⟩ | ⟨b,_,rfl⟩ | ⟨b,_,rfl⟩ <;> cases b <;> decide

theorem recover (x : Cell3) (h : x ≠ stopCell) : send (keep x) = x := by
  cases x with
  | blank => rfl
  | input b => cases b <;> rfl
  | work a =>
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl <;> first | rfl | contradiction

theorem live (x : Cell3) : eraseTM.answer (keep x) = none := by
  cases x with
  | blank => rfl
  | input b => cases b <;> rfl
  | work a => simp [keep]; split <;> rfl

theorem cmd (x : Cell3) (h : x ≠ stopCell) (z : Cell3) :
    eraseTM.transition (keep x) z =
      (if z == stopCell then ⟨7,x,.stay⟩ else ⟨keep z,x,.left⟩) := by
  have a : (keep x == 0) = false ∧ (keep x == 1) = false := by
    cases x with
    | blank => decide
    | input b => cases b <;> decide
    | work a => simp [keep]; split <;> decide
  simp only [eraseTM,a.1,a.2,recover x h,Bool.false_eq_true,if_false]

theorem forward (s l : Strip) (h : Safe s) :
    Path eraseTM (view 1 l (s ++ [.blank])) s.length
      (view 1 (s.reverse ++ l) [.blank]) := by
  induction s generalizing l with
  | nil => exact .refl _
  | cons x s ih =>
    have a := right l (s ++ [.blank]) (M := eraseTM) (p := 1) (q := 1) (x := x)
      (y := x) rfl (by simp [eraseTM,(h x (by simp)).1])
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm]
    exact join a (ih _ (by intro y hy; exact h y (by simp [hy])))

theorem pull (l s : Strip) (h : Safe s) (x : Cell3) (hx : x ≠ stopCell) (r : Strip) :
    Path eraseTM (prev (keep x) (s ++ stopCell :: l) r) (s.length+1)
      (view 7 l (s.reverse ++ x :: r)) := by
  induction s generalizing x r with
  | nil => exact stay _ _ (live x) (by rw [cmd x hx]; rfl)
  | cons y s ih =>
    have ne := (h y (by simp)).2
    have a := back (l := s ++ stopCell :: l) r (by simp) (q := keep y)
      (x := y) (y := x) (live x) (by simp [cmd x hx,ne])
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show s.length+1+1 = 1+(s.length+1) by omega]
    exact join a (ih (by intro z hz; exact h z (by simp [hz])) y ne _)

theorem path (l s : Strip) (h : Safe s) :
    Path eraseTM (view 0 l (stopCell :: (s ++ [.blank]))) (2*s.length+3)
      (view 7 l (s ++ [.blank,.blank])) := by
  have a := forward s (stopCell :: l) h
  have b := back (l := s.reverse ++ stopCell :: l) [] (by simp)
    (M := eraseTM) (p := 1) (q := 2) (x := .blank) (y := .blank) rfl rfl
  have c := pull l s.reverse (by intro x hx; exact h x (by simpa using hx)) .blank
    (by decide) [.blank]
  rw [List.reverse_reverse,List.length_reverse] at c
  rw [show 2*s.length+3 = 1+s.length+1+(s.length+1) by omega]
  exact join (join (join (right _ _ rfl rfl) a) b) c

theorem call (l s : Strip) (h : Safe s) :
    DecisionLink.Call eraseTM l.length (tape (l.reverse ++ stopCell :: s))
      (2*s.length+3) true l.length (tape (l.reverse ++ s)) := by
  have a := path l s h
  rw [show ([Symbol.blank,Symbol.blank] : Strip) = [.blank] ++ [.blank] from rfl] at a
  simp only [view,← List.cons_append,← List.append_assoc,TapeSplice.pad] at a
  exact ⟨7,a,rfl⟩

end ATL.Complexity.VisitErase
