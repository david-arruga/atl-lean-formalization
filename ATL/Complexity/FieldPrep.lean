import ATL.Complexity.FieldGap
import ATL.Complexity.TapeShift

/-! Start on the stop. Rewind to the physical left blank, skip the
three unary headers and hide all data through the last visited bit. -/
namespace ATL.Complexity.FieldPrep
open Encoding Block TickPath TapeView TapeSweep FieldGap

def code : Cell → D
  | .input b => if b then 1 else 0
  | .work a => if a == 0 then 2 else if a == 1 then 3 else 4
  | .blank => 0

def prep : Machine 7 8 where
  start := 0
  answer p := if p == 6 then some true else none
  transition p x :=
    match p.val with
    | 0 => if x == .blank then ⟨1,x,.right⟩ else ⟨0,x,.left⟩
    | 1 => ⟨if x == .input false then 2 else 1,x,.right⟩
    | 2 => ⟨if x == .input false then 3 else 2,x,.right⟩
    | 3 => ⟨if x == .input false then 4 else 3,x,.right⟩
    | 4 => ⟨if x == showCell stop then 5 else 4,hide (code x),.right⟩
    | _ =>
      match x with
      | .work _ => ⟨5,hide (code x),.right⟩
      | _ => ⟨6,x,.stay⟩

def safe (xs : List D) := ∀ x ∈ xs, x ≠ stop

def prior (u : Word) (xs : List D) : Strip := (xs.map showCell).reverse ++ (raw 8 u).reverse
def tail (v w : Word) : Strip := showCell stop :: ((v.map seen).map showCell ++ raw 8 w)

theorem rewind (u : Word) (xs : List D) (v w : Word) :
    Path prep (view 0 (prior u xs ++ [.blank]) (tail v w ++ [.blank]))
      (1+xs.length+u.length+1)
      (view 1 [.blank] (raw 8 u ++ (xs.map showCell ++ (tail v w ++ [.blank])))) := by
  let r := tail v w ++ [Symbol.blank]
  let l := (raw 8 u).reverse ++ [Symbol.blank]
  have a := back (l := (xs.map showCell).reverse ++ l)
    (((v.map seen).map showCell ++ raw 8 w) ++ [Symbol.blank]) (by simp [l])
    (M := prep) (p := 0) (q := 0) (x := showCell stop) (y := showCell stop) rfl rfl
  have b := TapeSweep.reverse xs.reverse showCell showCell (l := l) r (by simp [l])
    (M := prep) (p := 0) rfl (by intro x; have e : showCell x ≠ .blank := (show ∀ y : D, showCell y ≠ .blank by decide) x; simp [prep,e])
  have c := TapeSweep.reverse u.reverse Symbol.input Symbol.input (l := [.blank])
    (xs.map showCell ++ r) (by simp) (M := prep) (p := 0) rfl (by intro x; cases x <;> rfl)
  rw [List.reverse_reverse,List.length_reverse,List.map_reverse] at b c
  rw [prior,List.append_assoc]
  exact join (join (join a b) c) (right _ _ rfl rfl)

theorem unary (d : Positive) (l r : Strip) (i j : Fin 7)
    (p : prep.answer i = none)
    (h : prep.transition i (.input true) = ⟨i,.input true,.right⟩)
    (f : prep.transition i (.input false) = ⟨j,.input false,.right⟩) :
    let a := positive.bits d
    Path prep (view i l (raw 8 a ++ r)) a.length (view j ((raw 8 a).reverse ++ l) r) := by
  have x := forward (WidthReturn.plain d.val) (fun _ => Symbol.input true)
    (fun _ => Symbol.input true) l (.input false :: r) p (by intro; exact h)
  have y := join x (right _ _ p f)
  simpa [positive,WidthEntry.header,WidthReturn.plain,raw] using y

theorem skip (k p q : Positive) (l r : Strip) :
    let a := headers k p q
    Path prep (view 1 l (raw 8 a ++ r)) a.length (view 4 ((raw 8 a).reverse ++ l) r) := by
  let z := raw 8 (positive.bits q) ++ r
  have a := unary k l (raw 8 (positive.bits p) ++ z) 1 2 rfl rfl rfl
  have b := unary p ((raw 8 (positive.bits k)).reverse ++ l) z 2 3 rfl rfl rfl
  have c := unary q ((raw 8 (positive.bits p)).reverse ++ ((raw 8 (positive.bits k)).reverse ++ l))
    r 3 4 rfl rfl rfl
  simpa only [headers,GameHeaders.bits,List.append_nil,raw,List.map_append,List.reverse_append,
    List.length_append,List.append_assoc,z,Nat.add_assoc] using join (join a b) c

theorem cover (xs : List D) (l r : Strip) (h : safe xs) :
    Path prep (view 4 l (xs.map showCell ++ showCell stop :: r)) (xs.length+1)
      (view 5 (hide stop :: ((xs.map hide).reverse ++ l)) r) := by
  induction xs generalizing l with
  | nil => exact right _ _ rfl rfl
  | cons x xs ih =>
    have ne := h x (by simp)
    have cmd : prep.transition 4 (showCell x) = ⟨4,hide x,.right⟩ := by
      have e : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := (show ∀ x : D, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by decide) x
      rcases e with rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
    have a := right l (xs.map showCell ++ showCell stop :: r) rfl cmd
    have b := join a (ih (hide x :: l) (by intro y hy; exact h y (by simp [hy])))
    rw [Nat.add_comm 1] at b
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.nil_append,
      List.length_cons,List.cons_append] using b

theorem visits (v w : Word) (l : Strip) :
    Path prep (view 5 l ((v.map seen).map showCell ++ (raw 8 w ++ [.blank])))
      (v.length+1) (view 6 (((v.map seen).map hide).reverse ++ l) (raw 8 w ++ [.blank])) := by
  have a := forward v (fun b => showCell (seen b)) (fun b => hide (seen b)) l
    (raw 8 w ++ [Symbol.blank]) (M := prep) (p := 5) rfl (by intro b; cases b <;> rfl)
  simp only [List.map_map,List.map_reverse,Function.comp_def] at a ⊢
  refine join a ?_
  cases w <;> exact stay _ _ rfl rfl

end ATL.Complexity.FieldPrep
