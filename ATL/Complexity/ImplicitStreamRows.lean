import ATL.Complexity.ImplicitStreamRules

/-! Read a mandatory fallback even with no rules. Pay row overhead from positive label width. -/
namespace ATL.Complexity.Implicit.Stream
open Encoding ATSStack
open ATSPromise.Syntax (Q K pos)
open ATSPrintIndex (unary)

open Listed
variable {k p q : Nat}
local notation "walk" => Program.Path (table Phase.rows)
set_option maxHeartbeats 800000

theorem program (x : Guarded.Program k q) (w : Word) (n r p : Nat)
    (h : ((Wire.program k q).bits x ++ w).length ≤ n) :
    ∃ j, w.length ≤ j ∧ walk
      (atPos .count ((Wire.program k q).bits x ++ w) n r p k 0 (indexWidth k) (indexWidth q) 0)
      (4*((Wire.program k q).bits x).length+3)
      (atPos .rows w j r p k 0 (indexWidth k) (indexWidth q) 0) := by
  let v := putIndex x.fallback [] ++ w
  have e : (Wire.program k q).bits x ++ w =
      putHeader x.rules.length (series x.rules ++ v) := by
    change ((rule k q).list.bits x.rules ++ putIndex x.fallback []) ++ w = _
    rw [List.append_assoc,ATSPromise.Skip.form]
    rfl
  have l : (putIndex x.fallback []).length = indexWidth q := by simp [putIndex_length]
  have f : v.length = indexWidth q + w.length := by unfold v; rw [List.length_append,l]
  have g := congrArg List.length e
  rw [List.length_append,putHeader_length,List.length_append] at g
  rw [e,putHeader_length] at h
  obtain ⟨j,b,t⟩ := rules .rows x.rules v n r p (by omega)
  have c := count .rows (series x.rules ++ v) n r p k 0 (indexWidth k) (indexWidth q) x.rules.length
  rw [Nat.zero_add] at c
  have d : walk (atPos .rules v j r p k 0 (indexWidth k) (indexWidth q) 0) 1
      (atPos (.dest true) v j r p k 0 (indexWidth k) (indexWidth q) 0) := .step rfl
  have y := dest .rows true (putIndex x.fallback []) w j r p k 0 (indexWidth k) (indexWidth q) l
  refine ⟨j,by omega,?_⟩
  rw [e]
  exact (((c.trans t).trans d).trans y).mono (by omega)

def moves (x : Guarded.Row k p q) := (List.finRange k).map x.menus

theorem row (hp : 0 < p) (x : Guarded.Row k p q) :
    (Wire.row k p q hp).bits x =
      x.labels.toList ++ (sizes (moves x) ++ (Wire.program k q).bits x.program) := by
  unfold sizes moves
  rw [List.flatMap_map]
  rfl

def lines (hp : 0 < p) (xs : List (Guarded.Row k p q)) := xs.flatMap (Wire.row k p q hp).bits

theorem rows (hp : 0 < p) (xs : List (Guarded.Row k p q)) (w : Word) (n : Nat)
    (h : (lines hp xs ++ w).length ≤ n) :
    ∃ j, walk
      (atPos .rows (lines hp xs ++ w) n xs.length p k 0 (indexWidth k) (indexWidth q) 0)
      (10*(lines hp xs).length+1)
      (atPos .done w j 0 p k 0 (indexWidth k) (indexWidth q) 0) := by
  induction xs generalizing n with
  | nil => exact ⟨n,.step rfl⟩
  | cons x xs ih =>
    let v := lines hp xs ++ w
    let u := (Wire.program k q).bits x.program ++ v
    let y := sizes (moves x) ++ u
    have e : lines hp (x::xs) ++ w = x.labels.toList ++ y := by
      simp only [lines,List.flatMap_cons,row,List.append_assoc,y,u,v]
    have l := congrArg List.length e
    simp only [y,u,v,List.length_append,Vector.length_toList] at l
    rw [List.length_append] at h
    obtain ⟨j,g,t⟩ := program x.program v n xs.length p
      (by simp only [v,List.length_append]; omega)
    obtain ⟨i,d⟩ := ih j g
    have b : walk (atPos .rows (x.labels.toList ++ y) n (xs.length+1) p k 0 (indexWidth k) (indexWidth q) 0)
        1 (atPos .labels (x.labels.toList ++ y) n xs.length p k 0 (indexWidth k) (indexWidth q) 0) := by
      exact .step (congrArg (State.mk _) (by funext i; cases i with | body j => cases j <;> rfl | _ => rfl))
    have a := labels .rows x.labels.toList y n xs.length (indexWidth q) k 0 (indexWidth k)
      p Vector.length_toList
    have c := allMenus .rows (moves x) u n xs.length p (indexWidth k) (indexWidth q)
    rw [show (moves x).length = k by simp [moves]] at c
    refine ⟨i,?_⟩
    rw [e,List.length_cons]
    exact ((((b.trans a).trans c).trans t).trans d).mono (by omega)

end ATL.Complexity.Implicit.Stream
