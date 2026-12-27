import ATL.Complexity.ImplicitStreamWidths

/-! Menu lengths are unary and include the delimiter. -/
namespace ATL.Complexity.Implicit.Stream
open Encoding ATSStack
open ATSPromise.Syntax (Q K pos)
open ATSPrintIndex (unary)

variable (m : Phase)
local notation "walk" => Program.Path (table m)
open Listed

theorem value (w : Word) (v n r p k b z t : Nat) :
    walk (atPos .value (putHeader v w) n r p k 0 b z t) (v+1)
      (atPos .menus w n r p k 0 b z t) := by
  induction v with
  | zero => exact .step (congrArg (State.mk _) (by funext i; cases i with | body j => cases j <;> rfl | _ => rfl))
  | succ v ih =>
    have h : walk (atPos .value (putHeader (v+1) w) n r p k 0 b z t) 1
        (atPos .value (putHeader v w) n r p k 0 b z t) := by
      exact .step (congrArg (State.mk _) (by funext i; cases i with | body j => cases j <;> rfl | _ => rfl))
    exact (h.trans ih).mono (by omega)

def sizes (xs : List Block.Positive) := xs.flatMap Field.positive.bits

theorem menus (xs : List Block.Positive) (w : Word) (n r p b z t : Nat) :
    walk (atPos .menus (sizes xs ++ w) n r p xs.length 0 b z t)
      (2*(sizes xs).length+1) (atPos .saveMenus w n r p 0 0 b z (t+xs.length)) := by
  induction xs generalizing t with
  | nil => exact .step rfl
  | cons x xs ih =>
    let u := sizes xs ++ w
    have e : sizes (x::xs) ++ w = putHeader x.val u := by
      simp only [sizes,List.flatMap_cons,Field.positive,Block.positive,
        ← putHeader_append,List.nil_append,u]
    have h : walk (atPos .menus (putHeader x.val u) n r p (xs.length+1) 0 b z t) 1
        (atPos .value (putHeader x.val u) n r p xs.length 0 b z (t+1)) := by
      exact .step (congrArg (State.mk _) (by funext i; cases i with | body j => cases j <;> rfl | _ => rfl))
    rw [e,List.length_cons,show t+(xs.length+1) = t+1+xs.length by omega]
    exact ((h.trans (value m u x.val n r p xs.length b z (t+1))).trans (ih _)).mono
      (by simp only [sizes,List.flatMap_cons,Field.positive,Block.positive,List.length_append,
        putHeader_length]; omega)

def following : Phase → Phase | .menus => .done | _ => .count

theorem putBack (w : Word) (n r p k b z t : Nat) :
    walk (atPos .saveMenus w n r p k 0 b z t) (t+1)
      (atPos (following m) w n r p (k+t) 0 b z 0) := by
  induction t generalizing k with
  | zero => cases m <;> exact .step rfl
  | succ t ih =>
    have h : walk (atPos .saveMenus w n r p k 0 b z (t+1)) 1
        (atPos .saveMenus w n r p (k+1) 0 b z t) := by
      exact .step (congrArg (State.mk _) (by funext i; cases i with | body j => cases j <;> rfl | _ => rfl))
    rw [show k+t.succ = k+1+t by omega]
    exact (h.trans (ih _)).mono (by omega)

theorem sizes_bound (xs : List Block.Positive) : xs.length ≤ (sizes xs).length := by
  induction xs <;> simp only [sizes,List.flatMap_cons,List.length_append,List.length_cons,
    Field.positive,Block.positive,putHeader_length] at * <;> first | exact Nat.zero_le _ | omega

theorem allMenus (xs : List Block.Positive) (w : Word) (n r p b z : Nat) :
    walk (atPos .menus (sizes xs ++ w) n r p xs.length 0 b z 0)
      (3*(sizes xs).length+2) (atPos (following m) w n r p xs.length 0 b z 0) := by
  have x := menus m xs w n r p b z 0
  have y := putBack m w n r p 0 b z xs.length
  rw [Nat.zero_add] at x y
  have := sizes_bound xs
  exact (x.trans y).mono (by omega)

end ATL.Complexity.Implicit.Stream
