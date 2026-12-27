import ATL.Complexity.ImplicitStreamMenus

/-! Every guard leaves enough tokens to read the entire remaining input. -/
namespace ATL.Complexity.Implicit.Stream
open Encoding ATSStack
open ATSPromise.Syntax (Q K pos)
open ATSPrintIndex (unary)

variable (m : Phase)
local notation "walk" => Program.Path (table m)
open Listed
variable {k q : Nat}

def rule (k q : Nat) := (Wire.field k).pair (Field.dest q)
def series (xs : Guarded.Rules k q) := xs.flatMap (rule k q).bits

theorem rules (xs : Guarded.Rules k q) (w : Word) (n r p : Nat)
    (h : (series xs ++ w).length ≤ n) :
    ∃ j, w.length ≤ j ∧ walk
      (atPos .rules (series xs ++ w) n r p k xs.length (indexWidth k) (indexWidth q) 0)
      (4*(series xs).length)
      (atPos .rules w j r p k 0 (indexWidth k) (indexWidth q) 0) := by
  induction xs generalizing n with
  | nil => exact ⟨n,h,.refl _⟩
  | cons x xs ih =>
    obtain ⟨g,i⟩ := x
    let u := putIndex i [] ++ (series xs ++ w)
    have e : series ((g,i)::xs) ++ w = Wire.put g u := by
      change ((Wire.put g [] ++ putIndex i []) ++ series xs) ++ w = _
      rw [List.append_assoc,List.append_assoc,← Wire.append,List.nil_append]
    rw [e,Wire.length] at h
    have l : (putIndex i []).length = indexWidth q := by simp [putIndex_length]
    have z : u.length = indexWidth q + (series xs ++ w).length := by
      unfold u; rw [List.length_append,l]
    obtain ⟨j,b,t⟩ := ih (n-g.size) (by omega)
    have f := one m g u (n-g.size) r p xs.length (indexWidth q)
    rw [Nat.sub_add_cancel (by omega)] at f
    have d := dest m false (putIndex i []) (series xs ++ w) (n-g.size) r p k xs.length
      (indexWidth k) (indexWidth q) l
    refine ⟨j,b,?_⟩
    rw [e,List.length_cons]
    apply ((f.trans d).trans t).mono
    have c := congrArg List.length e
    rw [List.length_append,Wire.length] at c
    rw [Wire.length]
    have := Wire.positive g
    simp only [List.length_append] at z
    omega

theorem count (w : Word) (n r p k a b z v : Nat) :
    walk (atPos .count (putHeader v w) n r p k a b z 0) (v+1)
      (atPos .rules w n r p k (a+v) b z 0) := by
  induction v generalizing a with
  | zero => exact .step (congrArg (State.mk _) (by funext i; cases i with | body j => cases j <;> rfl | _ => rfl))
  | succ v ih =>
    have h : walk (atPos .count (putHeader (v+1) w) n r p k a b z 0) 1
        (atPos .count (putHeader v w) n r p k (a+1) b z 0) := by
      exact .step (congrArg (State.mk _) (by funext i; cases i with | body j => cases j <;> rfl | _ => rfl))
    rw [show a+v.succ = a+1+v by omega]
    exact (h.trans (ih _)).mono (by omega)

end ATL.Complexity.Implicit.Stream
