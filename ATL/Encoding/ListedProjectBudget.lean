import ATL.Encoding.ListedProjectRecords
import ATL.Encoding.ArrivalLocalHalt

namespace ATL.Encoding.Listed.Wire.Pull.Project.Batch
open Forward Header
variable {k p q : Nat}

open Selection

theorem fee_eq (xs : List (List (Fin q))) (i : Fin xs.length) :
    fee xs i.val = xs.length + traverse xs + 2 + 2*(lookup xs i.val).2 +
      (build i.val).digits.length := by
  have a := addition_time 0 i.val
  rw [Nat.zero_add,show countTime 0 = 0 from rfl,Nat.zero_add] at a
  have h := breakdown xs i
  rw [exact_price xs _ i.isLt] at *
  unfold charge price at h
  simp only [fee,a,countTime,price,Radix.visits] at *
  omega

theorem fee_le (xs : List (List (Fin q))) (i : Fin xs.length) :
    i.val+1+fee xs i.val ≤ 16*(menuBits xs).length := by
  rw [fee_eq,exact_price xs _ i.isLt,menuBits,List.length_append,putHeader_length]
  have := traversal xs
  have := linear i.val
  have := size_build i.val
  omega

theorem path_le (r : Row k p q) (j : r.Profile) (as : List (Fin k)) :
    (unary r j as).length + fees r j as ≤ 16*(directory r as).length := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    have h := fee_le (r.moves a) (j a)
    rw [show unary r j (a::as) = putHeader (j a).val (unary r j as) from rfl,putHeader_length,
      show fees r j (a::as) = fee (r.moves a) (j a).val + fees r j as from rfl,
      show directory r (a::as) = menuBits (r.moves a) ++ directory r as from rfl,List.length_append]
    omega

theorem sum_le (r : Row k p q) (js : List r.Profile) (as : List (Fin k)) :
    sumTime r js as ≤ js.length*(17*(directory r as).length+5) := by
  induction js with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    have := path_le r j as
    rw [show sumTime r (j::js) as = recordTime r j as + sumTime r js as from rfl,
      List.length_cons,Nat.succ_mul,recordTime]
    omega

def menus (r : Row k p q) := directory r (List.finRange k)
def table (r : Row k p q) := result r (fullProfiles r.menus) (List.finRange k)
def duration (r : Row k p q) := sumTime r (fullProfiles r.menus) (List.finRange k)+1

def start (r : Row k p q) (w o : Word) :=
  beginRow q (menus r ++ w) o (Layer.stream (ActionBits.store r.menus))

def finish (r : Row k p q) (w o : Word) :=
  atPC .done (store q (menus r ++ w) [] [] [] (push (table r) o) 0) [] []

theorem first (r : Row k p q) (w o : Word) :
    drive (duration r) (start r w o) = finish r w o ∧
    ∀ n, prog.final (drive n (start r w o)).pc = true ↔ duration r ≤ n := by
  have h := all r (fullProfiles r.menus) (List.finRange k) w o []
  rw [List.append_nil,← order] at h
  exact Forward.Local.halt prog h rfl rfl rfl

theorem physical (r : Row k p q) (w o : Word) :
    Forward.Local.after prog (2*duration r) (Forward.Local.install (start r w o)) =
      Forward.Local.install (finish r w o) ∧
    (∀ n, Forward.Local.stopped prog (Forward.Local.after prog n
      (Forward.Local.install (start r w o))).phase = true ↔ 2*duration r ≤ n) ∧
    2*duration r ≤ 2*(entries r.menus*(17*(menus r).length+5)+1) := by
  obtain ⟨eq,h⟩ := Forward.Local.physical prog (first r w o)
  refine ⟨eq,h,?_⟩
  have := sum_le r (fullProfiles r.menus) (List.finRange k)
  rw [fullProfiles_length] at this
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ this)

end ATL.Encoding.Listed.Wire.Pull.Project.Batch
