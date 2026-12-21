import ATL.Encoding.ListedProjectGroups

namespace ATL.Encoding.Listed.Wire.Pull.Project.Resolve
open Forward Stack
variable {k p q : Nat}

def time (r : Row k p q) := duration r (fullProfiles r.menus)+1
def finish (r : Row k p q) (o : Word) :=
  st .done ⟨r.run.ok,.zero⟩
    (data [] [] (marks (indexWidth q)) (push (output r (fullProfiles r.menus)) o) k 0 0)

theorem first (r : Row k p q) (hk : 0 < k) (o : Word) :
    let a := boot k q (Batch.table r) o true
    drive (time r) a = finish r o ∧
    ∀ n, prog.final (drive n a).pc = true ↔ time r ≤ n := by
  have t := groups r hk (fullProfiles r.menus) o true
  rw [Bool.true_and] at t
  exact Forward.Local.halt prog t rfl rfl rfl

theorem correct (r : Row k p q) (hk : 0 < k) (ok : r.Valid) (js : List r.Profile) :
    output r js = (r.emit js).bits := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨t,h⟩ := ok j
    have e := (r.evaluate_iff j t).mpr h
    have a := (singleton _ (present r j hk) t).mpr e
    rw [show output r (j::js) = (hits (fields r j)).flatten ++ output r js from rfl,
      a,ih,Row.emit,e]
    simp [code,← putIndex_append]

theorem field_le (xs : List (List (Fin q))) (x : List (Fin q)) (h : x ∈ xs) :
    (field x).length ≤ (menuBits xs).length := by
  have e : (field x).length ≤ (rest xs).length := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      rw [show rest (a::xs) = field a ++ rest xs from rfl,List.length_append]
      rcases List.mem_cons.mp h with rfl|t
      · omega
      · have := ih t; omega
  rw [menuBits,List.length_append]
  omega

theorem selected_le (r : Row k p q) (j : r.Profile) (as : List (Fin k)) :
    (selected r j as).length ≤ (directory r as).length := by
  simp only [selected,Row.select_spec,List.flatMap_map,directory]
  induction as with
  | nil => exact Nat.le_refl _
  | cons i as ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append]
    exact Nat.add_le_add (field_le _ _ (List.get_mem _ _)) ih

def budget (D d E : Nat) := E*(2^d * (5*D+2*d+5)+1)+1

theorem bound (r : Row k p q) :
    time r ≤ budget (Batch.menus r).length (indexWidth q) (entries r.menus) := by
  have aux (js : List r.Profile) : duration r js ≤
      js.length*(2^indexWidth q*(5*(Batch.menus r).length+2*indexWidth q+5)+1) := by
    induction js with
    | nil => exact Nat.zero_le _
    | cons j js ih =>
      have h := cap (fields r j)
      have a : (rest (fields r j)).length ≤ (Batch.menus r).length :=
        selected_le r j (List.finRange k)
      rw [show duration r (j::js) = charge (fields r j) + duration r js from rfl,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega)))
  have g := aux (fullProfiles r.menus)
  rw [fullProfiles_length] at g
  exact Nat.succ_le_succ g

end ATL.Encoding.Listed.Wire.Pull.Project.Resolve
