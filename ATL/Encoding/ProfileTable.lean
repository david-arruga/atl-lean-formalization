import ATL.Encoding.Block
import ATL.Model.FinitePredecessor

/-! A successor table is a function on joint profiles. Its binary order is
exactly the full enumeration used by the finite predecessor. -/
namespace ATL.Encoding
open Block

abbrev Menus (k : Nat) := Fin k → Positive
variable {k q : Nat}
abbrev Joint (d : Menus k) := (a : Fin k) → Fin (d a).val

def fullProfiles (d : Menus k) : List (Joint d) :=
  FiniteCGS.profiles (fun i => (d i).val) fun i => List.finRange (d i).val

theorem mem_fullProfiles (d : Menus k) (j : Joint d) : j ∈ fullProfiles d :=
  FiniteCGS.mem_profiles _ _ j fun _ => List.mem_finRange _

def tailMenus (d : Menus (k+1)) : Menus k := fun i => d i.succ

def joinMove {d : Menus (k+1)} (a : Fin (d 0).val) (j : Joint (tailMenus d)) :
    Joint d := Fin.cases a j

theorem fullProfiles_succ (d : Menus (k+1)) :
    fullProfiles d = (List.finRange (d 0).val).flatMap fun a =>
      (fullProfiles (tailMenus d)).map (joinMove (d := d) a) := by
  unfold fullProfiles
  rw [FiniteCGS.profiles]
  rfl

theorem fullProfiles_nodup (d : Menus k) : (fullProfiles d).Nodup := by
  induction k with
  | zero => simp [fullProfiles, FiniteCGS.profiles]
  | succ k ih =>
    rw [fullProfiles_succ]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp ?_ (ih (tailMenus d))
      intro x y h e
      exact h (funext fun i => congrFun e i.succ)
    · refine List.Pairwise.imp ?_ (List.nodup_finRange _)
      intro a b h x hx y hy e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact h (congrFun e 0)

def entries : {k : Nat} → Menus k → Nat
  | 0, _ => 1
  | _+1, d => entries (tailMenus d) * (d 0).val

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β)
    (n : Nat) (h : ∀ a, (f a).length = n) : (xs.flatMap f).length = n * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, h, Nat.mul_succ, Nat.add_comm]

theorem fullProfiles_length (d : Menus k) : (fullProfiles d).length = entries d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fullProfiles_succ, flat_length _ _ (entries (tailMenus d)) (by simp [ih]),
      List.length_finRange, entries]

/-- Divide the available budget as each factor is encountered. No product
or profile list is constructed and a zero budget stops immediately. -/
def fits : {k : Nat} → Menus k → Nat → Bool
  | 0, _, b => decide (1 ≤ b)
  | _+1, d, b => decide (0 < b) && fits (tailMenus d) (b / (d 0).val)

theorem entries_pos (d : Menus k) : 0 < entries d := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (ih (tailMenus d)) (d 0).property

theorem fits_iff (d : Menus k) (b : Nat) : fits d b = true ↔ entries d ≤ b := by
  induction k generalizing b with
  | zero => simp [fits, entries]
  | succ k ih =>
    rw [fits, Bool.and_eq_true, decide_eq_true_eq, ih, Nat.le_div_iff_mul_le (d 0).property,
      ← show entries d = _ from entries.eq_2 k d]
    exact and_iff_right_of_imp (Nat.lt_of_lt_of_le (entries_pos d))

def tableBlock (q : Nat) : {k : Nat} → (d : Menus k) → Block (Joint d → Fin q)
  | 0, _ => (index q).transport (fun f => f (fun i => Fin.elim0 i)) (fun a _ => a)
      (by
        intro f
        funext j
        exact congrArg f (funext fun i => Fin.elim0 i)) (fun _ => rfl)
  | _+1, d => ((tableBlock q (tailMenus d)).seq (d 0).val).transport
      (fun f a t => f (joinMove a t)) (fun g j => g (j 0) (fun i => j i.succ))
      (by
        intro f
        funext j
        exact congrArg f (funext (Fin.cases rfl (fun _ => rfl)))) (fun _ => rfl)

theorem tableBlock_order (d : Menus k) (f : Joint d → Fin q) :
    (tableBlock q d).bits f = (fullProfiles d).flatMap fun j => putIndex (f j) [] := by
  induction k with
  | zero => simp [fullProfiles, FiniteCGS.profiles, tableBlock, transport, index]
  | succ k ih =>
    rw [fullProfiles_succ, List.flatMap_assoc, tableBlock]
    simp only [transport, seq_bits, ih, List.flatMap_map]

theorem tableBlock_length (d : Menus k) (f : Joint d → Fin q) :
    ((tableBlock q d).bits f).length = entries d * indexWidth q := by
  rw [tableBlock_order, flat_length _ _ (indexWidth q) (by simp [putIndex_length]),
    fullProfiles_length, Nat.mul_comm]

end ATL.Encoding
