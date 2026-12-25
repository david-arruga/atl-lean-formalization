import ATL.Model.MooreSatisfiability

/-! REP-006 boundary tests. One factor is infinite. An agent may inspect
another coordinate, but cannot copy another simultaneous action. -/
namespace MooreMenus
open ATL.Model.Moore

def L (a : Fin 2) : Type := match a.val with
  | 0 => Nat
  | _ + 1 => Bool

def pair (n : Nat) (b : Bool) : States L
  | ⟨0, _⟩ => n
  | ⟨_ + 1, _⟩ => b

def count (s : States L) (a : Fin 2) : Nat :=
  if Bool.and (a == 0) (s 1) then 3 else 2

def good : Frame 2 (States L) where
  count := count
  positive _ _ := by unfold count; split <;> decide
  next s j := pair (Nat.add (s 0) (j 0).val) (Nat.beq (s 0) (j 1).val)

theorem varying : Local good ∧ ∃ x y, good.count x 0 ≠ good.count y 0 := by
  constructor
  · apply (local_iff_agreement good).mpr
    intro s j k a h
    have e : a = 0 ∨ a = 1 := by omega
    rcases e with rfl | rfl
    · exact congrArg (fun u : Fin (count s 0) => Nat.add (s 0) u.val) h
    · exact congrArg (fun u : Fin (count s 1) => Nat.beq (s 0) u.val) h
  · exact ⟨pair 0 true, pair 0 false, by decide⟩

def leak : Frame 2 (States (fun _ : Fin 2 => Bool)) where
  count _ _ := 2
  positive _ _ := by decide
  next _ j _ := (j 1).val == 1

theorem reject : ¬ Local leak := by
  intro h
  have contra := (local_iff_agreement leak).mp h (fun _ => false)
    (fun _ => (0 : Fin 2)) (fun a => a) 0 rfl
  exact Bool.false_ne_true contra

#print axioms varying
#print axioms reject
end MooreMenus
