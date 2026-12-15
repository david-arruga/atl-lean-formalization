import ATL.Complexity.TableHandoff
import ATL.Encoding.FlatTable

/-! The directory discharges part of the decision problem. Any
continuation must also cover malformed payloads, even the empty word. -/
namespace ATL.Complexity.DirectoryDecision
open Encoding Block DecisionLink DecisionSeq DirectoryPrefix TableHandoff

theorem successor (x : GameInput) (j : Joint (x.rows (first x)).menus) :
    FlatTable.lookup x.states.val (x.rows (first x)).menus (remaining x) j =
      some ((x.rows (first x)).next j) :=
  FlatTable.lookup_eq _ _ _ _

variable {n : Nat} {N : Machine n 3} {T : Nat → Nat}

def Solves (N : Machine n 3) (T : Nat → Nat) : Prop :=
  ∀ w r, parse w = some r →
    ∃ t ≤ T w.length, ∃ j v,
      Call N (w.length-r.length : Nat) (Machine.initialTape w) t (modelCheck w) j v

theorem composed (h : Solves N T) :
    (follow machine N).DecidesWithin (fun w => modelCheck w = true)
      (fun m => 24*(m+2)^2+T m) := by
  intro w
  have a := reads w
  cases e : parse w with
  | none =>
    rw [e] at a
    obtain ⟨t,le,_,_,p⟩ := a
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),false,
      (initial (fail N p)).1,by simp [reject e]⟩
  | some r =>
    rw [e] at a
    obtain ⟨_,_,t,le,p⟩ := a
    obtain ⟨s,u,_,_,q⟩ := h w r e
    exact ⟨t+s,Nat.add_le_add le u,_,(initial (pass p q)).1,Iff.rfl⟩

theorem polynomial (h : Solves N T) (c d : Nat) (bound : ∀ m, T m ≤ c*(m+2)^d) :
    InP (fun w => modelCheck w = true) := by
  apply InP.of_bound ⟨_,_,_,composed h⟩ (24+c) (2+d)
  intro m
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.le_trans (bound m) (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (by omega))))

end ATL.Complexity.DirectoryDecision
