/-! Nondependent control dispatch. Matching the underlying numeral
avoids evaluating earlier branches of the induction-based Fin.cases.
The two selectors are extensionally equal at every control. -/
namespace ATL.Complexity.ControlCase
variable {n : Nat} {α : Type}

def pick (z : α) (s : Fin n → α) : Fin (n+1) → α
  | ⟨0,_⟩ => z
  | ⟨i+1,h⟩ => s ⟨i,Nat.lt_of_succ_lt_succ h⟩

@[simp]
theorem zero (z : α) (s : Fin n → α) : pick z s 0 = z := rfl

@[simp]
theorem succ (z : α) (s : Fin n → α) (i : Fin n) : pick z s i.succ = s i := rfl

theorem agrees (z : α) (s : Fin n → α) :
    pick z s = Fin.cases (motive := fun _ => α) z s := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

end ATL.Complexity.ControlCase
