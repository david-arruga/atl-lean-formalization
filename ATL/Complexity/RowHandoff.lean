import ATL.Complexity.GamePrefix

/-! Quadratic prefix decision and the residual machine obligation for
explicit model checking. The row suffix need not be well formed. -/
namespace ATL.Complexity.RowHandoff
open Encoding Block DecisionLink DecisionSeq GamePrefix

theorem quadratic (n : Nat) : limit n ≤ 16*(n+2)^2 := by
  simp only [limit,StartIndex.total,StartIndex.time,WidthCheck.limit,WidthLoop.budget,
    CompareLoop.cost,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,
    Nat.mul_left_comm n 4,Nat.mul_left_comm n 6]
  omega

theorem complete (w : Word) :
    ∃ t ≤ 16*(w.length+2)^2, machine.FirstHalt w t (parse w).isSome ∧
      ∀ r, parse w = some r →
        (machine.run w t).head + (r.length : Int) = w.length ∧
        (machine.run w t).tape = Machine.initialTape w := by
  cases h : parse w with
  | none =>
    obtain ⟨t,le,_,_,p⟩ := failure w h
    exact ⟨t,Nat.le_trans le (quadratic w.length),(initial p).1,by simp⟩
  | some r =>
    obtain ⟨k,p,q,s,rfl⟩ := (exact_parse ..).mp h
    obtain ⟨t,le,call⟩ := success k p q s r
    obtain ⟨halt,head,tape⟩ := initial call
    refine ⟨t,Nat.le_trans le (quadratic _),halt,?_⟩
    intro v hv
    cases hv
    exact ⟨by rw [head,word_length,Int.natCast_add],tape⟩

theorem prefix_inP : InP (fun w => (parse w).isSome = true) := by
  apply InP.of_bound (T := fun n => 16*(n+2)^2) _ 16 2 (fun _ => Nat.le_refl _)
  refine ⟨_,_,machine,fun w => ?_⟩
  obtain ⟨t,le,halt,_⟩ := complete w
  exact ⟨t,le,_,halt,Iff.rfl⟩

def rowsAndFormula (x : GameInput) :=
  ((rowBlock x.players.val x.atoms.val x.states.val).seq x.states.val).bits x.rows ++
    putTree x.formula []

theorem encoded (x : GameInput) : parse (encodeGame x) = some (rowsAndFormula x) := by
  have eq : encodeGame x = word x.players x.atoms x.states x.start (rowsAndFormula x) := by
    unfold encodeGame word GameHeaders.bits rowsAndFormula
    simp only [index,← putIndex_append,List.nil_append]
  rw [eq,parsed]

theorem reject {w : Word} (h : parse w = none) : modelCheck w = false := by
  cases e : modelCheck w with
  | false => rfl
  | true =>
    obtain ⟨x,rfl,_⟩ := (modelCheck_iff w).mp e
    rw [encoded] at h
    contradiction

variable {n : Nat} {N : Machine n 3} {T : Nat → Nat}

def Solves (N : Machine n 3) (T : Nat → Nat) : Prop :=
  ∀ (k p q : Positive) (s : Fin q.val) (r : Word),
    let w := word k p q s r
    ∃ t ≤ T w.length, ∃ j v, Call N (cut k p q) (Machine.initialTape w) t (modelCheck w) j v

theorem composed (h : Solves N T) :
    (follow machine N).DecidesWithin (fun w => modelCheck w = true)
      (fun m => 16*(m+2)^2+T m) := by
  intro w
  cases e : parse w with
  | none =>
    obtain ⟨t,le,_,_,call⟩ := failure w e
    exact ⟨t,Nat.le_trans (Nat.le_trans le (quadratic _)) (Nat.le_add_right ..),
      false,(initial (fail N call)).1,by simp [reject e]⟩
  | some r =>
    obtain ⟨k,p,q,s,rfl⟩ := (exact_parse ..).mp e
    obtain ⟨t,le,call⟩ := success k p q s r
    obtain ⟨u,le',_,_,tail⟩ := h k p q s r
    exact ⟨t+u,Nat.add_le_add (Nat.le_trans le (quadratic _)) le',_,
      (initial (pass call tail)).1,Iff.rfl⟩

theorem polynomial (h : Solves N T) (c d : Nat) (bound : ∀ m, T m ≤ c*(m+2)^d) :
    InP (fun w => modelCheck w = true) := by
  apply InP.of_bound ⟨_,_,_,composed h⟩ (16+c) (2+d)
  intro m
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.le_trans (bound m) (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (by omega))))

end ATL.Complexity.RowHandoff
