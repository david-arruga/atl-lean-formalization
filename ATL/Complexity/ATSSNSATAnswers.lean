import ATL.Complexity.ATSSNSATLanding

/-! Each question quantifies only its own local variables. Earlier
answers are parameters shared by all occurrences. The evaluator is a
definition of the source language and is never executed by the reduction. -/
namespace ATL.Complexity.ATSSNSAT
open Encoding.Guarded
variable {m n p : Nat} (x : Instance m n p) (r : Fin p)

def Satisfied (v : Var m p → Bool) :=
  ∀ j, marked x r j (bits x r j v)

def Question (z : Fin p → Bool) :=
  ∃ u : Fin m → Bool, Satisfied x r (Sum.elim u z)

def Honest (z : Fin p → Bool) (v : Var m p → Bool) :=
  ∀ i : Fin p, i.val < r.val → v (.inr i) = z i

theorem on_clause (v w : Var m p → Bool)
    (local_eq : ∀ i, v (.inl i) = w (.inl i))
    (previous : ∀ i : Fin p, i.val < r.val → v (.inr i) = w (.inr i))
    (j : Fin n) : bits x r j v = bits x r j w := by
  funext k
  unfold bits
  cases e : (x.clause r j k).1 with
  | inl i => exact local_eq i
  | inr i => exact previous i (x.earlier r j k i e)

theorem honest_iff (z : Fin p → Bool) :
    Question x r z ↔ ∃ v, Satisfied x r v ∧ Honest r z v := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨Sum.elim u z,h,fun _ _ => rfl⟩
  · rintro ⟨v,h,ok⟩
    refine ⟨fun i => v (.inl i),fun j => ?_⟩
    have e := on_clause x r v (Sum.elim (fun i => v (.inl i)) z)
      (fun _ => rfl) ok j
    rw [← e]
    exact h j

theorem question_congr {z w : Fin p → Bool}
    (h : ∀ i : Fin p, i.val < r.val → z i = w i) :
    Question x r z ↔ Question x r w := by
  rw [honest_iff,honest_iff]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  exact ⟨fun e i lt => (e i lt).trans (h i lt),
    fun e i lt => (e i lt).trans (h i lt).symm⟩

def ask (z : Fin p → Bool) (i : Fin p) : Bool :=
  (Cube.vertices m).any fun u =>
    (List.finRange n).all fun j =>
      (List.finRange 3).any fun k =>
        bits x i j (Sum.elim u z) k == (x.clause i j k).2

theorem ask_iff (z : Fin p → Bool) : ask x z r = true ↔ Question x r z := by
  simp [ask,Question,Satisfied,marked,Cube.vertices_mem]

def rounds : Nat → Fin p → Bool
  | 0 => fun _ => false
  | d+1 => ask x (rounds d)

theorem ask_eq {z w : Fin p → Bool}
    (h : ∀ i : Fin p, i.val < r.val → z i = w i) :
    ask x z r = ask x w r := by
  apply Bool.eq_iff_iff.mpr
  rw [ask_iff,ask_iff]
  exact question_congr x r h

theorem stable (d i j : Nat) (lt : r.val < d) (hi : d ≤ i) (hj : d ≤ j) :
    rounds x i r = rounds x j r := by
  induction d generalizing i j r with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [rounds,rounds]
        exact ask_eq x r fun u hu => ih u i j (by omega) (by omega) (by omega)

def answer := rounds x p

def Solves (z : Fin p → Bool) := ∀ i, z i = true ↔ Question x i z

theorem solves : Solves x (answer x) := by
  intro i
  have e : answer x i = ask x (answer x) i :=
    stable x i p p (p+1) i.isLt (Nat.le_refl _) (by omega)
  rw [e,ask_iff]

theorem unique (z : Fin p → Bool) (h : Solves x z) : z = answer x := by
  have agreement (d : Nat) : ∀ i : Fin p, i.val < d → z i = answer x i := by
    induction d with
    | zero => intro i hi; omega
    | succ d ih =>
      intro i hi
      apply Bool.eq_iff_iff.mpr
      rw [h i,solves x i]
      exact question_congr x i fun j hj => ih j (by omega)
  exact funext fun i => agreement p i i.isLt

end ATL.Complexity.ATSSNSAT
