import ATL.Complexity.SATBankLoop

/-! Final acceptance can use a destructive test after stabilization.
Clear precisely the live rows whose first mask bit is set. The commit
flag then reports existence of a row containing the root. -/
namespace ATL.Complexity.SATRootSlot
open Encoding SATChoices SATLive SATTableCounter TypeElimination

def clear (v : Word) (ws : List Word) :=
  v.zipWith (fun b (w : Word) => b && !(w.headD false)) ws

theorem first {k p : Nat} (f : InputFormula k p) :
    ∃ ys, closure f = f :: ys ∧ f ∉ ys := by
  have head : ∃ ys, closure f = f :: ys := by
    rw [closure_preorder]
    cases f <;> simp only [preorder,List.flatMap_cons,expansion,List.cons_append,
      List.eraseDups_cons] <;> exact ⟨_,rfl⟩
  obtain ⟨ys,e⟩ := head
  have nd := (closure_size f).1
  rw [e,List.nodup_cons] at nd
  exact ⟨ys,e,nd.1⟩

theorem root {k p : Nat} (f : InputFormula k p) (w : Word) :
    decide (f ∈ pick (closure f) w) = w.headD false := by
  obtain ⟨ys,e,h⟩ := first f
  have sub (xs : List (InputFormula k p)) (u : Word) : pick xs u ⊆ xs := by
    induction xs generalizing u with
    | nil => cases u <;> simp [pick]
    | cons a xs ih =>
      cases u with
      | nil => simp [pick]
      | cons b u =>
        cases b <;> simp only [pick,if_true,Bool.false_eq_true,if_false] <;>
          have := ih u <;> grind
  rw [e]
  cases w with
  | nil => simp [pick]
  | cons b w =>
    have ne : f ∉ pick ys w := fun m => h (sub ys w m)
    cases b <;> simp [pick,ne]

theorem changed (x : FormulaInput) (v : Word) (ws : List Word) (len : v.length = ws.length) :
    (v != clear v ws) =
      (pick (ws.map (pick (closure x.tree))) v).any (fun r => decide (x.tree ∈ r)) := by
  induction v generalizing ws with
  | nil => simp [clear,pick]
  | cons b v ih =>
    cases ws with
    | nil => simp at len
    | cons w ws =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      have eq := ih ws len
      unfold clear at *
      cases b <;> simp [pick,root,← eq] <;> grind

variable (x : FormulaInput) (v : Word)
def result := clear v (masks (dim x))

theorem accepts (ok : Fits x v) :
    (v != result x v) = SATIteration.accepts x v :=
  changed x v _ (by rw [count]; exact ok)

theorem length (ok : Fits x v) : (result x v).length = v.length := by
  simp [result,clear,count,show v.length = _ from ok]

theorem address {j : Nat} {w : Word} (h : v[j]? = some true)
    (e : (masks (dim x))[j]? = some w) :
    (result x v)[j]? = some (!(w.headD false)) := by
  simp [result,clear,List.getElem?_zipWith,h,e]

theorem dead (ok : Fits x v) : SATBankVisit.Clears v (result x v) := by
  intro j h
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  have size : j < (masks (dim x)).length := by rw [count,← (show v.length = _ from ok)]; exact lt
  simp [result,clear,List.getElem?_zipWith,h,List.getElem?_eq_getElem size]

end ATL.Complexity.SATRootSlot
