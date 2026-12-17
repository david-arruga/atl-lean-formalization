import ATL.Complexity.SATChoices

/-! A decision stream has one bit per live row. Scattering the stream
keeps dead slots in place and consumes no decision for those slots. -/
namespace ATL.Complexity.SATScatter
open Encoding SATChoices

def scatter : Word → Word → Word
  | [],_ => []
  | false :: xs,ds => false :: scatter xs ds
  | true :: xs,ds => ds.headD false :: scatter xs ds.tail

def rank (v : Word) (j : Nat) := (v.take j).count true

theorem length (v ds : Word) : (scatter v ds).length = v.length := by
  induction v generalizing ds with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [scatter,ih]

theorem compose {α : Type} (xs : List α) (v ds : Word) (h : ds.length = (pick xs v).length) :
    pick xs (scatter v ds) = pick (pick xs v) ds := by
  induction xs generalizing v ds with
  | nil => cases ds <;> simp [pick]
  | cons a xs ih =>
    cases v with
    | nil => cases ds <;> simp [scatter,pick]
    | cons b v =>
      cases b with
      | false => simp [scatter,pick,ih v ds (by simpa [pick] using h)]
      | true =>
        cases ds with
        | nil => simp [pick] at h
        | cons d ds =>
          have le : ds.length = (pick xs v).length := by simpa [pick] using h
          cases d <;> simp [scatter,pick,ih v ds le]

theorem address {α : Type} (xs : List α) (v : Word) (j : Nat) (live : v[j]? = some true) :
    (pick xs v)[rank v j]? = xs[j]? := by
  induction v generalizing xs j with
  | nil => simp at live
  | cons b v ih =>
    cases xs with
    | nil => cases b <;> simp [pick]
    | cons a xs =>
      cases j with
      | zero => simp at live; simp [live,rank,pick]
      | succ j =>
        simp only [List.getElem?_cons_succ] at live
        cases b <;> simpa [pick,rank,List.count_cons] using ih xs j live

theorem slot (v ds : Word) (j : Nat) (h : j < v.length) :
    (scatter v ds)[j]? = some (v[j] && ds[rank v j]?.getD false) := by
  induction v generalizing j ds with
  | nil => simp at h
  | cons b v ih =>
    cases j with
    | zero => cases b <;> cases ds <;> simp [scatter,rank]
    | succ j =>
      have lt : j < v.length := by simpa using h
      cases b <;> simp [scatter,ih _ _ lt,rank]

theorem no_revival (v ds : Word) (j : Nat) (dead : v[j]? = some false) :
    (scatter v ds)[j]? = some false := by
  obtain ⟨h,e⟩ := List.getElem?_eq_some_iff.mp dead
  rw [slot _ _ _ h,e,Bool.false_and]

end ATL.Complexity.SATScatter
