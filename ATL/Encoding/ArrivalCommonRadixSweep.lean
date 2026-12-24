import ATL.Encoding.ArrivalCommonRadixSelection

namespace ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
theorem scaled {α : Type} (l : List α) (f g : α → Nat) (c : Nat)
    (h : ∀ a, f a ≤ g a*c) : (l.map f).sum ≤ (l.map g).sum*c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (h a) ih

open Setup
variable {k b n M : Nat} {d : Menus k} (f : Fits d b n M) (a : Fin k)
include f

theorem sharedTime : Seek.steps d b n ≤ 165*M := by
  have pos := f.positive
  have := f.players
  have := f.digits
  have := f.width
  have := f.offset
  rw [Seek.steps,Seek.beforeReturn]
  cases Seek.pick d with
  | none =>
    have h := (header (Setup.radices d)).1
    have e : (Setup.radices d).sum = choices d := by rw [Seek.ordered]; rfl
    rw [Setup.arity,e] at h
    simp only [Seek.missTime,Setup.arity]
    omega
  | some i =>
    have h := (header ((Setup.radices d).take i.val)).1
    obtain ⟨hl,hr⟩ := split f i
    have g := (price f i 0 (d i).property).2.1
    simp only [Seek.hitTime]
    omega

theorem sweep : MenusRun.cost d b n k ≤ (2*k+entries d)*(220*M) := by
  have h := scaled (List.finRange k) (MenusRun.toll d b n) (fun i => (d i).val+1)
    (220*M) (toll f)
  rw [Measure.digits] at h
  have e := Measure.arities d
  rw [MenusRun.cost,List.take_of_length_le (by simp)]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))

theorem program (p : Nat) (hp : p ≤ M) : PrefixRun.steps d b n p ≤
    200*M + (2*k+entries d)*(220*M) := by
  have h := sharedTime f
  have g := sweep f
  have := f.players
  have := f.offset
  have := f.width
  have := f.positive
  rw [PrefixRun.steps,PrefixRun.loadTime,PrefixRun.unloadTime,PrefixRun.tailTime]
  omega

end ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
