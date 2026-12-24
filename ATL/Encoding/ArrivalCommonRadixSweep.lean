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

theorem sweep : MenusRun.cost d b n k ≤ 440*M^2 := by
  have h := scaled (List.finRange k) (MenusRun.toll d b n) (fun i => (d i).val+1)
    (220*M) (toll f)
  rw [Measure.digits] at h
  have e := Nat.mul_le_mul_right (220*M) (Nat.add_le_add f.digits f.players)
  rw [Nat.add_mul M,Nat.mul_left_comm M 220,← Nat.pow_two] at e
  rw [MenusRun.cost,List.take_of_length_le (by simp)]
  omega

theorem program (p : Nat) (hp : p ≤ M) : PrefixRun.steps d b n p ≤ 640*M^2 := by
  have h := sharedTime f
  have g := sweep f
  have := f.players
  have := f.offset
  have := f.width
  have := f.positive
  have le : M ≤ M^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ f.positive
  rw [PrefixRun.steps,PrefixRun.loadTime,PrefixRun.unloadTime,PrefixRun.tailTime]
  omega

end ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
