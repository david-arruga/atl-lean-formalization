import ATL.Complexity.FreshStream

/-! A continuation test distinguishes the first blank from a further
token. The sum of tape length and remaining input length never grows. -/
namespace ATL.Complexity.FreshStep
open Encoding Block Instructions DecisionLink FreshBranch FreshCode OpPositions
variable {k b : Nat} {p : Positive}

def more : Machine 3 8 where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ y := ⟨if y == .blank then 2 else 1,y,.stay⟩

theorem test (a w : Word) :
    Call more a.length (Machine.initialTape (a ++ w)) 1 (!w.isEmpty) a.length
      (Machine.initialTape (a ++ w)) := by
  have h := InputCursor.skip a (InputCursor.start 8 (a ++ w))
  rw [Int.zero_add] at h
  cases w with
  | nil =>
    have t := InputCursor.unchanged (M := more) (p := 0) (q := 2) (m := .stay) rfl
      (InputCursor.empty h) rfl
    rw [Motion.offset,Int.add_zero] at t
    exact ⟨_,t,rfl⟩
  | cons x w =>
    have t := InputCursor.unchanged (M := more) (p := 0) (q := 1) (m := .stay) rfl
      (InputCursor.head h) (by cases x <;> rfl)
    rw [Motion.offset,Int.add_zero] at t
    exact ⟨_,t,rfl⟩

def step (b : Nat) := 3 + cost b + 3

theorem budget {n : Nat} (h : n ≤ b) : 3 + cost n + 3 ≤ step b := by
  unfold step cost AtomReader.cost
  have t := Nat.pow_le_pow_left (show n+1+2 ≤ b+1+2 by omega) 3
  omega

theorem advance (k : Nat) (p : Positive) (g r : Word) (o : Op k p.val)
    (room : (front k p g ++ put o r).length + (put o r).length ≤ b) :
    let u := front k p g
    let v := front k p (g ++ put (wide o) [])
    (v ++ r).length + r.length ≤ b ∧ r.length < (put o r).length ∧
    ∃ t, t+3 ≤ step b ∧ Call FreshToken.machine u.length
      (Machine.initialTape (u ++ put o r)) t true v.length (Machine.initialTape (v ++ r)) := by
  intro u v
  obtain ⟨t,le,l,s,c,post⟩ := FreshToken.spec k p g (put o r)
  simp only [List.append_nil,List.nil_append,read_put,Option.isSome_some] at c post le
  obtain ⟨_,rfl,rfl⟩ := post o r rfl
  have eq : v = u ++ put (wide o) [] := by simp [v,u,front]
  have z := budget (Nat.le_trans (Nat.le_add_right ..) room)
  refine ⟨?_,?_,t,Nat.le_trans (Nat.add_le_add_right le 3) z,?_⟩
  · rw [eq]
    have := size o
    have := width o
    rw [OpPositions.append] at room
    simp only [List.length_append,u] at room ⊢
    omega
  · rw [OpPositions.append,List.length_append]
    have := width o
    omega
  · rw [eq,List.append_assoc,← OpPositions.append]
    exact c

end ATL.Complexity.FreshStep
