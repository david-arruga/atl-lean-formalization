import ATL.Encoding.RelationDriver

namespace ATL.Encoding.Listed.Relation.VM.Driver
open Forward

variable {α β γ : Type} {P : Driver α} {x y : α} {t : Nat}

theorem First.later (a : P.First x t y) (e : P.tick y = y) {j : Nat} (h : t ≤ j) :
    P.run j x = y := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [add,a.eq]
  induction i with
  | zero => rfl
  | succ i ih => rw [run,e,ih]

theorem sync {Q : Driver β} {u v : β} {n : Nat}
    (a : P.First x t y) (b : Q.First u n v) (ey : P.tick y = y) (ev : Q.tick v = v)
    (R : Driver γ) (f : α → β → γ)
    (step : ∀ i j, R.tick (f i j) = f (P.tick i) (Q.tick j))
    (endAt : ∀ i j, R.stopped (f i j) = (P.stopped i && Q.stopped j)) :
    R.First (f x u) (max t n) (f y v) := by
  have g : ∀ k, R.run k (f x u) = f (P.run k x) (Q.run k u) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [add _ k 1,add P k 1,add Q k 1,ih]; exact step _ _
  refine ⟨by rw [g,a.later ey (Nat.le_max_left ..),b.later ev (Nat.le_max_right ..)],
    by rw [endAt,a.stop,b.stop]; rfl,?_⟩
  intro i h
  rw [g,endAt]
  by_cases k : i < t
  · rw [a.live _ k]; rfl
  · rw [b.live _ (by omega),Bool.and_false]

theorem localStable {σ : Type} (p : Local.Program σ) (s : Local.System σ)
    (h : (localTape p).stopped s) : (localTape p).tick s = s := by
  obtain ⟨q,d⟩ := s
  cases q with
  | fetch q =>
    change p.final q = true at h
    simp [localTape,Local.pulse,h]
  | commit => contradiction

end ATL.Encoding.Listed.Relation.VM.Driver
