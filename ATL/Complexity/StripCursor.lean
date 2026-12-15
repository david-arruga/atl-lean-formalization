import ATL.Complexity.StackTrip

/-! Address a suffix of a stored strip. A prefix can be scanned in
either direction or left intact while changing the next cell. -/
namespace ATL.Complexity.StripCursor
open DecisionLink RegionTape TickPath StackTravel

variable (s : Tape 21) (xs ys : Strip) (x y : Cell)

theorem cons : store s (x :: xs) = write (store s xs) (origin (x :: xs)) x := by
  unfold store
  rw [place,show origin (x :: xs)+1 = origin xs by simp [origin]; omega]

theorem before (base : clear s) : store s xs (origin xs-1) = .blank := by
  rw [store,outside _ _ _ _ (.inl (by omega))]
  exact base _ (by unfold origin; omega)

theorem point : store s (xs ++ x :: ys) (origin (x :: ys)) = x := by
  rw [push,outside _ _ _ _ (.inr (by unfold origin; rw [List.length_append]; omega)),
    cons,RegionTape.write,if_pos rfl]

theorem replace :
    write (store s (xs ++ x :: ys)) (origin (x :: ys)) y = store s (xs ++ y :: ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append,cons]
    have e : origin (x :: ys) = origin (y :: ys) := by simp [origin]
    rw [e]
    funext k
    by_cases h : k = origin (y :: ys) <;> simp [RegionTape.write,h]
  | cons z zs ih =>
    rw [List.cons_append,List.cons_append,cons,cons s (zs ++ y :: ys),← ih]
    have e : origin (z :: (zs ++ x :: ys)) = origin (z :: (zs ++ y :: ys)) := by simp [origin]
    have l : origin (z :: (zs ++ y :: ys)) < origin (x :: ys) := by simp [origin]; omega
    rw [e]
    funext k
    simp only [RegionTape.write]
    split <;> split <;> first | rfl | omega

theorem erase (base : clear s) :
    write (store s (x :: xs)) (origin (x :: xs)) .blank = store s xs := by
  rw [cons,show origin (x :: xs) = origin xs-1 by simp [origin]; omega]
  funext k
  by_cases h : k = origin xs-1 <;> simp [RegionTape.write,h,before s xs base]

theorem range (zs : Strip) (k : Int)
    (l : origin (xs ++ ys ++ zs)+xs.length ≤ k) (u : k < origin zs) :
    store s (xs ++ ys ++ zs) k ∈ ys := by
  rw [List.append_assoc,push,outside _ _ _ _ (.inr (by rw [List.append_assoc] at l; exact l)),push]
  apply CellSweep.through <;> simp only [origin,List.length_append] at * <;> omega

variable {n : Nat} {M : Machine n 21} {p : Fin n}

theorem forward (zs : Strip) (live : M.answer p = none)
    (cmd : ∀ c ∈ ys, M.transition p c = ⟨p,c,.right⟩) :
    let t := store s (xs ++ ys ++ zs)
    Path M ⟨p,origin (ys ++ zs),t⟩ ys.length ⟨p,origin zs,t⟩ := by
  have e : origin (ys ++ zs)+ys.length = origin zs := by simp [origin]; omega
  have a := CellSweep.right (M := M) (p := p) (s := store s (xs ++ ys ++ zs))
    (origin (ys ++ zs)) ys.length live (by
      intro k l u
      apply cmd
      apply range <;> simp only [origin,List.length_append] at * <;> omega)
  rw [e] at a
  exact a

theorem backward (live : M.answer p = none)
    (cmd : ∀ c ∈ xs, M.transition p c = ⟨p,c,.left⟩) :
    let t := store s (xs ++ ys)
    Path M ⟨p,origin ys-1,t⟩ xs.length ⟨p,origin (xs ++ ys)-1,t⟩ := by
  have a := CellSweep.left (M := M) (p := p) (s := store s (xs ++ ys))
    (origin (xs ++ ys)-1) xs.length live (by
      intro k l u
      apply cmd
      apply range s [] xs ys <;> simp only [List.length_nil,List.nil_append,origin,List.length_append] at * <;> omega)
  rw [show origin (xs ++ ys)-1+xs.length = origin ys-1 by simp [origin]; omega] at a
  exact a

end ATL.Complexity.StripCursor
