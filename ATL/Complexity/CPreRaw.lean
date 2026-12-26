import ATL.Complexity.CPreRead

/-! A circuit fixed by the dimensions alone. The masks, the whole
transition row and the choice of a winning proposal remain variable. -/
namespace ATL.CPreCircuit
open Net MoveTable
variable {k q p r : Nat} (hp : 0 < p)

def force (k q : Nat) (hp : 0 < p) :=
  Net.any (p^k) fun i => .all (p^k) fun j =>
    either (conflict hp i j) (hits k q j.val)

def checked (k q : Nat) (hp : 0 < p) := both (valid k q p) (force k q hp)

theorem force_iff (C : Fin k → Bool) (S : Fin q → Bool) (t : Fin (p^k) → Fin q) :
    (force k q hp).eval (raw C S t) = true ↔ Guarantees hp C S t := by
  simp only [force,any_iff,all_iff,either_iff,conflict_iff hp _ _ C _ (raw_coalition C S t),
    hits_iff,Guarantees]
  exact exists_congr fun _ => forall_congr' fun _ => by grind

theorem checked_iff (C : Fin k → Bool) (S : Fin q → Bool) (t : Fin (p^k) → Fin q) :
    (checked k q hp).eval (raw C S t) = true ↔ Guarantees hp C S t := by
  rw [checked,both_iff,valid_iff,force_iff]
  exact and_iff_right ⟨C,S,t,fun _ _ => rfl⟩

def forceSize (k q p : Nat) := p^k * (p^k * ((k+1) + hitSize q + 1) + 1) + 1
def checkedSize (k q p : Nat) := validSize k q p + forceSize k q p + 1

theorem force_fits (k q : Nat) :
    (force k q hp).Fits (rawLength k q p) 7 (forceSize k q p) :=
  fits_any fun i => fits_all fun j =>
    fits_either (conflict_fits hp i j (rawLength_bounds k q p hp).1) (hits_fits k q p j)

theorem checked_fits (k q : Nat) :
    (checked k q hp).Fits (rawLength k q p) 8 (checkedSize k q p) :=
  fits_both (valid_fits k q p) (force_fits hp k q)

def RawYes (k q : Nat) (hp : 0 < p) (w : Nat → Bool) :=
  ∃ (C : Fin k → Bool) (S : Fin q → Bool) (t : Fin (p^k) → Fin q),
    (∀ i < rawLength k q p, w i = raw C S t i) ∧ Guarantees hp C S t

theorem raw_language (k q : Nat) (w : Nat → Bool) :
    (checked k q hp).eval w = true ↔ RawYes k q hp w := by
  constructor
  · intro h
    obtain ⟨C,S,t,b⟩ := (valid_iff k q p w).mp (both_iff.mp h).1
    rw [eval_congr (checked_fits hp k q).1 b,checked_iff] at h
    exact ⟨C,S,t,b,h⟩
  · rintro ⟨C,S,t,b,g⟩
    rw [eval_congr (checked_fits hp k q).1 b,checked_iff]
    exact g

theorem game_iff (G : FiniteCGS k q r) (s : Fin q) (e : ∀ a, G.moveCount s a = p)
    (C : Fin k → Bool) (S : Fin q → Bool) :
    (checked k q hp).eval (raw C S (table G s e hp)) = true ↔
      G.toModel.cpre (fun a => C a = true) (fun u => S u = true) s :=
  (checked_iff hp C S _).trans (guarantees_iff G s e hp C S)

end ATL.CPreCircuit
