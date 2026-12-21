import ATL.Encoding.ListedProjectSingleton

namespace ATL.Encoding.Listed.Wire.Pull.Project.Resolve
open Forward Stack
variable {k p q : Nat}

def fields (r : Row k p q) (j : r.Profile) := (r.select j (List.finRange k)).1

theorem arity (r : Row k p q) (j : r.Profile) : (fields r j).length = k := by
  simp [fields,Row.select_spec]

theorem present (r : Row k p q) (j : r.Profile) (hk : 0 < k) : fields r j ≠ [] :=
  List.ne_nil_of_length_pos ((arity r j).symm ▸ hk : 0 < (fields r j).length)

theorem bits_present (xs : List (List (Fin q))) (h : xs ≠ []) : rest xs ≠ [] := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    apply List.ne_nil_of_length_pos
    rw [rest,List.flatMap_cons,List.length_append,field,proposal_length]
    omega

def good (xs : List (List (Fin q))) := (resolve xs).1.isSome

theorem checked (xs : List (List (Fin q))) (ne : xs ≠ []) (ok : Bool) :
    close (tally ⟨ok,.zero⟩ (hits xs)) = ⟨ok && good xs,.zero⟩ := by
  have e : (∃ t, hits xs = [t]) ↔ good xs = true := by
    rw [good,Option.isSome_iff_exists]
    constructor
    · rintro ⟨w,h⟩
      obtain ⟨t,rfl⟩ := allowed xs w ne (by simp [h])
      exact ⟨t,(singleton xs ne t).mp h⟩
    · rintro ⟨t,h⟩
      exact ⟨_,(singleton xs ne t).mpr h⟩
  have a := grade (hits xs) ok
  rw [e,← Bool.and_eq_true] at a
  exact congrArg (fun b => Flags.mk b .zero) (Bool.eq_iff_iff.mpr a)

def boot (k q : Nat) (w o : Word) (ok : Bool) :=
  st .start ⟨ok,.zero⟩ (data w [] (marks (indexWidth q)) o k 0 0)

def charge (xs : List (List (Fin q))) := 2^indexWidth q * period xs + 1

theorem oneGroup (xs : List (List (Fin q))) (ne : xs ≠ []) (w o : Word) (ok : Bool) :
    drive (charge xs) (boot xs.length q (rest xs ++ w) o ok) =
      boot xs.length q w (push (hits xs).flatten o) (ok && good xs) := by
  have t := all xs w o ⟨ok,.zero⟩
  rw [complete,checked _ ne] at t
  apply more
  cases e : rest xs with
  | nil => exact False.elim (bits_present xs ne e)
  | cons b y => rw [e] at t; exact t

def duration (r : Row k p q) (js : List r.Profile) := (js.map fun j => charge (fields r j)).sum
def output (r : Row k p q) (js : List r.Profile) := js.flatMap fun j => (hits (fields r j)).flatten
def input (r : Row k p q) (js : List r.Profile) := Batch.result r js (List.finRange k)

theorem groups (r : Row k p q) (hk : 0 < k) (js : List r.Profile) (o : Word) (ok : Bool) :
    drive (duration r js) (boot k q (input r js) o ok) =
      boot k q [] (push (output r js) o) (ok && (r.emit js).ok) := by
  induction js generalizing o ok with
  | nil => cases ok <;> rfl
  | cons j js ih =>
    have e : (r.emit (j::js)).ok = (good (fields r j) && (r.emit js).ok) := by
      rw [Row.emit]
      change _ = ((r.evaluate j).1.isSome && _)
      cases h : (r.evaluate j).1 <;> rfl
    have a := oneGroup (fields r j) (present r j hk) (input r js) o ok
    rw [arity] at a
    rw [e,← Bool.and_assoc,
      show output r (j::js) = (hits (fields r j)).flatten ++ output r js from rfl,push_append]
    exact join a (ih _ _)

end ATL.Encoding.Listed.Wire.Pull.Project.Resolve
