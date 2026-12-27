import ATL.Complexity.ATSRoundWitnessPower

/-! Reject both undersized and oversized witnesses. Otherwise
two stack reversals prepend the original request in the correct
order while the certificate suffix stays in place. -/
namespace ATL.Complexity.ATSRoundWitness
open Encoding ATSStack
variable (k : Nat) (s : Data) (u z v : Word)

def compareAt (n : Nat) (l : Word) :=
  phase k .compare (bank s n) (extra v 0 u l z)

theorem mismatch (n : Nat) (l : Word) (e : l.length ≠ n) :
    Bad (compareAt k s u z v n l) (l.length+1) := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => contradiction
    | succ => exact ⟨_,Program.Path.step rfl,rfl⟩
  | cons b l ih =>
    cases n with
    | zero => exact ⟨_,(Program.Path.step rfl).mono (by omega),rfl⟩
    | succ n =>
      simp only [List.length_cons] at e
      refine (ih n (by omega)).step ?_ (by simp [Nat.add_comm])
      apply same
      · rfl
      · intro i; cases i <;> rfl
      · intro i; cases i <;> rfl

theorem equal (l : Word) :
    (front k).Path (compareAt k s u z v l.length l) (l.length+1)
      (phase k .flip (bank s 0) (extra v 0 u [] z)) := by
  induction l with
  | nil =>
    apply Program.Path.step
    apply same
    · rfl
    · intro i; rfl
    · intro i; rfl
  | cons b l ih =>
    refine ((Program.Path.step ?_).trans ih).mono (by simp [Nat.add_comm])
    apply same
    · rfl
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl

theorem flip (t : Word) :
    (front k).Path (phase k .flip s (extra v 0 u [] z t)) (u.length+1)
      (phase k .restore s (extra v 0 [] [] z (u.reverse ++ t))) := by
  induction u generalizing t with
  | nil =>
    apply Program.Path.step
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl
  | cons b u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ((Program.Path.step ?_).trans (ih (b::t))).mono (by simp [Nat.add_comm])
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl

theorem restore (t : Word) :
    (front k).Path (phase k .restore s (extra v 0 [] [] z t)) (t.length+1)
      (phase k .done s (extra v 0 [] [] (t.reverse ++ z))) := by
  induction t generalizing z with
  | nil =>
    apply Program.Path.step
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl
  | cons b t ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ((Program.Path.step ?_).trans (ih (b::z))).mono (by simp [Nat.add_comm])
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl

theorem append :
    (front k).Path (compareAt k s u z v z.length z) (z.length+2*u.length+3)
      (phase k .done (bank s 0) (extra v 0 [] [] (u ++ z))) := by
  have a := equal k s u z v z
  have b := flip k (bank s 0) u z v []
  rw [List.append_nil] at b
  have c := restore k (bank s 0) z v u.reverse
  rw [List.reverse_reverse,List.length_reverse] at c
  exact ((a.trans b).trans c).mono (by omega)

end ATL.Complexity.ATSRoundWitness
