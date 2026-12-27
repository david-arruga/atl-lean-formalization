import ATL.Complexity.ATSWitnessOutput

/-! Reject a missing separator, a header exceeding the query-dependent
bound, or a truncated witness. In the first two cases no payload
transfer is attempted. -/
namespace ATL.Complexity.ATSOracleTape.Witness
open Encoding ATSStack
variable (k : Nat) (s : Data) (q : Word)

def header (u : Word) (p m : Nat) : Node k :=
  phase k .header (bank s p) (extra u q.reverse q.length m)

def Bad {k : Nat} (x : Node k) (t : Nat) :=
  ∃ y, (program k).Path x t y ∧ y.control = .inl .bad

theorem Bad.step {k : Nat} {x y : Node k} {a b : Nat} (h : Bad y a)
    (e : (program k).tick x = y) (l : 1+a ≤ b) : Bad x b := by
  obtain ⟨z,p,g⟩ := h
  exact ⟨z,((Program.Path.step e).trans p).mono l,g⟩

theorem missing (u : Word) (p m : Nat) (h : readHeader u = none) :
    Bad (header k s q u p m) (u.length+1) := by
  induction u generalizing p m with
  | nil => exact ⟨_,Program.Path.step rfl,rfl⟩
  | cons b u ih =>
    cases b with
    | false => contradiction
    | true =>
      simp only [readHeader,Option.map_eq_none_iff] at h
      cases p with
      | zero => exact ⟨_,(Program.Path.step rfl).mono (by omega),rfl⟩
      | succ p =>
        refine (ih p (m+1) h).step ?_ (by simp [Nat.add_comm])
        apply same
        · rfl
        · intro i; cases i <;> rfl
        · intro i; cases i <;> rfl

theorem over (u : Word) (n p m : Nat) (h : p < n) :
    Bad (header k s q (putHeader n u) p m) (p+1) := by
  induction p generalizing n m with
  | zero =>
    cases n with
    | zero => omega
    | succ => exact ⟨_,Program.Path.step rfl,rfl⟩
  | succ p ih =>
    cases n with
    | zero => omega
    | succ n =>
      refine (ih n (m+1) (by omega)).step ?_ (by omega)
      apply same
      · rfl
      · intro i; cases i <;> rfl
      · intro i; cases i <;> rfl

theorem within (u : Word) (n p m : Nat) :
    (program k).Path (header k s q (putHeader n u) (p+n) m) (n+1)
      (take k (bank s p) q u [] (m+n)) := by
  induction n generalizing m with
  | zero =>
    apply Program.Path.step
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl
  | succ n ih =>
    rw [show m+(n+1)=m+1+n by omega]
    refine ((Program.Path.step ?_).trans (ih (m+1))).mono (by omega)
    apply same
    · rfl
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl

theorem short (u v : Word) (n : Nat) (h : u.length < n) :
    Bad (take k s q u v n) (u.length+1) := by
  induction u generalizing n v with
  | nil =>
    cases n with
    | zero => omega
    | succ => exact ⟨_,Program.Path.step rfl,rfl⟩
  | cons b u ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at h
      refine (ih (b::v) n (by omega)).step ?_ (by simp [Nat.add_comm])
      apply same
      · rfl
      · intro i; rfl
      · intro i; cases i <;> rfl

end ATL.Complexity.ATSOracleTape.Witness
