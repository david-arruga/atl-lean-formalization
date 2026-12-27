import ATL.Complexity.ATSRoundWitnessProgram

/-! Reject incomplete leading fields. Otherwise supply the power
routine with exactly the original length in unary, even when the
padded history following the original word is empty. -/
namespace ATL.Complexity.ATSRoundWitness
open Encoding ATSStack ATSOracleTape

def units (n : Nat) : Word := List.replicate n true

def marks (n : Nat) : Data
  | .word | .base => units n
  | _ => []

variable (k : Nat) (u z : Word)

def header (v : Word) (n : Nat) :=
  phase k .header (marks n) (extra v n u z z)

def skip (v : Word) (n c : Nat) :=
  phase k .skip (marks n) (extra v c u z z)

def entry := header k u z u 0

def Bad {k : Nat} (x : Node k) (t : Nat) :=
  ∃ y, (front k).Path x t y ∧ y.control = .inl .bad

theorem Bad.step {k : Nat} {x y : Node k} {a b : Nat} (h : Bad y a)
    (e : (front k).tick x = y) (l : 1+a ≤ b) : Bad x b := by
  obtain ⟨z,p,g⟩ := h
  exact ⟨z,((Program.Path.step e).trans p).mono l,g⟩

theorem enter :
    (front k).enter wire (ATSPairSAT.state .done 0 z [] u).stacks = entry k u z := by
  apply same
  · rfl
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl

theorem header_path (m n : Nat) (v : Word) :
    (front k).Path (header k u z (putHeader n v) m) (n+1)
      (skip k u z v (m+n) (m+n)) := by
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

theorem missing (v : Word) (m : Nat) (h : readHeader v = none) :
    Bad (header k u z v m) (v.length+1) := by
  induction v generalizing m with
  | nil => exact ⟨_,Program.Path.step rfl,rfl⟩
  | cons b v ih =>
    cases b with
    | false => contradiction
    | true =>
      simp only [readHeader,Option.map_eq_none_iff] at h
      refine (ih (m+1) h).step ?_ (by simp [Nat.add_comm])
      apply same
      · rfl
      · intro i; cases i <;> rfl
      · intro i; cases i <;> rfl

theorem short (v : Word) (n c : Nat) (h : v.length < c) :
    Bad (skip k u z v n c) (v.length+1) := by
  induction v generalizing c with
  | nil =>
    cases c with
    | zero => omega
    | succ => exact ⟨_,Program.Path.step rfl,rfl⟩
  | cons b v ih =>
    cases c with
    | zero => omega
    | succ c =>
      simp only [List.length_cons] at h
      refine (ih c (by omega)).step ?_ (by simp [Nat.add_comm])
      apply same
      · rfl
      · intro i; rfl
      · intro i; cases i <;> rfl

theorem skip_path (n : Nat) (w v : Word) :
    (front k).Path (skip k u z (w ++ v) n w.length) (w.length+1)
      (core k ((Setup.one k).initial (units n)) (extra v 0 u z z)) := by
  induction w with
  | nil =>
    apply Program.Path.step
    apply same
    · rfl
    · intro i
      cases i <;> try rfl
      · exact (List.map_id _).symm
      · change units n = (units n).map (fun _ => true)
        rw [Setup.marks,units,List.length_replicate]
    · intro i; cases i <;> rfl
  | cons b w ih =>
    refine ((Program.Path.step ?_).trans ih).mono (by simp [Nat.add_comm])
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl

end ATL.Complexity.ATSRoundWitness
