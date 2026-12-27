import ATL.Complexity.ATSFlagAccess

/-! Indexed access requires a valid offset. The hypothesis is proved
from the enclosing enumeration, never by assuming a game is valid. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSStack ATSPrintIndex ATSFlagScan
namespace Access
variable {A : Type} (code : A → Word)

theorem count (xs : List A) (n : Nat) :
    (machine true).Path (pos .tag (sequence code xs) 0 (unary n))
      ((sequence code xs).length+1) (pos .done [] 0 (unary (n+xs.length))) := by
  induction xs generalizing n with
  | nil => exact .step (congrArg (State.mk Q.done) (by funext k; cases k <;> rfl))
  | cons a xs ih =>
    have u := skip true 0 (Or.inl rfl) (code a) (sequence code xs) (unary n)
    rw [List.length_cons,show n+(xs.length+1) = n+1+xs.length by omega]
    exact (u.trans (ih (n+1))).mono (by simp only [sequence,List.flatMap_cons,List.length_append]; omega)

theorem find (xs : List A) (i : Nat) (lt : i < xs.length) :
    ∃ s, (machine false).Path (pos .tag (sequence code xs) i [])
      (sequence code xs).length (pos .done s 0 (code xs[i]).reverse) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    cases i with
    | zero =>
      have u := take (code a) (sequence code xs) []
      rw [List.append_nil] at u
      exact ⟨_,u.mono (by simp [sequence])⟩
    | succ i =>
      have u := skip false (i+1) (Or.inr (Nat.succ_pos _)) (code a) (sequence code xs) []
      obtain ⟨s,t⟩ := ih i (Nat.lt_of_succ_lt_succ lt)
      exact ⟨s,(u.trans t).mono (by simp [sequence])⟩

def wire : K → Option (Unit ⊕ Unit)
  | .src => some (.inl ())
  | .offset => some (.inr ())
  | .out => none

theorem entry (b : Bool) (x : Word) (n : Nat) :
    (machine b).enter wire (Sum.elim (fun _ : Unit => x) (fun _ : Unit => unary n)) =
      pos .tag x n [] := by
  unfold Program.enter pos
  congr 1
  funext k
  cases k <;> rfl

end Access
open Access
variable {X A : Type} {C : Context X} {xs : X → List A} {code : A → Word}

abbrev ArrayOf (C : Context X) (code : A → Word) (xs : X → List A) :=
  Emit C (fun x => sequence code (xs x))

theorem length (a : ArrayOf C code xs) : Num C (fun x => (xs x).length) := by
  apply (a.pair (constant C 0)).pass (machine true) Access.wire .out 1 1
  intro x l fit
  dsimp only
  rw [entry,Nat.one_mul,Nat.pow_one]
  have p := count code (xs x) 0
  rw [Nat.zero_add] at p
  exact ⟨_,p.mono (Nat.succ_le_succ (fit (.inl ()))),rfl,rfl⟩

theorem get {i : X → Nat} (a : ArrayOf C code xs) (b : Num C i)
    (lt : ∀ x, i x < (xs x).length) : Emit C (fun x => code ((xs x).get ⟨i x,lt x⟩)) := by
  suffices Emit C (fun x => (code ((xs x).get ⟨i x,lt x⟩)).reverse) by
    simpa only [List.reverse_reverse] using reverse this
  apply (a.pair b).pass (machine false) Access.wire .out 1 1
  intro x l fit
  dsimp only
  rw [entry,Nat.one_mul,Nat.pow_one]
  obtain ⟨s,p⟩ := Access.find code (xs x) (i x) (lt x)
  exact ⟨_,p.mono (Nat.le.step (fit (.inl ()))),rfl,rfl⟩

end ATL.Complexity.ATSRetained.Family
