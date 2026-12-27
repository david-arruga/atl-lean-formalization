import ATL.Complexity.ATSStackCompiler

/-! No left crossing. The stack compiler starts at zero and erases
that cell on its first live transition. A return scan at address zero
therefore sees blank. The flush state is reached only after two right
moves, even for an empty source word. -/
namespace ATL.Complexity.ATSStack
open Listing
variable {Q K A : Type} [Listing Q] [Listing K] [Listing A]

def floor : PC Q K A → Int
  | .ready _ => 0
  | .scan .. => 1
  | .flush .. => 2
  | .back _ => 0

def Safe (p : PC Q K A) (x : Int) (z : Letter K A) : Prop :=
  floor p ≤ x ∧ (z = .blank ∨ (x = 0 ∧ ∃ q, p = .ready q))

omit [Listing Q] in
theorem Safe.nonneg {p : PC Q K A} {x : Int} {z : Letter K A}
    (h : Safe p x z) : 0 ≤ x := by
  have := h.1
  cases p <;> simp only [floor] at this <;> omega

namespace Program
variable (P : Program Q K A)

theorem maintain (p : PC Q K A) (x : Int) (y z : Letter K A) (h : Safe p x z)
    (e : x = 0 → y = z) :
    let i := P.micro p y
    Safe (read i.target) (x+i.move.offset) (if 0 = x then i.write else z) := by
  rcases h with ⟨le,blank⟩
  have keep : 0 ≠ x → z = .blank := by
    intro ne
    exact blank.resolve_right (fun k => ne k.1.symm)
  cases p with
  | ready q =>
    simp only [micro,go,read_code,Safe,floor,Motion.offset] at *
    refine ⟨by omega,Or.inl ?_⟩
    split
    · rfl
    · exact keep (by assumption)
  | scan q es u v =>
    simp only [floor] at le
    have ne : 0 ≠ x := by omega
    cases y <;> simp only [micro,go,read_code,Safe,floor,Motion.offset,if_neg ne,keep ne]
      <;> exact ⟨by omega,Or.inl trivial⟩
  | flush q es v =>
    simp only [floor] at le
    have ne : 0 ≠ x := by omega
    simp only [micro,go,read_code,Safe,floor,Motion.offset,if_neg ne,keep ne]
    exact ⟨by omega,Or.inl trivial⟩
  | back q =>
    have bz := blank.resolve_right (by simp)
    simp only [floor] at le
    cases y with
    | blank =>
      simp only [micro,go,read_code,Safe,floor,Motion.offset,bz,ite_self]
      exact ⟨by omega,Or.inl trivial⟩
    | input b =>
      have ne : 0 ≠ x := fun eq => by rw [bz] at e; cases e eq.symm
      simp only [micro,go,read_code,Safe,floor,Motion.offset,if_neg ne,bz]
      exact ⟨by omega,Or.inl trivial⟩
    | work j =>
      have ne : 0 ≠ x := fun eq => by rw [bz] at e; cases e eq.symm
      simp only [micro,go,read_code,Safe,floor,Motion.offset,if_neg ne,bz]
      exact ⟨by omega,Or.inl trivial⟩

theorem safe (w : List Bool) (t : Nat) :
    Safe (A := A) (K := K) (Q := Q) (read (P.compile.run w t).control)
      (P.compile.run w t).head ((P.compile.run w t).tape 0) := by
  induction t with
  | zero =>
    simp only [Machine.run,Machine.initial,compile,read_code]
    exact ⟨Int.le_refl _,Or.inr ⟨rfl,_,rfl⟩⟩
  | succ t ih =>
    rw [Machine.run, Machine.tick]
    split
    · exact ih
    · exact P.maintain _ _ _ _ ih (fun e => by rw [e])

theorem nonnegative (w : List Bool) (t : Nat) : 0 ≤ (P.compile.run w t).head :=
  (P.safe w t).nonneg

end Program
end ATL.Complexity.ATSStack
