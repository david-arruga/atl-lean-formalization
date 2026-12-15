import ATL.Complexity.FoldCall

/-! A changing tape invariant may include an independent cursor.
Overflow restores its starting representation. Fuel occurs only in proofs. -/
namespace ATL.Complexity.FoldExecution
open Encoding DecisionLink MenuLayout MenuSweep MenuOrdinal FoldCall

structure Law (op : Bool → Bool → Bool) (z : Bool) : Prop where
  assoc : ∀ a b c, op a (op b c) = op (op a b) c
  left : ∀ a, op z a = a
  right : ∀ a, op a z = a

theorem conjunction : Law (· && ·) true :=
  ⟨fun _ _ _ => (Bool.and_assoc ..).symm,Bool.true_and,Bool.and_true⟩

theorem disjunction : Law (· || ·) false :=
  ⟨fun _ _ _ => (Bool.or_assoc ..).symm,Bool.false_or,Bool.or_false⟩

variable {k n m a : Nat} {d : Menus k} {M : Machine n a} {N : Machine m a}
  {op : Bool → Bool → Bool} {z : Bool} {B C : Nat}
  {read : Digits → Nat → Bool} {i : Int} {T V : Digits → Tape a}

structure Round (M : Machine n a) (N : Machine m a) (d : Menus k) (i : Int)
    (T V : Digits → Tape a) (read : Digits → Nat → Bool) (B C : Nat) : Prop where
  visit : ∀ ds, Ready d ds → ∃ t ≤ B, Call M i (T ds) t (read ds (value ds)) i (V ds)
  advance : ∀ ds, Ready d ds → ∃ t ≤ C, Call N i (V ds) t (inc ds).isSome i (T (result ds))

theorem iterate (law : Law op z) (round : Round M N d i T V read B C)
    (fuel : Nat) (ds : Digits) (h : Ready d ds) (enough : entries d - value ds ≤ fuel)
    (acc : Bool) :
    ∃ t ≤ (entries d-value ds)*(B+C+2),
      From M N op z acc i (T ds) t
        (op acc (CounterFold.scan op z read fuel ds (value ds)).1) i (T (fresh d)) := by
  induction fuel generalizing ds acc with
  | zero => have := (bound h).2.1; omega
  | succ fuel ih =>
    obtain ⟨t,l,p⟩ := round.visit ds h
    obtain ⟨u,g,q⟩ := round.advance ds h
    rw [CounterFold.scan]
    cases e : inc ds with
    | none =>
      obtain ⟨rem,resetEq⟩ := MenuStream.last h e
      rw [resetEq,e] at q
      simp only [rem,Nat.one_mul,law.right]
      exact ⟨_,by omega,done op z acc p q⟩
    | some es =>
      obtain ⟨r,len⟩ := MenuStream.more h e
      have a := MenuOrdinal.advance ds
      rw [e] at a
      have same : value es = value ds+1 := a.2
      rw [result,e] at q
      obtain ⟨v,f,tail⟩ := ih es r (by omega) (op acc (read ds (value ds)))
      rw [len,Nat.succ_mul]
      simp only [law.assoc,← same]
      exact ⟨_,by omega,again op z acc p q tail⟩

theorem run (law : Law op z) (round : Round M N d i T V read B C)
    (fuel : Nat) (enough : entries d ≤ fuel) :
    ∃ t ≤ entries d*(B+C+2), Call (FoldState.machine M N op z) i (T (fresh d)) t
      (CounterFold.scan op z read fuel (fresh d) 0).1 i (T (fresh d)) := by
  have a := (reset_spec (fresh d)).2.2.1
  rw [(layout d).1] at a
  have p := iterate law round fuel (fresh d) (layout d).1 (by omega) z
  rw [a,Nat.sub_zero,law.left] at p
  exact p

end ATL.Complexity.FoldExecution
