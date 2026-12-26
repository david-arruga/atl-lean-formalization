import ATL.Satisfiability.TreeCharges

/-! Decode two directions in parallel while reading the coalition mask
from player zero upwards. The two quotients are retained for the next
iteration. No profile function or list of players is built at run time.

The clock is for an indexed word model. It charges one unit each for
quotient, remainder, pairing, digit equality, a Boolean operation, an
indexed mask read, an increment, a decrement and a branch. Indices fit
in a word, including the direction indices. Proofs and instrumentation
do not contribute to the clock. -/
namespace ATL.TreeAutomaton.Eval.Profile
open AlternatingTree
variable {n k m : Nat}

/-- A direction with at least one player has a least significant
digit and a residual direction on the remaining players. -/
def split (hk : 0 < k) (i : Dir (n+1) k) : Bill (Fin k × Dir n k) :=
  ⟨(⟨i.val % k,Nat.mod_lt _ hk⟩,
    ⟨i.val / k,(Nat.div_lt_iff_lt_mul hk).mpr (by simpa [Nat.pow_succ] using i.isLt)⟩),3⟩

theorem split_zero (hk : 0 < k) (i : Dir (n+1) k) :
    MoveTable.profileOfIndex hk i 0 = (split hk i).out.1 := by
  simp [MoveTable.profileOfIndex,split]

theorem split_succ (hk : 0 < k) (i : Dir (n+1) k) (r : Fin n) :
    MoveTable.profileOfIndex hk i r.succ =
      MoveTable.profileOfIndex hk (split hk i).out.2 r := by
  simp [MoveTable.profileOfIndex,split]

/-- The non-decoding cost of a lane covers the branch on remaining
length, its decrement, the offset increment, one mask read, one
comparison and three Boolean operations. Both tails are scanned even
after a mismatch. -/
def scan (hk : 0 < k) (A : Vector Bool m) :
    (n off : Nat) → off + n ≤ m → Dir n k → Dir n k → Bill Bool
  | 0, _, _, _, _ => ⟨true,1⟩
  | n+1, off, h, i, j =>
    let u := split hk i
    let v := split hk j
    let eq := decide (v.out.1 = u.out.1)
    let here := !A[off]'(by omega) || eq
    let t := scan hk A n (off+1) (by omega) u.out.2 v.out.2
    ⟨here && t.out,u.probes + v.probes + 8 + t.probes⟩

theorem scan_iff (hk : 0 < k) (A : Vector Bool m) (off : Nat) (h : off+n ≤ m)
    (i j : Dir n k) :
    (scan hk A n off h i j).out = true ↔
      ∀ r : Fin n, A[off+r.val]'(by omega) = true →
        MoveTable.profileOfIndex hk j r = MoveTable.profileOfIndex hk i r := by
  induction n generalizing off with
  | zero => exact ⟨fun _ r => Fin.elim0 r,fun _ => rfl⟩
  | succ n ih =>
    rw [scan]
    dsimp only
    rw [Bool.and_eq_true,ih]
    simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
    constructor
    · rintro ⟨z,t⟩ r
      refine Fin.cases ?_ (fun a => ?_) r
      · simp only [Fin.val_zero,Nat.add_zero,split_zero]
        intro b
        exact z.resolve_left (by simp [b])
      · simp only [Fin.val_succ,split_succ]
        intro b
        exact t a (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b)
    · intro p
      constructor
      · cases b : A[off]'(by omega) with
        | false => exact .inl rfl
        | true =>
          right
          simpa only [split_zero] using p 0 (by simpa using b)
      · intro a b
        simpa only [split_succ] using p a.succ (by
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b)

def cost (n : Nat) := 14*n + 1

theorem scan_count (hk : 0 < k) (A : Vector Bool m) (off : Nat) (h : off+n ≤ m)
    (i j : Dir n k) :
    (scan hk A n off h i j).probes = cost n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    rw [scan]
    dsimp only
    rw [ih]
    simp only [split,cost]
    omega

def test (hk : 0 < k) (A : Vector Bool n) (i j : Dir n k) :=
  scan hk A n 0 (by omega) i j

theorem test_out (hk : 0 < k) (A : Vector Bool n) (i j : Dir n k) :
    (test hk A i j).out =
      agree A (MoveTable.profileOfIndex hk i) (MoveTable.profileOfIndex hk j) := by
  apply Bool.eq_iff_iff.mpr
  rw [test,scan_iff,agree_iff]
  simp only [Nat.zero_add,InputFormula.members]

theorem test_count (hk : 0 < k) (A : Vector Bool n) (i j : Dir n k) :
    (test hk A i j).probes = cost n := scan_count hk A _ _ i j

end ATL.TreeAutomaton.Eval.Profile
