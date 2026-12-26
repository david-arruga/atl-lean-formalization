import ATL.Satisfiability.TreeTraversal
import ATL.Satisfiability.TreeProfile

/-! Indexed charges for signed rows. Both nested folds borrow the same
direction list. The inner fold compares two decoded profiles and makes
one priced request on every iteration, including incompatible pairs.
Letters are the actual subset lists. Every lookup scans the list. -/
namespace ATL.TreeAutomaton.Eval.Weighted
open AlternatingTree
variable {n k p m w : Nat}

open Work

theorem reduce_out {X : Type} (all : Bool) (f : X → Bill Bool) (xs : List X) :
    (reduce all f xs).out =
      if all then xs.all (fun x => (f x).out) else xs.any (fun x => (f x).out) := by
  induction xs <;> cases all <;> simp_all [reduce]

theorem reduce_le {X : Type} (all : Bool) (f : X → Bill Bool) (xs : List X)
    (u : Nat) (h : ∀ x, (f x).probes ≤ u) :
    (reduce all f xs).probes ≤ xs.length * (u + 3) + 1 := by
  induction xs with
  | nil => simp [reduce]
  | cons x xs ih =>
    simp only [reduce,List.length_cons,Nat.succ_mul]
    have := h x
    omega

/-- Four extra units for the signed request wrapper, polarity branch
and at most two Boolean operations. -/
def matrix (hk : 0 < k) (dirs : List (Dir n k)) (A : Vector Bool n) (b : Bool)
    (R : Dir n k → Bill Bool) : Bill Bool :=
  reduce b (fun i => reduce (!b) (fun j =>
    let t := Profile.test hk A i j
    let r := R j
    ⟨if b then t.out && r.out else !t.out || r.out,t.probes + r.probes + 4⟩) dirs) dirs

theorem matrix_out (hk : 0 < k) (dirs : List (Dir n k)) (A : Vector Bool n) (b : Bool)
    (R : Dir n k → Bill Bool) (hd : dirs = List.finRange (k^n)) :
    (matrix hk dirs A b R).out = modalB hk A b (fun j => (R j).out) := by
  subst dirs
  cases b <;> simp [matrix,reduce_out,Profile.test_out,modalB]

def matrixCost (n d w : Nat) := d * (d * (Profile.cost n + w + 7) + 4) + 1

theorem matrix_le (hk : 0 < k) (dirs : List (Dir n k)) (A : Vector Bool n) (b : Bool)
    (R : Dir n k → Bill Bool) (hd : dirs = List.finRange (k^n)) (h : ∀ j, (R j).probes ≤ w) :
    (matrix hk dirs A b R).probes ≤ matrixCost n (k^n) w := by
  have length : dirs.length = k^n := by rw [hd,List.length_finRange]
  unfold matrixCost matrix
  rw [← length]
  apply reduce_le _ _ _ (dirs.length * (Profile.cost n + w + 7) + 1)
  intro i
  apply reduce_le _ _ _ (Profile.cost n + w + 4)
  intro j
  simp only [Profile.test_count]
  exact Nat.add_le_add_right (Nat.add_le_add_left (h j) _) _

/-- One comparison and advance per position, including repeated positions. -/
def readBit (i : Fin p) : List (Fin p) → Bill Bool
  | [] => ⟨false,1⟩
  | a :: l =>
    let t := readBit i l
    ⟨(i == a) || t.out,t.probes+1⟩

theorem read_spec (i : Fin p) (l : List (Fin p)) :
    (readBit i l).out = l.contains i ∧ (readBit i l).probes = l.length+1 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    simp only [readBit,ih.1,ih.2,List.length_cons,and_true]
    apply Bool.eq_iff_iff.mpr
    simp

/-- A fixed allowance for pattern matching, the signed constructor,
branching on polarity and local connectives. An atom also pays for its full membership scan. -/
def step (r : Bill Bool) : Bill Bool := ⟨r.out,r.probes + 9⟩

def row (hk : 0 < k) (dirs : List (Dir n k)) (l : List (Fin p))
    (R : Dir n k → Code n p → Bill Bool) : Bool → InputFormula n p → Bill Bool
  | b,.atom a =>
    let t := readBit a l
    step ⟨if b then !t.out else t.out,t.probes⟩
  | b,.neg g => step (row hk dirs l R (!b) g)
  | b,.disj f g => step (combine (if b then Bool.and else Bool.or)
      (row hk dirs l R b f) (row hk dirs l R b g))
  | b,.next A f => step (matrix hk dirs A b fun i => R i (b,f))
  | b,.always A f => step (combine (if b then Bool.or else Bool.and)
      (row hk dirs l R b f) (matrix hk dirs A b fun i => R i (b,.always A f)))
  | b,.until A f g => step (combine (if b then Bool.and else Bool.or)
      (row hk dirs l R b g) (combine (if b then Bool.or else Bool.and)
        (row hk dirs l R b f) (matrix hk dirs A b fun i => R i (b,.until A f g))))

theorem row_out (hk : 0 < k) (dirs : List (Dir n k)) (l : List (Fin p))
    (R : Dir n k → Code n p → Bill Bool) (b : Bool) (f : InputFormula n p)
    (hd : dirs = List.finRange (k^n)) :
    (row hk dirs l R b f).out = eval hk (fun i => l.contains i) (fun i x => (R i x).out) b f := by
  have mat := fun A b r => matrix_out hk dirs A b r hd
  clear hd
  induction f generalizing b <;> cases b <;> simp [row,eval,step,combine,(read_spec ..).1, *]

def nodeCost (n p d w : Nat) := p + 10 + matrixCost n d w

theorem row_le (hk : 0 < k) (dirs : List (Dir n k)) (l : List (Fin p))
    (R : Dir n k → Code n p → Bill Bool) (b : Bool) (f : InputFormula n p)
    (hd : dirs = List.finRange (k^n)) (hl : l.length ≤ p) (hf : f.decode.nodeCount ≤ m)
    (hr : ∀ i x, x.2.decode.nodeCount ≤ m → (R i x).probes ≤ w) :
    (row hk dirs l R b f).probes ≤ f.decode.nodeCount * nodeCost n p (k^n) w := by
  have mat (A : Vector Bool n) (b : Bool) (g : InputFormula n p) (h : g.decode.nodeCount ≤ m) :=
    matrix_le hk dirs A b (fun i => R i (b,g)) hd (fun i => hr i (b,g) h)
  have slack : p + 10 + matrixCost n (k^n) w = nodeCost n p (k^n) w := rfl
  induction f generalizing b with
  | atom a =>
    simp only [row,step,InputFormula.decode,Formula.nodeCount,Nat.one_mul,(read_spec ..).2]
    omega
  | neg g ih =>
    simp only [row,step,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul] at hf ⊢
    have := ih (!b) (by omega)
    omega
  | disj f g ih jh =>
    simp only [row,step,combine,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul] at hf ⊢
    have h := ih b (by omega)
    have j := jh b (by omega)
    omega
  | next A f ih =>
    simp only [row,step,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul] at hf ⊢
    have := mat A b f (by omega)
    omega
  | always A f ih =>
    have t := mat A b (.always A f) hf
    simp only [row,step,combine,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul] at hf ⊢
    have h := ih b (by omega)
    omega
  | «until» A f g ih jh =>
    have t := mat A b (.until A f g) hf
    simp only [row,step,combine,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul] at hf ⊢
    have h := ih b (by omega)
    have j := jh b (by omega)
    omega

end ATL.TreeAutomaton.Eval.Weighted
