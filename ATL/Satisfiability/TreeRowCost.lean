import ATL.Satisfiability.TreeBound

/-! Refine a signed-row probe by evaluating each visited formula node
once and comparing full proposals with completions. A profile-pair
test includes one request lookup. No expansion into DNF occurs. -/
namespace ATL.TreeAutomaton.Eval
open AlternatingTree Bill
variable {n k p : Nat}

def matrix (hk : 0 < k) (A : Vector Bool n) (b : Bool) (R : Dir n k → Bool) : Bill Bool :=
  let ids := List.finRange (k^n)
  let row (i : Dir n k) : Bill Bool :=
    let m := scan (probe fun j =>
      let ok := agree A (MoveTable.profileOfIndex hk i) (MoveTable.profileOfIndex hk j)
      if b then ok && R j else !ok || R j) ids
    ⟨if b then m.out.any id else m.out.all id,m.probes⟩
  let t := scan row ids
  ⟨if b then t.out.all id else t.out.any id,t.probes⟩

theorem matrix_out (hk : 0 < k) (A : Vector Bool n) (b : Bool) (R : Dir n k → Bool) :
    (matrix hk A b R).out = modalB hk A b R := by
  cases b <;> simp [matrix,modalB,scan_out,probe,List.any_map,List.all_map,Function.comp_def]

theorem matrix_le (hk : 0 < k) (A : Vector Bool n) (b : Bool) (R : Dir n k → Bool) :
    (matrix hk A b R).probes ≤ k^n * k^n := by
  unfold matrix
  dsimp only
  apply Nat.le_trans (scan_le _ _ (k^n) _)
  · rw [List.length_finRange]; exact Nat.le_refl _
  · intro i _
    simp only [probe_count,List.length_finRange,Nat.le_refl]

def combine (f : Bool → Bool → Bool) (a b : Bill Bool) : Bill Bool :=
  ⟨f a.out b.out,a.probes + b.probes⟩

def tick (x : Bill Bool) : Bill Bool := ⟨x.out,x.probes + 1⟩

def rowBill (hk : 0 < k) (l : Bits p) (R : Dir n k → Code n p → Bool) :
    Bool → InputFormula n p → Bill Bool
  | b,.atom a => ⟨if b then !(l a) else l a,1⟩
  | b,.neg g => tick (rowBill hk l R (!b) g)
  | b,.disj f g => tick (combine (if b then Bool.and else Bool.or)
      (rowBill hk l R b f) (rowBill hk l R b g))
  | b,.next A f => tick (matrix hk A b fun i => R i (b,f))
  | b,.always A f => tick (combine (if b then Bool.or else Bool.and)
      (rowBill hk l R b f) (matrix hk A b fun i => R i (b,.always A f)))
  | b,.until A f g => tick (combine (if b then Bool.and else Bool.or)
      (rowBill hk l R b g) (combine (if b then Bool.or else Bool.and)
        (rowBill hk l R b f) (matrix hk A b fun i => R i (b,.until A f g))))

theorem row_out (hk : 0 < k) (l : Bits p) (R : Dir n k → Code n p → Bool)
    (b : Bool) (f : InputFormula n p) :
    (rowBill hk l R b f).out = eval hk l R b f := by
  induction f generalizing b <;> cases b <;> simp [rowBill,eval,tick,combine,matrix_out, *]

theorem row_le (hk : 0 < k) (l : Bits p) (R : Dir n k → Code n p → Bool)
    (b : Bool) (f : InputFormula n p) :
    (rowBill hk l R b f).probes ≤ f.decode.nodeCount * (k^n * k^n + 1) := by
  induction f generalizing b with
  | atom a => simp [rowBill,InputFormula.decode,Formula.nodeCount]
  | neg g ih =>
    simp only [rowBill,tick,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul]
    have := ih (!b)
    omega
  | disj f g ih jh =>
    simp only [rowBill,tick,combine,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul]
    have := ih b
    have := jh b
    omega
  | next A f ih =>
    simp only [rowBill,tick,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul]
    have := matrix_le hk A b (fun i => R i (b,f))
    omega
  | always A f ih =>
    simp only [rowBill,tick,combine,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul]
    have := ih b
    have := matrix_le hk A b (fun i => R i (b,.always A f))
    omega
  | «until» A f g ih jh =>
    simp only [rowBill,tick,combine,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul]
    have := ih b
    have := jh b
    have := matrix_le hk A b (fun i => R i (b,.until A f g))
    omega

theorem active_bound (hk : 0 < k) (f : InputFormula n p) (q : Code n p)
    (m : q ∈ (data hk f).states) (a : Bits p) (t : Table (Code n p) (k^n)) :
    let b := rowBill hk a (request f q t) q.1 q.2
    b.out = (data hk f).test q a t ∧ b.probes ≤ f.decode.nodeCount * (k^n * k^n + 1) := by
  have u : unpack q ∈ states f.decode :=
    (member f (unpack q)).mp (by rw [pack_unpack]; exact m)
  have size := part_size (mem_states.mp u)
  exact ⟨row_out ..,Nat.le_trans (row_le ..) (Nat.mul_le_mul_right _ size)⟩

end ATL.TreeAutomaton.Eval
