import ATL.Satisfiability.TreeCharges

/-! Eager structural comparisons for the projected tree search. Charge
a tag comparison at each visited node and one comparison for each
pair of atom indices, signs, direction indices or mask bits. The mask
loop visits each bit directly. Fin comparisons have unit cost here. -/
namespace ATL.TreeAutomaton.Eval.Compare
open AlternatingTree
variable {n p d m : Nat}

def prefixBits (A B : Vector Bool n) : (i : Nat) → i ≤ n → Bill Bool
  | 0, _ => ⟨true,0⟩
  | j+1, h =>
    let t := prefixBits A B j (Nat.le_of_succ_le h)
    ⟨(A[j] == B[j]) && t.out,t.probes + 1⟩

theorem prefix_spec (A B : Vector Bool n) (i : Nat) (h : i ≤ n) :
    ((prefixBits A B i h).out = true ↔ ∀ j, (hj : j < i) →
      A[j]'(Nat.lt_of_lt_of_le hj h) = B[j]'(Nat.lt_of_lt_of_le hj h)) ∧
    (prefixBits A B i h).probes = i := by
  induction i with
  | zero => simp [prefixBits]
  | succ i ih =>
    have u := ih (Nat.le_of_succ_le h)
    simp only [prefixBits,Bool.and_eq_true,beq_iff_eq,u.1,u.2,and_true]
    constructor
    · rintro ⟨a,b⟩ j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
      · exact a
      · exact b _ lt
    · exact fun t => ⟨t i (Nat.lt_succ_self _),fun j hj => t j (Nat.lt_succ_of_lt hj)⟩

def mask (A B : Vector Bool n) := prefixBits A B n (Nat.le_refl n)

theorem mask_iff (A B : Vector Bool n) : (mask A B).out = true ↔ A = B := by
  rw [mask,(prefix_spec ..).1,Vector.ext_iff]

theorem mask_count (A B : Vector Bool n) : (mask A B).probes = n :=
  (prefix_spec ..).2

def formula : InputFormula n p → InputFormula n p → Bill Bool
  | .atom a, .atom b => ⟨a == b,2⟩
  | .neg f, .neg g => tick (formula f g)
  | .disj f g, .disj u v => tick (Bill.both (formula f u) (formula g v))
  | .next A f, .next B g => tick (Bill.both (mask A B) (formula f g))
  | .always A f, .always B g => tick (Bill.both (mask A B) (formula f g))
  | .until A f g, .until B u v =>
    tick (Bill.both (mask A B) (Bill.both (formula f u) (formula g v)))
  | _, _ => ⟨false,1⟩

theorem formula_iff (f g : InputFormula n p) :
    (formula f g).out = true ↔ f = g := by
  induction f generalizing g <;> cases g <;>
    simp [formula,tick,Bill.both,mask_iff, *]

theorem formula_out (f g : InputFormula n p) :
    (formula f g).out = (f == g) :=
  Bool.eq_iff_iff.mpr ((formula_iff _ _).trans beq_iff_eq.symm)

theorem formula_le (f g : InputFormula n p) :
    (formula f g).probes ≤ (n+2)*f.decode.nodeCount := by
  induction f generalizing g <;> cases g <;>
    simp only [formula,tick,Bill.both,mask_count,InputFormula.decode,
      Formula.nodeCount,Nat.mul_add,Nat.mul_one] <;> first | omega | grind

def code (x y : Code n p) :=
  Bill.both ⟨x.1 == y.1,1⟩ (formula x.2 y.2)

def codePrice (n m : Nat) := (n+2)*m + 1

theorem code_out (x y : Code n p) : (code x y).out = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [code,Bill.both,Bool.and_eq_true,beq_iff_eq,formula_iff,Prod.ext_iff]

theorem code_le (x y : Code n p) (h : x.2.decode.nodeCount ≤ m) :
    (code x y).probes ≤ codePrice n m := by
  have t := Nat.le_trans (formula_le x.2 y.2) (Nat.mul_le_mul_left _ h)
  simp only [code,Bill.both,codePrice]
  omega

def triple (x y : Code n p × Fin d × Code n p) :=
  Bill.both (code x.1 y.1) (Bill.both ⟨x.2.1 == y.2.1,1⟩ (code x.2.2 y.2.2))

def triplePrice (n m : Nat) := 2 * codePrice n m + 1

theorem triple_out (x y : Code n p × Fin d × Code n p) :
    (triple x y).out = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [triple,Bill.both,Bool.and_eq_true,code_out,beq_iff_eq,Prod.ext_iff]

theorem triple_le (x y : Code n p × Fin d × Code n p)
    (h : x.1.2.decode.nodeCount ≤ m) (k : x.2.2.2.decode.nodeCount ≤ m) :
    (triple x y).probes ≤ triplePrice n m := by
  have a := code_le x.1 y.1 h
  have b := code_le x.2.2 y.2.2 k
  simp only [triple,Bill.both,triplePrice]
  omega

theorem signed_size {f : InputFormula n p} {q : Code n p} (h : q ∈ signed f) :
    q.2.decode.nodeCount ≤ f.decode.nodeCount := by
  have u : unpack q ∈ states f.decode :=
    (member f (unpack q)).mp (by rw [pack_unpack]; exact h)
  exact part_size (mem_states.mp u)

theorem table_states {Q L : Type} {qs : List Q} {ls : List L} {a : L} {t : Table Q d}
    (j : (a,t) ∈ choices qs ls d) (x : Q × Fin d × Q) (hx : x ∈ t) :
    x.1 ∈ qs ∧ x.2.2 ∈ qs := by
  obtain ⟨q,i,r⟩ := x
  have b := cross_mem.mp (subset_of_mem_subsets (cross_mem.mp j).2 _ hx)
  exact ⟨b.1,(cross_mem.mp b.2).2⟩

/-- An eager membership loop. Charge one list inspection for each
cell and the end marker in addition to the comparator bill. -/
@[specialize] def findWith {X : Type} (eq : X → X → Bill Bool) (y : X) : List X → Bill Bool
  | [] => ⟨false,1⟩
  | x :: l =>
    let a := eq x y
    let b := findWith eq y l
    ⟨a.out || b.out,a.probes + b.probes + 1⟩

theorem findWith_out {X : Type} [BEq X] [LawfulBEq X] (eq : X → X → Bill Bool)
    (ok : ∀ x y, (eq x y).out = (x == y)) (y : X) (xs : List X) :
    (findWith eq y xs).out = xs.contains y := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction xs with
  | nil => simp [findWith]
  | cons x l ih =>
    simp only [findWith,Bool.or_eq_true,ok,beq_iff_eq,ih,List.mem_cons]
    rw [eq_comm (a := x)]

theorem findWith_le {X : Type} (eq : X → X → Bill Bool) (y : X) (xs : List X)
    (cost : Nat) (h : ∀ x ∈ xs, (eq x y).probes ≤ cost) :
    (findWith eq y xs).probes ≤ xs.length * (cost + 1) + 1 := by
  induction xs with
  | nil => simp [findWith]
  | cons x l ih =>
    have u := h x List.mem_cons_self
    have v := ih (fun z hz => h z (.tail _ hz))
    simp only [findWith,List.length_cons,Nat.succ_mul]
    omega

def findCode (xs : List (Code n p)) (q : Code n p) := findWith code q xs

theorem findCode_out (xs : List (Code n p)) (q : Code n p) :
    (findCode xs q).out = xs.contains q :=
  findWith_out _ code_out q xs

theorem findCode_le {f : InputFormula n p} {xs : List (Code n p)}
    (h : ∀ x ∈ xs, x ∈ signed f) (q : Code n p) :
    (findCode xs q).probes ≤ xs.length * (codePrice n f.decode.nodeCount + 1) + 1 :=
  findWith_le _ _ _ _ (fun x hx => code_le _ _ (signed_size (h x hx)))

def findTriple (t : Table (Code n p) d) (x : Code n p × Fin d × Code n p) :=
  findWith triple x t

theorem findTriple_out (t : Table (Code n p) d) (x : Code n p × Fin d × Code n p) :
    (findTriple t x).out = t.contains x :=
  findWith_out _ triple_out x t

theorem findTriple_le {f : InputFormula n p} {L : Type} {ls : List L} {a : L}
    {t : Table (Code n p) d} (j : (a,t) ∈ choices (signed f) ls d)
    (x : Code n p × Fin d × Code n p) :
    (findTriple t x).probes ≤ t.length * (triplePrice n f.decode.nodeCount + 1) + 1 := by
  apply findWith_le
  intro z hz
  have h := table_states j z hz
  exact triple_le _ _ (signed_size h.1) (signed_size h.2)

end ATL.TreeAutomaton.Eval.Compare
