import ATL.Complexity.ATSClauseBits

/-! MC-011. A binary output buffer with a local indexed charge.
One counter operation, comparison, bit access, list operation or
copy of a bit costs one. Small counters fit in a word. We allow
word shifts and bit length on those counters. Output concatenation
pays for the left spine every time. The scan charges for generation
of the iterator list as well as dispatch on every element.
Charges describe the algorithm with the counters erased. In
particular, the length in join records the number of bits copied.
It is not a second traversal in the writer being costed. -/
namespace ATL.Complexity.ATSClauses.Emit
open Encoding

structure Tape where
  out : Word
  cost : Nat
  paid : out.length ≤ cost

def extra (k : Nat) (a : Tape) : Tape :=
  ⟨a.out, k+a.cost, Nat.le_trans a.paid (Nat.le_add_left ..)⟩

def join (a b : Tape) : Tape :=
  ⟨a.out ++ b.out, a.cost + b.cost + a.out.length + 2, by
    rw [List.length_append]
    have := a.paid
    have := b.paid
    omega⟩

theorem join_bound (a b : Tape) {A B : Nat} (ha : a.cost ≤ A) (hb : b.cost ≤ B) :
    (join a b).cost ≤ 2*A+B+2 := by
  change a.cost + b.cost + a.out.length + 2 ≤ _
  have := a.paid
  omega

variable {α : Type}

def sweep (f : α → Tape) : List α → Tape
  | [] => ⟨[],1,Nat.zero_le _⟩
  | i :: is => extra 6 (join (f i) (sweep f is))

theorem sweep_out (f : α → Tape) (xs : List α) :
    (sweep f xs).out = xs.flatMap (fun x => (f x).out) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change (f i).out ++ (sweep f is).out = _
    rw [ih,List.flatMap_cons]

theorem sweep_bound (f : α → Tape) (xs : List α) {K : Nat}
    (h : ∀ i ∈ xs, (f i).cost ≤ K) :
    (sweep f xs).cost ≤ xs.length * (2*K+8) + 1 := by
  induction xs with
  | nil => simp [sweep]
  | cons i is ih =>
    have e := join_bound _ _ (h i (.head _)) (ih fun j hj => h j (.tail _ hj))
    change 6 + (join (f i) (sweep f is)).cost ≤ _
    rw [List.length_cons,Nat.succ_mul]
    omega

/-- Count a unary field including the terminator. -/
def unary (n : Nat) : Tape :=
  ⟨putHeader n [], 3*n+3, by rw [putHeader_length]; simp; omega⟩

/-- The state count is computed as 8n+1. Computing the width
and emitting each index digit have explicit word charges. -/
def dest {n : Nat} (i : S n) : Tape :=
  ⟨putIndex (i.cast (states_length n)) [], 6*indexWidth (8*n+1)+4, by
    rw [putIndex_length,List.length_nil]
    omega⟩

theorem dest_out {n : Nat} (i : S n) :
    (dest i).out = (Listed.Field.dest (states n).length).bits i := by
  suffices ∀ {p q : Nat} (h : p = q) (j : Fin p), putIndex (j.cast h) [] = putIndex j [] from
    this (states_length n) i
  rintro p _ rfl j
  rfl

end ATL.Complexity.ATSClauses.Emit
