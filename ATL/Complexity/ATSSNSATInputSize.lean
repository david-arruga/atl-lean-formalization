import ATL.Complexity.ATSSNSATInput

/-! The three unary headers are followed by exactly three tagged
signed literals per clause. Each literal takes at least three bits. -/
namespace ATL.Complexity.ATSSNSAT.Input
open Encoding

variable {m n p : Nat}

theorem literal_length (l : Literal m p) :
    3 ≤ (literalBits l).length ∧
    (literalBits l).length ≤ max (indexWidth m) (indexWidth p) + 2 := by
  have a := indexWidth_pos m
  have b := indexWidth_pos p
  obtain ⟨i,s⟩ := l
  cases i <;> simp only [literalBits,List.length_cons,putIndex_length,List.length_nil] <;> omega

theorem flat_bounds {ι : Type} (xs : List ι) (f : ι → Word) {a b : Nat}
    (h : ∀ i, a ≤ (f i).length ∧ (f i).length ≤ b) :
    xs.length*a ≤ (xs.flatMap f).length ∧ (xs.flatMap f).length ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem Reader.directory_bounds {α : Type} {c : Reader α} {k a b : Nat}
    (h : ∀ x, a ≤ (c.bits x).length ∧ (c.bits x).length ≤ b) (f : Fin k → α) :
    k*a ≤ ((c.directory k).bits f).length ∧ ((c.directory k).bits f).length ≤ k*b := by
  simpa only [List.length_finRange,Reader.directory] using
    flat_bounds (List.finRange k) (fun i => c.bits (f i)) (fun i => h (f i))

theorem matrix_bounds (a : Matrix m n p) :
    9 * (n*p) ≤ ((matrix m n p).bits a).length ∧
    ((matrix m n p).bits a).length ≤ p*(n*(3*(max (indexWidth m) (indexWidth p)+2))) := by
  have h := Reader.directory_bounds (c:=literal m p) literal_length (k:=3)
  have s := Reader.directory_bounds h (k:=n)
  have t := Reader.directory_bounds s a
  exact ⟨by simpa only [show 3*3=9 from rfl, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc,matrix] using t.1,t.2⟩

theorem encode_length (d : Data) :
    (encode d).length = d.m+d.n+d.p+3+(payload d).length := by
  simp only [encode,putHeader_length]
  omega

theorem minimum {w : Word} {d : Data} (h : (parse w).out = some d) :
    d.m+d.n+d.p+3+9*(d.n*d.p) ≤ w.length := by
  rw [(parse_iff ..).mp h,encode_length]
  exact Nat.add_le_add_left (matrix_bounds d.game.clause).1 _

theorem np {w : Word} {d : Data} (h : (parse w).out = some d) :
    d.n*d.p ≤ w.length := by
  have := minimum h
  omega

end ATL.Complexity.ATSSNSAT.Input
