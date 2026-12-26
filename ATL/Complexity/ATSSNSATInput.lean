import ATL.Complexity.ATSSNSATInputParse

/-! Indexed reader on every binary word. The three unary headers
bound all directory dimensions by the original word length.
The charge includes invalid indices, failed dependency checks,
incomplete rows and leftover bits. -/
namespace ATL.Complexity.ATSSNSAT.Input
open Encoding Guarded

def matrixBudget (L : Nat) := L*(L*(48*L+170)+26)+10
def completeBudget (L : Nat) := matrixBudget L + (L*(64*L+8)+8)+12
def budget (L : Nat) := completeBudget L + 3*(8*L+8)

theorem matrix_fee {m n p L : Nat} (hm : m ≤ L) (hn : n ≤ L) (hp : p ≤ L) :
    (matrix m n p).fee ≤ matrixBudget L := by
  have a := Nat.log2_le_self (m-1)
  have b := Nat.log2_le_self (p-1)
  simp only [matrix,Reader.directory,literal,indexWidth,matrixBudget]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul hp
  rw [Nat.add_assoc]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul hn
  omega

theorem complete_cost {m n p L : Nat} (hm : m ≤ L) (hn : n ≤ L) (hp : p ≤ L)
    (w : Word) : (complete m n p w).cost ≤ completeBudget L := by
  have b := Nat.le_trans ((matrix m n p).bounded w) (matrix_fee hm hn hp)
  have v : p*(64*n+8)+8 ≤ L*(64*L+8)+8 :=
    Nat.add_le_add_right (Nat.mul_le_mul hp (by omega)) _
  unfold complete completeBudget
  split
  · split
    · dsimp only
      split <;> simp only [validate] <;> omega
    · dsimp only; omega
  · dsimp only; omega

theorem header_cost {w : Word} {k : Nat → Word → Bill (Option Data)} {L K : Nat}
    (len : w.length ≤ L)
    (tail : ∀ i, i ≤ L → ∀ r : Word, r.length ≤ L → (k i r).cost ≤ K) :
    (header k w).cost ≤ K + (8*L+8) := by
  rw [header]
  split
  · dsimp only; omega
  · rename_i i r e
    have q : i+1+r.length ≤ L := by
      rw [(readHeader_iff ..).mp e,putHeader_length] at len
      exact len
    have := tail i (by omega) r (by omega)
    dsimp only
    omega

theorem parse_cost (w : Word) : (parse w).cost ≤ budget w.length := by
  let L := w.length
  have e : budget L = completeBudget L + (8*L+8) + (8*L+8) + (8*L+8) := by
    unfold budget
    omega
  rw [parse,e]
  apply header_cost (Nat.le_refl _)
  intro m hm a ha
  apply header_cost ha
  intro n hn b hb
  apply header_cost hb
  exact fun p hp r _ => complete_cost hm hn hp r

theorem budget_mono {l L : Nat} (le : l ≤ L) : budget l ≤ budget L := by
  have b : matrixBudget l ≤ matrixBudget L := Nat.add_le_add_right
    (Nat.mul_le_mul le (Nat.add_le_add_right (Nat.mul_le_mul le (by omega)) _)) _
  have v : l*(64*l+8)+8 ≤ L*(64*L+8)+8 :=
    Nat.add_le_add_right (Nat.mul_le_mul le (by omega)) _
  unfold budget completeBudget
  omega

end ATL.Complexity.ATSSNSAT.Input
