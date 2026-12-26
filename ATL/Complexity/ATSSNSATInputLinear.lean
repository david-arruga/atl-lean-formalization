import ATL.Complexity.ATSSNSATInputRate

/-! Linear indexed parsing time even for malformed inputs. The
charge for validation is incurred only after the whole matrix
has been read. It never includes the truth of the SNSAT instance. -/
namespace ATL.Complexity.ATSSNSAT.Input
open Encoding Guarded

variable {m n p L : Nat}

theorem literal_rate (hm : m ≤ L) (hp : p ≤ L) :
    (literal m p).Rate 8 (8*L+24) := by
  refine ⟨fun a => Nat.lt_of_lt_of_le (by decide : 0 < 3) (literal_length a).1,?_,?_⟩
  · intro w a r e
    rw [((literal m p).exactRead ..).mp e]
    obtain ⟨i,s⟩ := a
    cases i <;> simp only [literal,literalBits,List.cons_append,readLiteral,readPart,
      List.length_cons,putIndex_length,List.length_nil] <;> omega
  · intro w _
    have a := Nat.log2_le_self (m-1)
    have b := Nat.log2_le_self (p-1)
    match w with
    | [] => simp [literal,readLiteral]
    | false::w | true::w =>
      simp only [literal,readLiteral,readPart,indexWidth]
      omega

theorem matrix_rate (hm : m ≤ L) (hp : p ≤ L) (hn' : 0 < n) (hp' : 0 < p) :
    (matrix m n p).Rate 86 (8*L+42) := by
  have a := (((literal_rate hm hp).directory (by decide : 0 < 3)).directory hn').directory hp'
  exact a

theorem validation_cost {a : Matrix m n p} (hn : 0 < n) :
    (validate a).cost ≤ 8*((matrix m n p).bits a).length+8 := by
  have b := (matrix_bounds a).1
  have c := Nat.mul_le_mul_right p hn
  simp only [validate,Nat.mul_add,Nat.mul_left_comm p,Nat.mul_comm p n]
  omega

theorem complete_linear (hm : m ≤ L) (hp : p ≤ L)
    {w : Word} (len : w.length ≤ L) : (complete m n p w).cost ≤ 102*L+62 := by
  unfold complete
  split
  · rename_i hn'
    split
    · rename_i hp'
      have h := (matrix_rate hm hp hn' hp').cost w
      dsimp only
      split
      · rename_i a e
        have v := validation_cost (a:=a) hn'
        have exactLen := ((matrix m n p).exactRead ..).mp e
        rw [List.append_nil] at exactLen
        rw [← exactLen] at v
        dsimp only
        omega
      · dsimp only
        omega
    · dsimp only; omega
  · dsimp only; omega

theorem parse_linear (w : Word) : (parse w).cost ≤ 126*w.length+86 := by
  let L := w.length
  have e : 126*L+86 = 102*L+62 + (8*L+8) + (8*L+8) + (8*L+8) := by omega
  rw [parse,e]
  apply header_cost (Nat.le_refl _)
  intro m hm a ha
  apply header_cost ha
  intro n _ b hb
  apply header_cost hb
  exact fun p hp r hr => complete_linear hm hp hr

end ATL.Complexity.ATSSNSAT.Input
