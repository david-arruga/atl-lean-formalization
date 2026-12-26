import ATL.Complexity.ATSClauseClock

/-! Indexed writer from a table of three-literal clauses to a binary
SAT query. The canonical spellings use the same positive width for
all identifiers. Input literal fields support indexed access. -/
namespace ATL.Complexity.ATSClauses.Binary
open Encoding
variable {m n : Nat} (x : Instance m n)

theorem spelled_size (j : Fin n) : (rowBits (spell x j)).length = 6*indexWidth m+6 := by
  rw [row_length]
  simp only [spell,code,putIndex_length,List.length_nil]
  omega

/-- Each iteration reads three indexed literals. Allow six word
operations per binary digit, up to six per escaped digit and four
per digit for copies. Reserve 40 further operations per clause for
the three signs, tags, width, iterator and fixed overhead. -/
def render : List (Fin n) → Emit.Tape
  | [] => ⟨[false],3,by decide⟩
  | j :: js =>
    let r := render js
    ⟨true :: (rowBits (spell x j) ++ r.out),r.cost+48*indexWidth m+40,by
      have := r.paid
      rw [List.length_cons,List.length_append,spelled_size]
      omega⟩

theorem render_eq (js : List (Fin n)) :
    (render x js).out = printForm (js.map (spell x)) := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [render,List.map_cons,printForm]; dsimp only; rw [ih]

theorem render_cost (js : List (Fin n)) :
    (render x js).cost = js.length*(48*indexWidth m+40)+3 := by
  induction js with
  | nil => simp [render]
  | cons j js ih => simp only [render,List.length_cons,Nat.succ_mul,ih]; omega

def write : Emit.Tape := render x (List.finRange n)

theorem write_eq : (write x).out = printForm (printed x) := render_eq x _

theorem write_cost : (write x).cost = n*(48*indexWidth m+40)+3 := by
  rw [write,render_cost,List.length_finRange]

theorem write_bound : (write x).cost ≤ 100 * (n+1)*(m+1) := by
  have a : 48*indexWidth m+40 ≤ 100*(m+1) := by
    unfold indexWidth
    have := Nat.log2_le_self (m-1)
    omega
  have b := Nat.mul_le_mul_left n a
  rw [Nat.mul_left_comm n 100] at b
  rw [write_cost,Nat.mul_assoc,Nat.succ_mul n (m+1)]
  omega

theorem write_correct : Yes (write x).out ↔ Satisfiable x := by
  rw [write_eq,yes_print,printed_sat]

end ATL.Complexity.ATSClauses.Binary
