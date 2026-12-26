import ATL.Complexity.ATSSNSATWire
import ATL.Complexity.ATSSNSATEmit

/-! Indexed writer for the complete listed word. The only query
to the source is to the indexed input clauses. No previous answer
is supplied or evaluated. The formula depth is the level count. -/
namespace ATL.Complexity.ATSSNSAT
open Encoding ATSClauses.Emit
variable {m n p : Nat} (x : Instance m n p)

def address (n : Nat) (r : Fin p) : Tape :=
  ⟨putIndex (rootPos n r) [],6*indexWidth ((8*n+3)*p)+12,by
    rw [putIndex_length,List.length_nil]
    omega⟩

def writeAt (r : Fin p) : Tape :=
  join (unary (m+p+1)) (join (unary 2) (join (unary ((8*n+3)*p))
    (join (address n r) (join (Emit.rows x) (question m p p)))))

theorem writeAt_eq (r : Fin p) : (writeAt x r).out = word x r p := by
  have a : (unary (m+p+1)).out = Listed.Field.positive.bits (source x r p).players := by
    change putHeader _ [] = putHeader (players m p).length []
    rw [players_length]
  have b : (unary ((8*n+3)*p)).out = Listed.Field.positive.bits (source x r p).states := by
    change putHeader _ [] = putHeader (states n p).length []
    rw [states_length]
  have d : (address n r).out = (Listed.Field.dest (states n p).length).bits
      ((directory x).points.encode (.root r)) := root_bits x r
  simp only [writeAt,join,a,b,d,Emit.rows_out,question_eq]
  simp only [word,Listed.Wire.encode,Listed.Wire.frame,Listed.Wire.prefixOf,List.append_assoc]
  rfl

def bound (m n p : Nat) :=
  2*Emit.budget m n p + 16*(14+p*(42+3*(m+p+1))) + 6*(m+p+1) + 18*((8*n+3)*p)+80

theorem writeAt_cost (r : Fin p) : (writeAt x r).cost ≤ bound m n p := by
  have a := join_bound _ (question m p p) (Emit.rows_bound x) (Nat.le_refl _)
  have b := join_bound (address n r) _ (Nat.le_refl _) a
  have c := join_bound (unary ((8*n+3)*p)) _ (Nat.le_refl _) b
  have d := join_bound (unary 2) _ (Nat.le_refl _) c
  apply Nat.le_trans (join_bound (unary (m+p+1)) _ (Nat.le_refl _) d)
  have := Nat.log2_le_self ((8*n+3)*p-1)
  dsimp only [unary,question,address,indexWidth,bound]
  omega

theorem bound_mono {M N P : Nat} (hm : m ≤ M) (hn : n ≤ N) (hp : p ≤ P) :
    bound m n p ≤ bound M N P := by
  have := Emit.budget_mono hm hn hp
  have a : (8*n+3)*p ≤ (8*N+3)*P := Nat.mul_le_mul (by omega) hp
  have b : p*(42+3*(m+p+1)) ≤ P*(42+3*(M+P+1)) := Nat.mul_le_mul hp (by omega)
  unfold bound
  omega

def write (h : 0 < p) := writeAt x ⟨p-1,by omega⟩

theorem compiled (h : 0 < p) :
    let t := write x h
    t.out = reduction x h ∧ (ATSOnWords.Holds t.out ↔ Yes x h) ∧
    t.out.length ≤ t.cost ∧ t.cost ≤ bound m n p := by
  have e : (write x h).out = reduction x h := writeAt_eq x _
  exact ⟨e,by rw [e]; exact last_word x h,(write x h).paid,writeAt_cost x _⟩

end ATL.Complexity.ATSSNSAT
