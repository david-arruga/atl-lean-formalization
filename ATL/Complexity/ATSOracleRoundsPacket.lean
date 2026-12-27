import ATL.Complexity.ATSOracleRounds

/-! The exact packet generated in round i, with two equally sized
fields after the original word. A zero answer remains present. -/
namespace ATL.Complexity.ATSOracleRounds
open Encoding ATSSequential ATSVerifier

def ones (i : Nat) : Word := List.replicate i true
def zeros (i : Nat) : Word := List.replicate i false

theorem header (n : Nat) (w : Word) : putHeader n w = ones n ++ false :: w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [putHeader,ih]; rfl

variable {p : Nat}

def past (a : Fin p → Bool) (i : Nat) := (List.ofFn a).take i

theorem past_length (a : Fin p → Bool) {i : Nat} (hi : i ≤ p) :
    (past a i).length = i := by
  simp [past,List.length_take,Nat.min_eq_left hi]

theorem past_succ (a : Fin p → Bool) (r : Fin p) :
    past a (r.val+1) = past a r.val ++ [a r] := by
  rw [past,past,List.take_succ_eq_append_getElem (by simp),List.getElem_ofFn]

theorem presence (r : Fin p) :
    List.ofFn (present r) = ones r.val ++ zeros (p-r.val) := by
  have len : (ones r.val).length = r.val := List.length_replicate
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,len,zeros,List.length_replicate]
    omega
  · intro j _ _
    rw [List.getElem_ofFn,present]
    by_cases h : j < r.val
    · rw [List.getElem_append_left (by omega),decide_eq_true h]
      exact (List.getElem_replicate _).symm
    · rw [List.getElem_append_right (by omega),decide_eq_false h]
      exact (List.getElem_replicate _).symm

theorem earlier_bits (a : Fin p → Bool) (r : Fin p) :
    List.ofFn (earlier a r) = past a r.val ++ zeros (p-r.val) := by
  have len := past_length a (Nat.le_of_lt r.isLt)
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,len,zeros,List.length_replicate]
    omega
  · intro j _ _
    rw [List.getElem_ofFn,earlier]
    by_cases h : j < r.val
    · rw [List.getElem_append_left (by omega),if_pos h]
      simp only [past,List.getElem_take,List.getElem_ofFn]
    · rw [List.getElem_append_right (by omega),if_neg h]
      exact (List.getElem_replicate _).symm

def packet (w v : Word) (f : Nat) : Word :=
  prefixOf w ++ (ones v.length ++ zeros f) ++ (v ++ zeros f)

theorem packet_eq (w : Word) (a : Fin p → Bool) (r : Fin p) :
    packet w (past a r.val) (p-r.val) = ATSSequential.input w a r [] := by
  simp only [packet,ATSSequential.input,past_length a (Nat.le_of_lt r.isLt),presence,
    earlier_bits,List.append_nil,List.append_assoc]

end ATL.Complexity.ATSOracleRounds
