import ATL.Encoding.ArrivalBitEndpoint
import ATL.Encoding.ListedCarry

/-! A single growing little-endian counter supplies the big-endian
identifier field of each profile before any proposal scans begin. -/
namespace ATL.Encoding.Listed.Forward.Tags
open Wire.Pull.Header Wire.Pull.Arithmetic Complexity.IndexOrder
variable {u : Nat}

def field (u : Nat) (c : Counter) : Word :=
  List.replicate (indexWidth u - c.digits.length) false ++ c.digits.reverse

private theorem leading (n : Nat) (w : Word) :
    value (List.replicate n false ++ w) = value w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih

theorem field_eq (i : Fin u) : field u (build i.val) = putIndex i [] := by
  have bound := minimal_build i.val (indexWidth u)
    (by rw [value_build]; exact Nat.lt_of_lt_of_le i.isLt (indexWidth_fits _))
  apply Complexity.IndexOrder.unique
  · rw [field,List.length_append,List.length_replicate,List.length_reverse,putIndex_length]
    simp only [List.length_nil]
    omega
  · rw [field,leading,index]
    exact value_build _

abbrev Item := Word × Word

def mark (u : Nat) : Counter → List Word → List Item × Counter
  | c, [] => ([],c)
  | c, w::ws =>
    let t := mark u (advance c) ws
    ((w,field u c)::t.1,t.2)

theorem final_counter (u b : Nat) (ws : List Word) :
    (mark u (build b) ws).2 = build (b+ws.length) := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih =>
    rw [mark,List.length_cons]
    change (mark u (build (b+1)) ws).2 = _
    rw [ih,show b+1+ws.length = b+(ws.length+1) by omega]

theorem tag_bits (b : Nat) (ws : List Word) (fits : b+ws.length ≤ u) :
    (((mark u (build b) ws).1.map Prod.snd).map List.length).sum =
      ws.length * indexWidth u := by
  induction ws generalizing b with
  | nil => simp [mark]
  | cons w ws ih =>
    rw [List.length_cons] at fits
    rw [mark,List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have h := ih (b+1) (by omega)
    rw [build] at h
    rw [h,field_eq (⟨b,by omega⟩ : Fin u),putIndex_length]
    simp [Nat.add_comm]

/-- At the exclusive limit the counter may grow. No field is emitted
for that endpoint, including when u is a power of two. -/
theorem finish (b : Nat) (ws : List Word) (endAt : b+ws.length = u) :
    let c := (mark u (build b) ws).2
    number c.digits = u ∧ c.visits + ones c.digits = 2*u := by
  simp only [final_counter,endAt,value_build,visits_exact,and_self]

end ATL.Encoding.Listed.Forward.Tags
