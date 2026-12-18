import ATL.Encoding.ListedDigitRegister

namespace ATL.Encoding.Listed.Wire.Pull.Arithmetic
open ATL.Complexity.IndexOrder

def fill : Word → Word → Word × Nat
  | [], d => (d,0)
  | b :: u, d =>
    let s := slide d b
    let r := fill u s.1
    (r.1,s.2.2+r.2)

theorem fill_cost (u d : Word) :
    (fill u d).1.length = d.length ∧ (fill u d).2 = u.length*d.length := by
  induction u generalizing d with
  | nil => simp [fill]
  | cons b u ih =>
    simp only [fill,(ih (slide d b).1).1,(ih (slide d b).1).2,
      (slide_size d b).1,(slide_size d b).2,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,Nat.add_comm ..⟩

theorem fill_value (q : Nat) (u pre d : Word)
    (len : (pre ++ u).length = indexWidth q)
    (size : d.length = indexWidth q) (rep : number d = (accumulate pre).number) :
    number (fill u d).1 = (accumulate (pre ++ u)).number := by
  induction u generalizing pre d with
  | nil => simpa [fill] using rep
  | cons b u ih =>
    have step := step_refinement q pre u d b len size rep
    have eq : pre ++ b :: u = (pre ++ [b]) ++ u := by simp
    rw [fill,eq]
    exact ih _ _ (eq ▸ len) ((slide_size ..).1.trans size) step.1

theorem zeros (n : Nat) : number (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,cons_number,ih]

def register (q : Nat) (u : Word) := fill u (List.replicate (indexWidth q) false)

theorem register_eq (q : Nat) (u : Word) (len : u.length = indexWidth q) :
    register q u = (u.reverse,indexWidth q * indexWidth q) := by
  let d := List.replicate (indexWidth q) false
  have size : d.length = indexWidth q := by simp [d]
  have e := fill_value q u [] d len size (zeros _)
  simp only [List.nil_append,representation,number] at e
  have eq := ATL.Complexity.IndexOrder.unique _ _ (by
    simp only [List.length_reverse,(fill_cost u d).1,size,len]) e
  have h := congrArg List.reverse eq
  rw [List.reverse_reverse] at h
  exact Prod.ext h (by change (fill u d).2 = _; rw [(fill_cost u d).2,len,size])

theorem pred_limit (q : Nat) (pos : 0 < q) :
    let a := prepare (indexWidth q+1) q
    (predDigits a).1 = limit q ++ [false] ∧ (predDigits a).2.1 = false ∧
      (predDigits a).2.2 ≤ indexWidth q+1 := by
  let a := prepare (indexWidth q+1) q
  have val : number a = q := prepare_value _ _ (domain_width q q (Nat.le_refl _)).2
  have len : a.length = indexWidth q+1 := prepare_size ..
  have h := pred_value a
  rw [val] at h
  have e : number (limit q ++ [false]) = q-1 := by
    simp only [number,List.reverse_append,List.reverse_singleton,List.singleton_append]
    exact limit_value q
  have hh := (h.2 pos).trans e.symm
  unfold number at hh
  have same := ATL.Complexity.IndexOrder.unique _ _ (by
    simp only [List.length_reverse,(pred_cost a).1,len,List.length_append,limit,
      prepare_size,List.length_singleton]) hh
  have no : (predDigits a).2.1 = false := by
    cases t : (predDigits a).2.1
    · rfl
    · exact (Nat.ne_of_gt pos (h.1.mp t)).elim
  exact ⟨List.reverse_inj.mp same,no,Nat.le_trans (pred_cost a).2 (Nat.le_of_eq len)⟩

def accepts (q : Nat) (u : Word) : Bool :=
  let bound := predDigits (prepare (indexWidth q+1) q)
  let d := register q u
  !bound.2.1 && (compareDigits d.1 (bound.1.take (indexWidth q)) true).1

theorem accepts_eq (q : Nat) (u : Word) (len : u.length = indexWidth q) :
    accepts q u = (readIndex q u).isSome := by
  apply Bool.eq_iff_iff.mpr
  have v := valid q u [] len
  rw [List.append_nil] at v
  rw [v]
  by_cases pos : 0 < q
  · obtain ⟨pred,no,_⟩ := pred_limit q pos
    have e : (limit q ++ [false]).take (indexWidth q) = limit q := by
      have l : (limit q).length = indexWidth q := prepare_size ..
      exact l ▸ List.take_left
    simp only [accepts,no,pred,e,register_eq q u len,Bool.not_false,Bool.true_and]
    have h := check_ok q u len
    simp only [check,representation] at h
    rw [h]; omega
  · have z : q = 0 := by omega
    subst q
    simp [accepts,show (predDigits (prepare (indexWidth 0+1) 0)).2.1 = true from rfl]

/-- Positions reserved for the explicit digit path, with a supplied binary
domain. Charge zero initialization, the register sweeps, the borrow chain,
the copied low part of the bound and the comparison. -/
def visits (q : Nat) (u : Word) : Nat :=
  let n := indexWidth q
  let d := register q u
  let p := predDigits (prepare (n+1) q)
  n + d.2 + p.2.2 + n + (compareDigits d.1 (p.1.take n) true).2

theorem visits_le (q : Nat) (u : Word) (len : u.length = indexWidth q) :
    visits q u ≤ indexWidth q * indexWidth q + 4*indexWidth q + 1 := by
  have h := (pred_cost (prepare (indexWidth q+1) q)).2
  rw [prepare_size] at h
  simp only [visits,register_eq q u len,pairs,List.length_reverse,len]
  omega

theorem covered (q B : Nat) (u : Word) (len : u.length = indexWidth q) (le : q ≤ B) :
    visits q u ≤ (observeField q u).2.reserve (indexWidth B+1) := by
  rw [full_cost q u (Nat.le_of_eq len.symm),reserve_eq]
  have hw := (domain_width q B le).1
  have hb := Nat.mul_le_mul_right (indexWidth q) hw
  have h := visits_le q u len
  have := indexWidth_pos q
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  omega

end ATL.Encoding.Listed.Wire.Pull.Arithmetic
