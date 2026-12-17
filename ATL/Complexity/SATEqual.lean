import ATL.Complexity.SATPair

/-! Synchronous comparison of two half-open intervals on one tape.
Neither ordering nor disjointness of the intervals is required. -/
namespace ATL.Complexity.SATEqual
open Encoding SATPins SATPair DecisionLink

def part (w : Word) (i a : Nat) := (w.drop i).take (a-i)

theorem cons (w : Word) {i a : Nat} (h : i < a) (le : a ≤ w.length) :
    part w i a = w[i]'(by omega) :: part w (i+1) a := by
  unfold part
  rw [List.drop_eq_getElem_cons (by omega : i < w.length),
    show a-i = a-(i+1)+1 by omega,List.take_succ_cons]

theorem head (w : Word) {i a : Nat} (hi : i ≤ a) (ha : a ≤ w.length) :
    sample w i a = (part w i a).head? := by
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · simp [part,sample,observe]
  rw [cons w lt ha,sample,observe,List.getElem?_eq_getElem (by omega : i < w.length)]
  simp [show a ≠ i by omega]

abbrev machine := DecisionCycle.loop checker advance
def price (n : Nat) := 4*n+25

theorem loop (x : FormulaInput) (a b : Nat)
    (ha : a ≤ (encodeFormula x).length) (hb : b ≤ (encodeFormula x).length)
    (i j : Nat) (hi : i ≤ a) (hj : j ≤ b) :
    let w := encodeFormula x
    let s := SATIndex.result x
    ∃ t ≤ (a-i+1)*price w.length, ∃ l ≤ a, ∃ r ≤ b,
      Call machine i (store (pair i j a b) s) t
        (part w i a == part w j b) r (store (pair l r a b) s) := by
  let w := encodeFormula x
  let s := SATIndex.result x
  change a ≤ w.length at ha
  change b ≤ w.length at hb
  change ∃ t ≤ (a-i+1)*price w.length, ∃ l ≤ a, ∃ r ≤ b,
    Call machine i (store (pair i j a b) s) t (part w i a == part w j b) r (store (pair l r a b) s)
  generalize hn : a-i = n
  induction n generalizing i j with
  | zero | succ n ih =>
    have c := SATPair.compare x i j a b (Nat.le_trans hi ha)
    change Call checker i (store (pair i j a b) s) _ (sample w i a == sample w j b)
      j (store (pair i j a b) s) at c
    rw [head w hi ha,head w hj hb] at c
    by_cases same : (part w i a).head? = (part w j b).head?
    case neg =>
      rw [show ((part w i a).head? == (part w j b).head?) = false by simp [same]] at c
      have ne : part w i a ≠ part w j b := fun e => same (congrArg List.head? e)
      have done := DecisionCycle.reject advance c
      rw [← show (part w i a == part w j b) = false by simp [ne]] at done
      refine ⟨_,?_,i,hi,j,hj,done⟩
      rw [Nat.succ_mul]
      unfold price
      omega
    rw [same,beq_self_eq_true] at c
    rcases Nat.eq_or_lt_of_le hj with rfl | lt
    · have nil : part w i a = [] := by
        have h : (part w i a).head? = none := by simpa [part] using same
        simpa using h
      have done := DecisionCycle.done c (finish x i j a)
      have e : (part w i a == part w j j) = true := by rw [nil]; simp [part]
      change Call machine i _ _ true _ _ at done
      rw [e]
      refine ⟨_,?_,i,hi,j,Nat.le_refl _,done⟩
      rw [Nat.succ_mul]
      unfold price
      omega
    · have li : i < a := by
        apply Nat.lt_of_le_of_ne hi
        rintro rfl
        rw [cons w lt hb] at same
        simp [part] at same
      rw [cons w li ha,cons w lt hb] at same
      have eq := Option.some.inj same
      first
      | omega
      | obtain ⟨t,le,l,hl,r,hr,tail⟩ := ih (i+1) (j+1) li lt (by omega)
        have u := SATPair.step x i j a b lt hb
        have run := DecisionCycle.again c u tail
        rw [cons w li ha,cons w lt hb,List.cons_beq_cons,eq,beq_self_eq_true,Bool.true_and]
        refine ⟨_,?_,l,hl,r,hr,run⟩
        rw [Nat.succ_mul _ (price w.length)]
        unfold price at le ⊢
        omega

end ATL.Complexity.SATEqual
