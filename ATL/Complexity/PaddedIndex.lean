import ATL.Complexity.RootSuccessors

/-! A leading one delimits a fixed-width binary field on the work tape. -/
namespace ATL.Complexity.PaddedIndex
open Transducer Adjacent BinaryCounter RegisterMove Encoding ClaimGame ClaimGame.Stream

variable {Q : Nat}

def marked (v : Fin Q) := 2^indexWidth Q + v.val

theorem marked_bounds (v : Fin Q) :
    2^indexWidth Q ≤ marked v ∧ marked v < 2^(indexWidth Q+1) := by
  have fit := indexWidth_fits Q
  unfold marked
  rw [Nat.pow_succ]
  omega

theorem extra_digit (v : Fin Q) {d : Nat} (fit : Q < 2^d) :
    marked v < 2^(d+1) := by
  have pos : 0 < d := by
    have := v.isLt
    cases d with
    | zero => simp at fit; omega
    | succ => omega
  have le := (indexWidth_le_iff Q d).mpr ⟨pos,Nat.le_of_lt fit⟩
  exact Nat.lt_of_lt_of_le (marked_bounds v).2 (Nat.pow_le_pow_right (by decide) (by omega))

/-- The extra coefficient supplies at least one bit even on empty input. -/
theorem capacity (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let H := deadline k w.length
      ceiling n a H < 2^widthAt c w ∧
      (∀ v : StateId n a H, marked v < 2^widthAt (c+1) w) ∧
      widthAt (c+1) w ≤ (3*(c+1))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := measured_capacity n a k
  refine ⟨c,fun w => ?_⟩
  have cap : ceiling n a (deadline k w.length) < 2^widthAt c w := (all w.length).1
  refine ⟨cap,fun v => ?_,?_⟩
  · have fit : stateCount n a (deadline k w.length) < 2^widthAt c w := by
      unfold ceiling at cap
      omega
    apply Nat.lt_of_lt_of_le (extra_digit v fit)
    apply Nat.pow_le_pow_right (by decide)
    unfold widthAt
    rw [Nat.succ_mul]
    omega
  · have pos : 1 ≤ (w.length+2).log2 := Nat.le_of_not_gt fun h => by
      have := (Nat.log2_lt (by omega : w.length+2 ≠ 0)).mp h
      omega
    have := LengthRegister.width_bound w.length
    unfold widthAt
    rw [Nat.mul_comm 3,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

theorem index_value (v : Fin Q) : value (putIndex v []).reverse = v.val := by
  have aux (d x : Nat) (z : Word) (fit : x < 2^d) :
      value (emitBits (fun l b => b::l) d x z) = x + 2^d * value z := by
    induction d generalizing x z with
    | zero =>
      simp at fit
      simp [emitBits,fit]
    | succ d ih =>
      rw [Nat.pow_succ] at fit ⊢
      rw [emitBits]
      split
      · rw [ih _ _ (by omega),value]
        simp only [Bool.toNat_false,Nat.zero_add,Nat.mul_assoc]
      · rw [ih _ _ (by omega),value]
        simp only [Bool.toNat_true,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
        omega
  have h := aux (indexWidth Q) v.val [] (Nat.lt_of_lt_of_le v.isLt (indexWidth_fits Q))
  rw [emitIndex_eq (fun l b => b::l) v []] at h
  simpa [value] using h

def digitsFor (v : Fin Q) (padding : Nat) :=
  (putIndex v []).reverse ++ true :: List.replicate padding false

theorem representation (v : Fin Q) (padding : Nat) :
    (digitsFor v padding).length = indexWidth Q + 1 + padding ∧
      value (digitsFor v padding) = marked v := by
  have pad (xs : Word) : value (xs ++ List.replicate padding false) = value xs := by
    induction xs with
    | nil => exact Transfer.zeros _
    | cons b xs ih => simp only [List.cons_append,value,ih]
  constructor
  · simp [digitsFor,putIndex_length]; omega
  · unfold digitsFor marked
    rw [← List.singleton_append,← List.append_assoc,pad,LengthRegister.high_one,
      index_value,List.length_reverse,putIndex_length]
    simp [Nat.add_comm]

theorem stored_form (v : Fin Q) (xs : Word) (eq : value xs = marked v) :
    ∃ padding, xs = digitsFor v padding := by
  have lt := fits xs
  rw [eq] at lt
  have le : indexWidth Q < xs.length := Nat.lt_of_not_ge fun h =>
    (Nat.not_le_of_lt lt) (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) (marked_bounds v).1)
  obtain ⟨len,val⟩ := representation v (xs.length - (indexWidth Q+1))
  exact ⟨_,PreservingAdd.unique_bits (by rw [len]; omega) (eq.trans val.symm)⟩

/-- Skip the high one, then copy every lower digit. -/
def rule : DigitScan.Rule := fun seen b => if seen then some b else none

abbrev scan := DigitScan.scan rule

theorem skip_padding (padding : Nat) :
    DigitScan.result rule (List.replicate padding false) = [] := by
  induction padding with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,DigitScan.result,ih]
    simp [value,Transfer.zeros]

theorem copy_digits (xs : Word) (padding : Nat) :
    DigitScan.result rule (xs ++ true :: List.replicate padding false) = xs.reverse := by
  induction xs with
  | nil =>
    rw [List.nil_append,DigitScan.result,skip_padding]
    simp [value,Transfer.zeros,DigitScan.phase,rule]
  | cons b xs ih =>
    have pos (l : Word) : value (l ++ true :: List.replicate padding false) ≠ 0 := by
      induction l with
      | nil => simp [value]
      | cons x l h => rw [List.cons_append,value]; omega
    rw [List.cons_append,DigitScan.result,ih,if_neg (by simpa only [List.cons_append] using pos (b::xs)),
      DigitScan.phase,if_neg (pos xs)]
    simp [rule]

theorem result_eq (v : Fin Q) {xs : Word} (eq : value xs = marked v) :
    DigitScan.result rule xs = putIndex v [] := by
  obtain ⟨padding,rfl⟩ := stored_form v xs eq
  rw [digitsFor,copy_digits,List.reverse_reverse]

/-- Consume a prepared register immediately to the left of home. -/
theorem append_index {n p b : Nat} {M : Transducer n 1} {w xs : Word} {t : Tape}
    (v : Fin Q) (first : M.FirstHalt w b) (head : (M.run w b).head = p+xs.length+2)
    (loaded : (M.run w b).tape = layout p xs t) (eq : value xs = marked v) :
    let N := M.chain scan
    ∃ d, N.FirstHalt w d ∧ (N.run w d).input = (M.run w b).input ∧
      (N.run w d).head = (M.run w b).head ∧
      (N.run w d).tape = layout p (DigitScan.zeros xs) t ∧
      N.output w d = M.output w b ++ putIndex v [] ∧ N.space w d = M.space w b := by
  have res := DigitScan.chain_scan rule first head loaded
  rw [result_eq v eq] at res
  exact res

/-- Slot 3 was zero before loading. Clearing it restores that entire tape. -/
theorem from_scratch_slot {n c k b : Nat} {M : Transducer n 1} {w xs : Word} {t : Tape}
    (v : Fin Q) (first : M.FirstHalt w b) (head : (M.run w b).head = offset c 4 w)
    (ready : ClaimInit.Ready c k w t 0 0)
    (len : xs.length = widthAt c w)
    (loaded : (M.run w b).tape = layout (offset c 3 w) xs t) (eq : value xs = marked v) :
    let N := M.chain scan
    ∃ d, N.FirstHalt w d ∧ (N.run w d).input = (M.run w b).input ∧
      (N.run w d).head = offset c 4 w ∧ (N.run w d).tape = t ∧
      ClaimInit.Ready c k w (N.run w d).tape 0 0 ∧
      N.output w d = M.output w b ++ putIndex v [] ∧ N.space w d = M.space w b := by
  obtain ⟨d,h,cursor,home,tape,out,space⟩ :=
    append_index v first (head.trans (by rw [len]; exact stride c 3 w)) loaded eq
  rw [DigitScan.zeros,len] at tape
  have same := tape.trans ready.counters.scratch
  exact ⟨d,h,cursor,home.trans head,same,same.symm ▸ ready,out,space⟩

end ATL.Complexity.PaddedIndex
