import ATL.Complexity.RowOrder

/-! Write a single mark immediately before invoking the verified
row reader. Both reading and countdown removal preserve all marks. -/
namespace ATL.Complexity.StampRow
open Encoding Block DecisionLink DecisionSeq RowTrack RowBank

abbrev extend {n : Nat} (M : Machine n 9) := lift (AlphabetLift.extend 12 M)
def image (m : Marks) (s : Tape 9) := tape m (AlphabetLift.up 12 s)

theorem call {n : Nat} {M : Machine n 9} {i j : Int} {t : Nat} {s v : Tape 9} {b : Bool}
    (m : Marks) (p : Call M i s t b j v) :
    Call (extend M) i (image m s) t b j (image m v) :=
  RowTrack.call m (AlphabetLift.call 12 p)

abbrev reader := follow mark (extend RowIteration.row)
abbrev pop := extend BankPop.machine
abbrev machine := DecisionCycle.loop reader pop
def cost (n : Nat) := RowIteration.stepCost n + 1

variable (k p q : Positive)

theorem one (g : Word) (r : GameRow k.val p.val q.val) (w : Word) (j : Nat) (m : Marks)
    (room : j+1 ≤ (FieldGap.headers k p q ++ g ++ (r.bits ++ w)).length) :
    let a := FieldGap.headers k p q ++ g
    let s := a ++ (r.bits ++ w)
    let z := set m a.length
    ∃ t, t+1+BankPop.ticks j (a.length+r.bits.length)+1 ≤ cost s.length ∧
      Call reader a.length (image m (supplied (j+1) s)) t true (a.length+r.bits.length : Nat)
        (image z (supplied (j+1) s)) ∧
      Call pop (a.length+r.bits.length : Nat) (image z (supplied (j+1) s))
        (BankPop.ticks j (a.length+r.bits.length)) (decide (0 < j))
        (a.length+r.bits.length : Nat) (image z (supplied j s)) := by
  let a := FieldGap.headers k p q ++ g
  let s := a ++ (r.bits ++ w)
  let z := set m a.length
  obtain ⟨t,l,i,v,h,post⟩ := RowIteration.one k p q g _ j room
  have e : RowScan.row k.val p.val q.val (r.bits ++ w) = some w :=
    (RowScan.exact_row ..).mpr ⟨r,rfl⟩
  obtain ⟨len,rfl⟩ := post _ e
  rw [e] at h
  change i+w.length = s.length at len
  have size : s.length = a.length+r.bits.length+w.length := by simp [s,Nat.add_assoc]
  rw [show i = ((a.length+r.bits.length : Nat) : Int) by omega] at h
  have y := pass (RowTrack.write m _ a.length) (call z h)
  have f := call z (BankPop.pop j (a ++ r.bits) w)
  rw [List.append_assoc a r.bits w,List.length_append (as := a) (bs := r.bits)] at f
  refine ⟨_,?_,y,f⟩
  change j+1 ≤ s.length at room
  change t ≤ 40*(s.length+5)^4*(s.length+2) at l
  change 1+t+1+BankPop.ticks j (a.length+r.bits.length)+1 ≤ cost s.length
  unfold cost RowIteration.stepCost BankPop.ticks
  omega

end ATL.Complexity.StampRow
