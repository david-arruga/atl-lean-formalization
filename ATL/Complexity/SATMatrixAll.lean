import ATL.Complexity.SATMatrixCursor

/-! A universal loop over actual slot indices. Only the selected
register changes. The other register and the working rows are parameters. -/
namespace ATL.Complexity.SATMatrixAll
open Encoding SATCanvas SATMatrixTape SATMatrixLogic SATRegisterAddress SATMatrixCursor
open SATSlotCoverage DecisionLink DecisionSeq TypeElimination.Voting

def cycle (sign : Bool) (M : Test) := DecisionCycle.loop (implies (present sign) M).2
  (follow (present sign).2 (index sign inc))
def machine (sign : Bool) (M : Test) : Test := ⟨_,follow (index sign SATRegisterCursor.reset)
  (BooleanLink.machine (fun y _ => y) (cycle sign M) (index sign SATRegisterCursor.remove))⟩
def price (n c : Nat) := 2*SATMatrixCursor.price n+c+3*n+20
def clock (n c : Nat) := 2*n+23+(n+1)*price n c

variable (x : FormulaInput) (a b : Ink) (sign : Bool) (other v : SATMatrixTape.Row)
  (M : Test) (f : Index x → Bool) (C : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "S" => state x a b sign other v

def Visits := ∀ j : Index x, Runs M (-3) (S j.val) (f j) C

theorem run (h : Visits x a b sign other v M f C)
    (us : List (Fin m)) (k : Nat) (tail : (List.finRange m).drop k = us)
    (len : k+us.length = m) :
    ∃ t ≤ (us.length+1)*price B C, ∃ r ≤ m, Call (cycle sign M) (-3) (S k) t (us.all f) (-3) (S r) := by
  induction us generalizing k with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst k
    have d := test x a b sign other v m
    rw [decide_eq_false (Nat.lt_irrefl _)] at d
    obtain ⟨_,ht,p⟩ := SATMatrixLogic.guard (N := M) (u := C) (c := true) d (by simp)
    obtain ⟨_,hu,q⟩ := d
    refine ⟨_,?_,_,Nat.le_refl _,DecisionCycle.done p (fail (index sign inc) q)⟩
    simp only [List.length_nil,Nat.zero_add,Nat.one_mul]; unfold price; omega
  | cons u us ih =>
    rw [List.length_cons] at len
    have first : (List.finRange m)[k]? = some u := by rw [← List.head?_drop,tail]; rfl
    have eq : u.val = k := by
      obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp first
      rw [← e]; simp
    have rest := congrArg List.tail tail
    rw [List.tail_drop,List.tail_cons] at rest
    have d := test x a b sign other v k
    rw [decide_eq_true (by omega : k < m)] at d
    have visit := h u
    rw [eq] at visit
    obtain ⟨_,ht,p⟩ := SATMatrixLogic.guard d (fun _ => visit)
    rw [Bool.not_true,Bool.false_or] at p
    rw [List.length_cons,Nat.succ_mul,List.all_cons]
    cases e : f u <;> rw [e] at p
    · exact ⟨_,by unfold price; omega,k,by omega,DecisionCycle.reject _ p⟩
    · obtain ⟨_,hu,q⟩ := d
      obtain ⟨_,hv,r⟩ := advance x a b sign other v k (by omega)
      obtain ⟨_,hw,l,hl,z⟩ := ih (k+1) rest (by omega)
      rw [Bool.true_and]
      exact ⟨_,by unfold price at hw ⊢; omega,l,hl,DecisionCycle.again p (pass q r) z⟩

theorem call (h : Visits x a b sign other v M f C) :
    Runs (machine sign M) (-3) (base x a b sign other v)
      ((List.finRange m).all f) (clock B C) := by
  have p := SATMatrixCursor.start x a b sign other v
  have cap := capacity x
  obtain ⟨_,hu,k,hk,q⟩ := run x a b sign other v M f C h (List.finRange m) 0 rfl (by simp)
  obtain ⟨_,hv,r⟩ := release x a b sign other v k hk
  rw [List.length_finRange] at hu
  have := Nat.le_trans hu (Nat.mul_le_mul_right _ (by omega : m+1 ≤ B+1))
  exact ⟨_,by unfold clock; omega,pass p (BooleanLink.call (fun y _ => y) q r)⟩

end ATL.Complexity.SATMatrixAll
