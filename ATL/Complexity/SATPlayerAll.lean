import ATL.Complexity.SATPlayerCursor

/-! A restoring universal player test. The loop checks the field
boundary before every visit and again before advancing the cursor. -/
namespace ATL.Complexity.SATPlayerAll
open Encoding SATCanvas SATRegisterAddress SATRegisterEqual SATSlotCoverage SATPlayerBoundary
open SATSlotLogic DecisionLink DecisionSeq

def cycle (M : Test) := DecisionCycle.loop (implies more M).2
  (follow more.2 SATPlayerCursor.step)
def machine (M : Test) : Test := ⟨_,follow SATPlayerCursor.start
  (BooleanLink.machine (fun y _ => y) (cycle M) SATRegisterWrite.release)⟩
def price (n c : Nat) := 2*SATRegisterBit.clock n+c+4*n+21
def clock (n c : Nat) := 6*n+34+(n+1)*price n c

variable (x : FormulaInput) (a b : Ink) (i : Nat) (M : Test) (f : Fin x.players → Bool) (C : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "T" => input x a b

def Visits := ∀ u : Fin x.players, Runs M i (T u.val) (f u) C

variable {j : Index x} {g : Bool}
theorem run (addr : Address x j i g) (h : Visits x a b i M f C)
    (us : List (Fin x.players)) (k : Nat) (tail : (List.finRange x.players).drop k = us)
    (len : k+us.length = x.players) :
    ∃ t ≤ (us.length+1)*price B C, ∃ r ≤ x.players, Call (cycle M) i (T k) t (us.all f) i (T r) := by
  have cap := end_lt x addr
  induction us generalizing k with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst k
    have d := SATPlayerBoundary.call x a b addr x.players (Nat.le_refl _)
    rw [decide_eq_false (Nat.lt_irrefl _)] at d
    obtain ⟨_,ht,p⟩ := SATSlotLogic.guard (N := M) (u := C) (c := true) d (by simp)
    obtain ⟨_,hu,q⟩ := d
    refine ⟨_,?_,_,Nat.le_refl _,DecisionCycle.done p (fail SATPlayerCursor.step q)⟩
    simp only [List.length_nil,Nat.zero_add,Nat.one_mul]; unfold price; omega
  | cons u us ih =>
    rw [List.length_cons] at len
    have first : (List.finRange x.players)[k]? = some u := by rw [← List.head?_drop,tail]; rfl
    have eq : u.val = k := by
      obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp first
      rw [← e]; simp
    have rest := congrArg List.tail tail
    rw [List.tail_drop,List.tail_cons] at rest
    have d := SATPlayerBoundary.call x a b addr k (by omega)
    rw [decide_eq_true (by omega : k < x.players)] at d
    have visit := h u
    rw [eq] at visit
    obtain ⟨_,ht,p⟩ := SATSlotLogic.guard d (fun _ => visit)
    rw [Bool.not_true,Bool.false_or] at p
    rw [List.length_cons,Nat.succ_mul,List.all_cons]
    cases e : f u <;> rw [e] at p
    · exact ⟨_,by unfold price; omega,k,by omega,DecisionCycle.reject _ p⟩
    · obtain ⟨_,hu,q⟩ := d
      obtain ⟨_,hv,r⟩ := SATPlayerCursor.next x a b i k (by omega) (by omega)
      obtain ⟨_,hw,l,hl,z⟩ := ih (k+1) rest (by omega)
      rw [Bool.true_and]
      exact ⟨_,by unfold price at hw ⊢; omega,l,hl,DecisionCycle.again p (pass q r) z⟩

theorem call (addr : Address x j i g) (h : Visits x a b i M f C) :
    Runs (machine M) i (SATRegisterTape.tape x a b SATPins.empty)
      ((List.finRange x.players).all f) (clock B C) := by
  have cap := end_lt x addr
  obtain ⟨_,ht,p⟩ := SATPlayerCursor.begin_call x a b i (by omega)
  obtain ⟨_,hu,k,hk,q⟩ := run x a b i M f C addr h (List.finRange x.players) 0 rfl (by simp)
  obtain ⟨_,hv,r⟩ := SATRegisterWrite.clear x a b i k (by omega) (by omega)
  rw [List.length_finRange] at hu
  have := Nat.le_trans hu (Nat.mul_le_mul_right _ (by omega : x.players+1 ≤ B+1))
  exact ⟨_,by unfold clock; omega,pass p (BooleanLink.call (fun y _ => y) q r)⟩

end ATL.Complexity.SATPlayerAll
