import ATL.Complexity.SATQuerySweep

/-! Masked membership from a marked source. Neither a representative
nor a selected source is required. Spare pins and the head survive. -/
namespace ATL.Complexity.SATMembership
open Encoding SATPins SATTracks SATCanvas SATVirtual SATQueryTape SATQueryCell
open SATQueryLogic DecisionLink DecisionSeq SATQuerySweep

def wrap {n : Nat} (M : Machine n space) :=
  follow (lift (keep (write .left true .stay)))
    (BooleanLink.machine (fun b _ => !b) M (lift (keep (SATClear.erase .left))))

def machine (k : Kind) : Proc := ⟨_,wrap (search k).2⟩
def budget (n : Nat) := (n+1)*SATQuerySweep.price n+3*n+15

theorem bound (n : Nat) : budget n ≤ 501*(n+5)^6 := by
  have v : SATQuerySweep.price n ≤ 500*(n+5)^5 := by
    have := SATCompileRows.visit_bound n
    unfold SATPrior.cost SATVisit.price SATGroupTest.price at this
    unfold SATQuerySweep.price SATQueryCell.price
    omega
  have h : (n+1)*SATQuerySweep.price n ≤ 500*(n+5)^6 := by
    rw [Nat.pow_succ (n+5) 5,← Nat.mul_assoc,Nat.mul_comm (n+1)]
    exact Nat.mul_le_mul v (by omega)
  have low : 5*(n+5) ≤ (n+5)^6 := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6))
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold budget
  omega

variable {x : FormulaInput} {e : Entry} {p : Pins}
local notation "B" => List.length (encodeFormula x)

theorem call (a : Ink) (pos : 0 < x.players) (h : Valid x e)
    (left : p .left = none) (right : p .right = none) :
    Tests (machine e.kind) e.addr (stack x a p) (SATRowScan.found (words x a) (key x e))
      (budget B) := by
  obtain ⟨lt,le⟩ := SATLocate.bounds x e.addr h.1
  let q := update p .left (some e.addr)
  have begin := SATQueryTape.call x a (keeping empty (SATTrial.put x p .left e.addr left))
  obtain ⟨_,ht,j,hj,path⟩ := SATQuerySweep.call (p := q) a pos h rfl right
  have last := SATClear.remove x q .left j e.addr hj rfl
  rw [show update q .left none = p by
    funext k; cases k <;> first | rfl | exact left.symm] at last
  have fin := SATQueryTape.call x a (keeping empty last)
  have run := pass begin (BooleanLink.call (fun b _ => !b) path fin)
  rw [Bool.not_not] at run
  exact ⟨_,by unfold budget; omega,run⟩

def ink (x : FormulaInput) (w : Word) (a : Ink) :=
  paint (SATReadRows.output x) (-2) ((encodeFormula x).length+2) w a

theorem selected (a : Ink) (w : Word) (len : w.length = SATTableCounter.dim x) :
    words x (ink x w a) = (SATChoices.pick (TypeElimination.closure x.tree) w).map
      SATIntervals.payload := by
  rw [words,SATPacked.chosen,ink,SATCanvas.recover _ _ _ _ _
    (by rw [SATSpan.capacity]; exact len),SATChoices.transfer,SATRetain.ordered,
    SATChoices.transfer]

theorem complete (a : Ink) (w : Word) (len : w.length = SATTableCounter.dim x)
    (pos : 0 < x.players) (h : Valid x e) :
    let row := SATChoices.pick (TypeElimination.closure x.tree) w
    Tests (machine e.kind) e.addr (SATTableCounter.frame x w a)
      (decide (key x e ∈ row.map SATIntervals.payload)) (501*(B+5)^6) := by
  have v := (call (p := empty) (ink x w a) pos h rfl rfl).raise (bound B)
  rw [SATQueryTape.clean,selected a w len] at v
  have eq (r : List Word) (q : Word) : SATRowScan.found r q = decide (q ∈ r) := by
    apply Bool.eq_iff_iff.mpr
    rw [SATRowScan.member,decide_eq_true_eq]
  rw [eq] at v
  exact v

end ATL.Complexity.SATMembership
