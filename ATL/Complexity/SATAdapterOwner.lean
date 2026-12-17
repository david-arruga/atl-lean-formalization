import ATL.Complexity.SATAdapterRanks

/-! Copy owner bits in player order. The first marked constructor
after the field stops the loop without contributing a bit. -/
namespace ATL.Complexity.SATAdapterOwner
open Encoding SATAdapterTracks SATAdapterTape SATSlotCoverage SATRegisterAddress
open DecisionLink DecisionSeq DecisionCycle TypeElimination.Voting

def put (y : Bool) := visit .firstEnd (owner (SATAdapterMask.append y))
def copy := PaintLink.choose put (row SATRegisterBit.machine.2)
def step := follow (row SATPlayerBoundary.more.2) (follow copy (row SATPlayerCursor.step))
def cycle := loop (stop SATAdapterTape.width true) step
def machine := follow (row SATPlayerCursor.start) (follow cycle (row SATRegisterWrite.release))
def price (n : Nat) := 2*SATRegisterBit.clock n+8*n+44
def cost (n : Nat) := (n+1)*price n+6*n+34

variable (x : FormulaInput) (a b : SATCanvas.Ink) (s : Tape 1) (r z : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "T" => SATRegisterEqual.input x a b
local notation "L" => fun w => layout s w r z

variable {i : Nat} {j : Index x} {g : Bool}
theorem emit (h : Address x j i g) (k : Fin x.players) (w : Word) (len : w.length = k.val) :
    ∃ t ≤ SATRegisterBit.clock B+4*B+23,
      Call copy i (board (L w) (T k.val)) t true i
        (board (L (w ++ [(ownerOf x.tree j)[k.val]])) (T k.val)) := by
  obtain ⟨_,ht,p⟩ := SATRegisterOwner.call x a b h k
  have v := SATAdapterTracks.mask s w r z (SATAdapterMask.add w (ownerOf x.tree j)[k.val])
  obtain ⟨_,hu,q⟩ := around x a b (k := .firstEnd) (SATRegisterPins.target (some k.val))
    rfl i h.inside v
  have := SATPlayerBoundary.end_lt x h
  exact ⟨_,by omega,PaintLink.call put (source _ p) q⟩

theorem run (h : Address x j i g) (n k : Nat) (eq : k+n = x.players) :
    let w := (ownerOf x.tree j).toList
    ∃ t ≤ (n+1)*price B, Call cycle i (board (L (w.take k)) (T k)) t true i
      (board (L w) (T x.players)) := by
  have cap := SATPlayerBoundary.end_lt x h
  let w := (ownerOf x.tree j).toList
  have len : w.length = x.players := by simp [w]
  induction n generalizing k with
  | zero =>
    rw [Nat.add_zero] at eq
    subst k
    obtain ⟨_,ht,p⟩ := SATPlayerBoundary.call x a b h x.players (Nat.le_refl _)
    rw [decide_eq_false (Nat.lt_irrefl _)] at p
    dsimp only
    rw [List.take_of_length_le (by simp : (ownerOf x.tree j).toList.length ≤ x.players)]
    exact ⟨_,by unfold price; omega,done (stopped _ _ true)
      (fail (follow copy (row SATPlayerCursor.step)) (source _ p))⟩
  | succ n ih =>
    have lt : k < x.players := by omega
    obtain ⟨_,ht,p⟩ := SATPlayerBoundary.call x a b h k (by omega)
    rw [decide_eq_true lt] at p
    obtain ⟨_,hu,q⟩ := emit x a b s r z h ⟨k,lt⟩ (w.take k)
      (by simp [len,Nat.min_eq_left (Nat.le_of_lt lt)])
    have e : w.take k ++ [(ownerOf x.tree j)[k]] = w.take (k+1) := by
      rw [List.take_succ_eq_append_getElem (by omega : k < w.length)]
      simp [w]
    rw [e] at q
    obtain ⟨_,hv,v⟩ := SATPlayerCursor.next x a b i k h.inside (by omega)
    obtain ⟨_,hd,d⟩ := ih (k+1) (by omega)
    rw [Nat.succ_mul (n+1)]
    exact ⟨_,by unfold price at hd ⊢; omega,again (stopped _ _ true)
      (pass (source _ p) (pass q (source _ v))) d⟩

theorem call (h : Address x j i g) :
    let u := SATRegisterTape.tape x a b SATPins.empty
    ∃ t ≤ cost B, Call machine i (board (L []) u) t true i
      (board (L (ownerOf x.tree j).toList) u) := by
  have cap := SATPlayerBoundary.end_lt x h
  obtain ⟨_,ht,p⟩ := SATPlayerCursor.begin_call x a b i h.inside
  obtain ⟨_,hu,q⟩ := run x a b s r z h x.players 0 (by omega)
  obtain ⟨_,hv,d⟩ := SATRegisterWrite.clear x a b i x.players (by omega) (by omega)
  have := Nat.le_trans hu (Nat.mul_le_mul_right _ (by omega : x.players+1 ≤ B+1))
  exact ⟨_,by unfold cost; omega,pass (source _ p) (pass q (source _ d))⟩

end ATL.Complexity.SATAdapterOwner
