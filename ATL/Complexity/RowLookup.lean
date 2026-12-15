import ATL.Complexity.AtomSite

/-! Address selection by a physical counter, on the indexed tape
with the last zero of the atom tag temporarily fenced. -/
namespace ATL.Complexity.RowLookup
open Encoding LabelAddress ProgramIndex RegionTape DecisionLink AtomSite LabelShuttle

variable (x : GameInput) (j : Nat) (a : Fin x.atoms.val) (i : Fin x.states.val)

def first := (header x ++ earlier x i).length
def fixed := write (result x) ((j : Int)+2) AtomRegister.fence
def time := LabelLookup.ticks (first x i) ((j : Int)+2) (indexWidth x.atoms.val) a.val

theorem before (h : Here x j a) : address x i a < j := by
  have ge := ((OpPositions.ordered (data x).length (Instructions.code x.formula)).2 j h.1).1
  exact Nat.lt_of_lt_of_le (value x i a).1 ge

theorem freeData (r : Int) (l : -3 < r) (u : r < (encodeGame x).length) :
    free (result x r) := by
  obtain ⟨m,b,e⟩ := ReturnMark.valid x r l u
  rw [e,free]; cases m <;> cases b <;> decide

theorem labels (h : Here x j a) (ys : Strip) (r : Int) (l : first x i ≤ r)
    (u : r ≤ (first x i : Int)+a.val) :
    ∃ b, store (fixed x j) ys r = .input b := by
  have lt : first x i+a.val < j := before x j a i h
  let z : Fin x.atoms.val := ⟨(r-first x i).toNat,by omega⟩
  have e : (address x i z : Int) = r := by
    change ((first x i+z.val : Nat) : Int) = r
    unfold z; dsimp; omega
  have p := (source x i z).2
  rw [e] at p
  rw [keep _ _ _ (by omega),fixed,RegionTape.write,if_neg (by omega)]
  exact ⟨_,p⟩

theorem seek (h : Here x j a) (ys : Strip) :
    Call LabelControl.machine (first x i) (store (fixed x j) ys)
      (time x j a i) true (address x i a) (store (fixed x j) ys) := by
  have lt : first x i+a.val < j := before x j a i h
  have cap := (span x j a h).1
  rw [time,← size a,show (address x i a : Int) = (first x i : Int)+a.val from
    Int.natCast_add ..]
  apply LabelLookup.call _ _ _ _ _ (number a) (by omega) _ _ _ (labels x j a i h ys)
  · intro r l
    rw [keep _ _ _ (by omega),fixed,RegionTape.write,if_neg (by omega)]
    exact digitAt x j a h r l
  · intro r l u
    rw [keep _ _ _ (by omega),fixed,RegionTape.write,if_neg (by omega)]
    exact freeData x r (by omega) (by omega)
  · rw [keep _ _ _ (by omega),fixed,RegionTape.write,if_pos rfl]
  · rw [keep _ _ _ (by omega),fixed,RegionTape.write,if_neg (by omega)]
    exact endAt x j a h

theorem bound (h : Here x j a) :
    let n := (encodeGame x).length
    time x j a i ≤ (n+1)*(4*n+7)+(2*n+2) := by
  have lt : first x i+a.val < j := before x j a i h
  have cap := (span x j a h).1
  have e := LabelLookup.exactCost (first x i) ((j : Int)+2) (indexWidth x.atoms.val)
    a.val (by omega)
  dsimp only
  unfold time
  apply Nat.le_trans (Nat.le_add_right _ (a.val*(a.val+1)))
  rw [e]
  apply Nat.add_le_add _ (by omega)
  exact Nat.mul_le_mul (by omega) (by unfold LabelCycle.time; omega)

end ATL.Complexity.RowLookup
