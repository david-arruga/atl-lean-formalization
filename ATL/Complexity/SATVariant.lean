import ATL.Complexity.SATEntryTest

/-! Legal variants at a persistent pin. A temporal constructor has
prefix 10 and a negation has tag 001. Both tests read only the source. -/
namespace ATL.Complexity.SATVariant
open Encoding SATPins SATTracks SATRoute DecisionLink DecisionSeq SATSite SATVirtual SATWindow SATIntervals

def invert (A : Program) : Program :=
  ⟨_,BooleanLink.machine (fun b _ => !b) A.2 (DecisionSeq.stop width true)⟩

def ready (z : Key) : Kind → Program
  | .plain => ⟨_,DecisionSeq.stop width true⟩
  | .negative => invert (seq (origin z) (SATLiteral.literal notTag))
  | .step | .negStep => seq (origin z) (SATLiteral.literal [true,false])

variable {x : FormulaInput} {p : Pins}
local notation "B" => List.length (encodeFormula x)

theorem flip {A : Program} {b : Bool} {c : Nat} (h : Tests x p A b c) :
    Tests x p (invert A) (!b) c := by
  intro i hi
  obtain ⟨t,le,l,hl,path⟩ := h i hi
  exact ⟨_,by omega,l,hl,BooleanLink.call (fun b _ => !b) path (stopped _ _ true)⟩

theorem prefixTest {i : Nat} {z : Key} (a : p z = some i) (m : Mark x i)
    (w : Word) (len : w.length ≤ 3) :
    Tests x p (seq (origin z) (SATLiteral.literal w))
      ((source x i).take w.length == w) (2*B+10) := by
  obtain ⟨f,u⟩ := atMark m
  have low := u.bounds.1
  have hi := u.bounds.2
  have le : w.length ≤ SATIntervals.stop x.players x.atoms (encodeFormula x) i - i := by
    change w.length ≤ SATLocate.endpoint x i - i
    omega
  rw [source,slice,List.take_take,Nat.min_eq_left le]
  intro j hj
  obtain ⟨_,ht,path⟩ := (start a m).2 empty j hj
  obtain ⟨_,hv,l,hl,v⟩ := SATLiteral.check x p w i (by omega)
  exact ⟨_,by omega,l,hl,pass path v⟩

theorem legal {i : Nat} {z : Key} (a : p z = some i) (m : Mark x i) (k : Kind) :
    Tests x p (ready z k) (decide (k ∈ kinds (source x i))) (2*B+10) := by
  obtain ⟨f,u⟩ := atMark m
  have n := flip (prefixTest a m notTag (by decide))
  have g := prefixTest a m [true,false] (by decide)
  rw [u.word] at n g ⊢
  have ok : Tests x p ⟨_,DecisionSeq.stop width true⟩ true (2*B+10) :=
    fun j hj => ⟨0,Nat.zero_le _,j,hj,stopped _ _ true⟩
  cases k <;> cases f <;> first | exact ok | exact n | exact g

end ATL.Complexity.SATVariant
