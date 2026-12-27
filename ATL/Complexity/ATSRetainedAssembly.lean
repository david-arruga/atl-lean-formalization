import ATL.Complexity.ATSRetainedSeeds
import ATL.Complexity.ATSPrintSizesRuns

/-! Derive all arithmetic fields from the two counts and the existing
rounds track. The flat table is passed through unchanged. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex ATSPrintDimensions ATSOracleTape
variable {s k j e : Nat} {m n : Word → Nat} {t : Word → Word}

theorem counters (seq : Bool)
    (h : Generates s k j (material s m n t))
    (lim : ∀ w : Word, Fits ((w.length+2)^e) (m w) (n w) (rounds s w)
      (ATSPrintSizes.size seq (n w) (rounds s w))) :
    Generates s k j (computed seq s m n t) := by
  refine Generates.pair ((arguments h).bind (e:=e*2+7)
    (ATSPrintSizes.program seq) (ATSPrintSizes.source seq) some ?_) h
  intro w
  refine ⟨ATSPrintSizes.finish seq (m w) (n w) (rounds s w),?_,rfl,rfl⟩
  have a : (ATSPrintSizes.program seq).enter (ATSPrintSizes.source seq)
      (ATSPrintSizes.values (m w) (n w) (rounds s w)) =
      ATSPrintSizes.entry seq (m w) (n w) (rounds s w) := by
    unfold Program.enter ATSPrintSizes.entry
    congr 1
    funext i
    simp only [Program.route]
    cases ATSPrintSizes.source seq i <;> rfl
  rw [a]
  exact (ATSPrintSizes.runs seq _ _ _).mono (charges (lim w)).1

abbrev Aux := ATSPrintSizes.Track ⊕ Seed ⊕ Unit

def fromSeq : Final.Field → Option (Aux ⊕ Unit)
  | .count => some (.inl (.inl .pred))
  | .depth => some (.inl (.inr (.inr ())))
  | .table => some (.inl (.inr (.inl .table)))
  | .size => some (.inl (.inl .count))
  | .start => some (.inr ())
  | .atoms => some (.inl (.inl .two))
  | .players => some (.inl (.inl .width))

def fromOne : Final.Field → Option Aux
  | .count => some (.inl .pred)
  | .depth => none
  | .table => some (.inr (.inl .table))
  | .size => some (.inl .count)
  | .start => none
  | .atoms => some (.inl .one)
  | .players => some (.inl .width)

theorem assembleSeq (h : Generates s k j (fun w => seeds (m w) (n w) (t w)))
    (lim : ∀ w : Word, Fits ((w.length+2)^e) (m w) (n w) (rounds s w)
      ((8*n w+3)*rounds s w)) :
    Generates s k j (fun w => fields true (m w) (n w) (rounds s w) (t w)) := by
  have g := counters true (withRounds h) (e:=e) lim
  have r := (g.pair (root g lim)).route fromSeq
  refine Eq.mp (congrArg (Generates s k j) ?_) r
  funext w i
  cases i <;> rfl

theorem assembleOne (h : Generates 0 k j (fun w => seeds (m w) (n w) (t w)))
    (lim : ∀ w : Word, Fits ((w.length+2)^e) (m w) (n w) 1 (8*n w+1)) :
    Generates 0 k j (fun w => fields false (m w) (n w) 1 (t w)) := by
  have r := (counters false (withRounds h) (e:=e) lim).route fromOne
  refine Eq.mp (congrArg (Generates 0 k j) ?_) r
  funext w i
  cases i <;> rfl

end ATL.Complexity.ATSRetained
