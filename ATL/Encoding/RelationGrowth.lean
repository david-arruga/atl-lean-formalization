import ATL.Encoding.RelationTheory
import ATL.Encoding.ListedGrowth

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}


open Wire

variable (n : Nat)

def stress (m : Vector Bool (n+1)) : Instance :=
  let x := Growth.source n
  ⟨prefixOf x,m,x.states,x.start,x.rows⟩

theorem clean_growth : Sets.Reduced (Growth.source n) := by
  intro s a
  change Sets.Simple ((Growth.grid n).moves a)
  simp only [Growth.grid]
  split <;> simp [Sets.Simple] <;> decide

theorem growth_frame :
    (frame.bits (prefixOf (Growth.source n))).length = 23*n+20 := by
  have e := Growth.source_length n
  rw [Wire.encode,List.length_append] at e
  have t : (putTree (Growth.source n).formula []).length = 4 := rfl
  omega

variable (m : Vector Bool (n+1))

theorem growth_size : (pair.bits (stress n m)).length = 46*n + 37 := by
  have e : (frame.bits (prefixOf (Growth.source n))).length =
      (n+2)+(2+body (rhs (stress n m))) := by
    rw [← body_length]
    change (Field.positive.bits (Growth.source n).players ++
      (Field.positive.bits (Growth.source n).atoms ++ bodyBits (rhs (stress n m)))).length = _
    rw [List.length_append,List.length_append]
    simp [Field.positive,Block.positive,putHeader_length,Growth.source]
  rw [growth_frame] at e
  rw [length]
  change n+1+1+(1+1)+body (rhs (stress n m))+(n+1)+body (rhs (stress n m)) = _
  omega

theorem growth_reads (b : Bool) :
    probes (lhs (stress n m)) (rhs (stress n m)) (selected (stress n m)) b =
      4*directions b*(2^(n+1)*2^(n+1)) := by
  rw [probes,reads]
  change 4*directions b*((Growth.source n).target.game.transitionCount *
    (Growth.source n).target.game.transitionCount) = _
  rw [Growth.transitions]

theorem growth_yes (b : Bool) :
    test (pair.bits (stress n m)) b = some true := by
  rw [encoded,(solve_theory (lhs (stress n m)) (rhs (stress n m)) _ (Growth.valid n) (Growth.valid n))]
  cases b
  · exact fun _ _ h => h
  · exact fun _ _ => Iff.rfl

end ATL.Encoding.Listed.Relation
