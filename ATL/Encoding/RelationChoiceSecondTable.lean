import ATL.Encoding.RelationChoiceChallengeScan

/-! The two graphs share every row. The second frame starts at vertex
one, so the first preamble must be excluded when reusing the table. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable
open ATL.Complexity ClaimGame Vertex Rows
open ClaimGame.Stream
variable {n a H : Nat} (M : Machine n a) (B : ClaimGame.Board n a H)

def body :=
  Root.block n a H ++ (Terminal.triple n a H false ++ Terminal.triple n a H true) ++
    StateRows.block n a H ++ RootTags.block M B ++ TerminalTags.block M B false ++
    TerminalTags.block M B true ++ SeedScan.block M B ++ PositiveTags.block M B ++
    ChallengeTags.block M B

def frame :=
  [true] ++ putHeader (vertexCount n a H) [] ++ putIndex (sideGraph M B true).start []

theorem start : (sideGraph M B true).start.val = 1 := rfl

theorem same : Preamble.table (sideGraph M B true) = Preamble.table (sideGraph M B false) := by
  rw [table_eq,table_eq]
  rfl

theorem written : ChallengeTags.written M B = Preamble.bits n a H ++ body M B := by
  simp only [ChallengeTags.written,PositiveTags.written,SeedScan.written,TerminalTags.written,
    RootTags.written,StateRows.written,Terminal.written,Root.written,body,List.append_assoc]

theorem table : body M B = Preamble.table (sideGraph M B true) := by
  have eq := (ChallengeTags.split M B).symm.trans (Preamble.split M B)
  rw [written,List.append_assoc] at eq
  have rest : Preamble.rest M B =
      Preamble.table (sideGraph M B false) ++ ChallengeTags.rest M B := by
    simp only [Preamble.rest,ChallengeTags.rest,List.append_assoc]
  rw [rest] at eq
  rw [same]
  exact (List.append_inj' (List.append_inj_right eq rfl) rfl).1

theorem output_eq :
    output M B = ChallengeTags.written M B ++ (frame M B ++ body M B) := by
  rw [ChallengeTags.split,ChallengeTags.rest,frame,table]

end ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable
