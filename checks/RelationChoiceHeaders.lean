import ATL.Encoding.RelationChoiceHeaders
namespace ATL.Checks.RelationChoiceHeaders
open Encoding.Listed.Relation.ChoiceGraph Preamble

-- Both coefficients vary. Check the two headers, the predecessor and the
-- exact number of bits before the first label independently of the table.
#guard (atoms 1 0).eval 0 == 5199
#guard (verticesAt 1 0 15).eval 0 == 15675
#guard (verticesAt 1 0 14).eval 1 == 83318
#guard cut 1 0 0 == 20892
#guard cut 1 0 1 == 109287
#guard (List.range 5).all fun n => (List.range 4).all fun a => (List.range 10).all fun h =>
  (atoms n a).eval h == Complexity.ClaimGame.entryCount n a h + 1 &&
  (verticesAt n a 15).eval h == vertexCount n a h &&
  (verticesAt n a 14).eval h + 1 == vertexCount n a h

end ATL.Checks.RelationChoiceHeaders
