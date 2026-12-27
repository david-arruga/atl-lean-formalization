import ATL.Satisfiability.BlockPrimitive
import ATL.Complexity.BlockLength

/-! A local rewrite for each primitive node before the shared
one-letter printer. Even an input containing no variable is covered. -/
namespace ATL.Complexity.BlockWriter.Primitive
open Encoding ATL.Block.Paper ATSPromise ATSPromise.Syntax
open Marker (negBits orBits)
variable {k p : Nat}

def contradiction (v : Word) := negBits ++ orBits ++ v ++ negBits ++ v

open Classical in
noncomputable def token (k p : Nat) (w : Word) :=
  if tagAt false false false w then
    let v := w.take (3 + indexWidth p)
    @ite Word (Destination.decodedValue p (w.drop 3) = 0) (Classical.propDecidable _) (contradiction v) v
  else if tagAt false false true w then negBits
  else if tagAt false true false w then orBits ++ negBits
  else w.take (3+k)

theorem atom (i : Fin p) (r : Word) :
    token k p (putTree (.atom i : InputFormula k p) r) =
      putTree (leaf i : InputFormula k p) [] := by
  let v := putTree (.atom i : InputFormula k p) []
  have e : (putTree (.atom i : InputFormula k p) r).drop 3 = putIndex i r := rfl
  have t : (putTree (.atom i : InputFormula k p) r).take (3+indexWidth p) = v := by
    have eq : v.length = 3+indexWidth p := by simp [v,putTree_length,InputFormula.payloadBits]
    rw [← eq,show putTree (.atom i : InputFormula k p) r = v ++ r by
      simp only [v,← putTree_append,List.nil_append],List.take_left]
  rw [token,if_pos (by simp [tagAt,putTree]),e,ATSCell.indexValue,t,leaf]
  split
  · have a (s : Word) : putTree (.atom i : InputFormula k p) s = v ++ s := by
      simp only [v,← putTree_append,List.nil_append]
    change contradiction v = negBits ++ (orBits ++ putTree (.atom i : InputFormula k p) (negBits ++ v))
    rw [a]
    simp [contradiction,List.append_assoc]
  · rfl

theorem read (f : InputFormula k p) (r : Word) :
    (FlatSAT.windows f r).flatMap (token k p) = putTree (expand f) [] := by
  have glue (b : InputFormula k p) (s : Word) : putTree b s = putTree b [] ++ s := by
    simp only [← putTree_append,List.nil_append]
  induction f generalizing r with
  | atom a => simp [FlatSAT.windows,atom,expand]
  | neg f ih =>
    rw [FlatSAT.windows,List.flatMap_cons,ih,expand]
    simp [token,tagAt,putTree,negBits]
  | disj f h ih jh =>
    rw [FlatSAT.windows,List.flatMap_cons,List.flatMap_append,ih,jh,expand]
    change _ = orBits ++ (negBits ++ putTree (expand f) (putTree (expand h) []))
    rw [glue (expand f) (putTree (expand h) [])]
    simp [token,tagAt,putTree,List.append_assoc]
  | next c f ih | always c f ih =>
    rw [FlatSAT.windows,List.flatMap_cons,ih,expand]
    simp [token,tagAt,putTree,show 3+k=k+1+1+1 by omega,List.take_succ_cons]
  | «until» c f h ih jh =>
    rw [FlatSAT.windows,List.flatMap_cons,List.flatMap_append,ih,jh,expand]
    simp only [putTree]
    rw [glue (expand f) (putTree (expand h) [])]
    simp [token,tagAt,show 3+k=k+1+1+1 by omega,List.take_succ_cons]

end ATL.Complexity.BlockWriter.Primitive
