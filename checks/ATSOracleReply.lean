import ATL.Complexity.ATSOracleReply

namespace ATL.Complexity.ATSOracleTape.ReplyTests
open Encoding ATSDialogue

/- Ask the true empty conjunction (one zero bit), followed by an
empty malformed word on the positive branch. On a hypothetical
negative reply halt immediately. -/
private def T : Table 5 0 where
  start := 0
  answer q := if q.val < 3 then none else some (q.val == 3)
  instruction q x :=
    if q.val == 0 then .ordinary ⟨1,x,.stay⟩ (some false)
    else if q.val == 1 then .ask 4 2 else .ask 3 4
private def supplied (a b : Bool) : Fin 8 → Bool :=
  fun i => if i.val == 0 then a else b
private def packet (a b : Bool) (r : Fin 8) :=
  ATSSequential.input [] (supplied a b) r [false,true,true,false]
private def prev (s : Nat) (u : Word) :=
  (decode s u).map fun h => (h.word,h.index.val,List.ofFn h.answers,h.cert)

#guard prev 0 (ATSSequential.input [] (fun _ : Fin 1 => true) 0 []) ==
  some ([],0,[false],[])
#guard prev 1 (ATSSequential.input [false] (fun i : Fin 3 => i.val != 0) 2 [true]) ==
  some ([false],2,[false,true,false],[true])
#guard prev 3 [] == none
#guard !verify T 2 []
#guard verify T 2 (packet false false 0)
#guard verify T 2 (packet true true 0)
#guard !verify T 2 (packet true true 1)
#guard !verify T 2 (packet true false 1)
#guard !verify T 2 (packet false true 1)
#guard verify T 2 (packet true false 2)
#guard verify T 2 (packet true false 7)
#guard !verify T 2 (packet true true 7)
#guard !verify T 2 (packet false false 7)
#guard observe T ATSSAT.solve [] 4 == some true

example : Checks (controller T (clock 2)) ATSSAT.solve (language T 2) 3 2 :=
  checks T 2 _ ATSSAT.solve_iff

example (w : Word) (v : Fin ((w.length+2)^3) → Bool) (r : Fin ((w.length+2)^3)) :
    respond (controller T (clock 2)) ATSSAT.solve (cursor T (clock 2) w v r.val) = true ↔
      ∃ z : Word, z.length = (w.length+2)^2 ∧ verify T 2 (ATSSequential.input w v r z) = true :=
  checks T 2 _ ATSSAT.solve_iff w v r

end ATL.Complexity.ATSOracleTape.ReplyTests
