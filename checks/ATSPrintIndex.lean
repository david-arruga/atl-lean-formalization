import ATL.Complexity.ATSPrintIndexTargets
import ATL.Complexity.ATSPrintIndexRaw

namespace ATL.Complexity.ATSPrintIndex.Tests
open Encoding Frame

private def result (s i tail : Word) :=
  let v := program.runFrom (cfg .start s i 0 0 0 0 tail) (14*s.length+1)
  (program.answer v.control,v.stacks .output)

private def showIndex (n i : Nat) (tail : Word := []) :=
  result (unary n) (unary i) tail

#guard showIndex 0 0 == (some false,[])
#guard showIndex 1 0 == (some true,[false])
#guard showIndex 1 1 [true] == (some false,[true])
#guard showIndex 2 1 == (some true,[true])
#guard showIndex 3 1 == (some true,[false,true])
#guard showIndex 4 3 == (some true,[true,true])
#guard showIndex 5 4 == (some true,[true,false,false])
#guard showIndex 5 5 == (some false,[])
#guard showIndex 8 1 == (some true,[false,false,true])
#guard showIndex 9 1 == (some true,[false,false,false,true])
#guard showIndex 10 5 [true,false] == (some true,[false,true,false,true,true,false])
#guard showIndex 10 20 [false] == (some false,[false])
#guard result [false] [] [true] == (some false,[true])
#guard result [true,false] [] [true] == (some false,[true])
#guard result [true,true] [false] [] == (some false,[])
#guard result [true,true,true] [true,false] [] == (some false,[])

private def prop {N : Nat} (xs : List (Fin N)) (t : Word) :=
  let w := proposalInput xs
  let v := proposals.runFrom ⟨proposals.start, ports.up.load (ports.base (saved N)) w t⟩
    (proposalTime N xs.length)
  (proposals.answer v.control, v.stacks ports.up.src == w, v.stacks ports.up.dst)

private def rows {N : Nat} (xs : List (List (Fin N))) (t : Word) :=
  let w := menuInput xs
  let v := menus.runFrom
    ⟨menus.start,ports.up.up.load (ports.up.base (ports.base (saved N))) w t⟩ 400
  (menus.answer v.control, v.stacks ports.up.up.src == w, v.stacks ports.up.up.dst)

#guard prop (N := 0) [] [true] == (some true,true,[false,true])
#guard prop (N := 1) [0,0] [] == (some true,true,[true,true,false,false,false])
#guard prop (N := 3) [2,0,2] [true] ==
  (some true,true,[true,true,true,false,true,false,false,false,true,false,true])
#guard rows (N := 2) [] [] == (some true,true,[false])
#guard rows (N := 2) [[],[]] [] == (some true,true,[true,true,false,false,false])
#guard rows (N := 2) [[1],[],[0,1]] [true] ==
  (some true,true,[true,true,true,false,true,false,true,false,true,true,false,false,true,true])

example {N : Nat} (i : Fin N) (t : Word) :
    program.Path (ready .start N i.val t) (14*N) (ready (.done true) N i.val (putIndex i t)) :=
  path i t

example {N : Nat} (xs : List (Fin N)) (t : Word) :
    let b := ports.base (saved N)
    let w := proposalInput xs
    let x := (⟨proposals.start,ports.up.load b w t⟩ : ATSStack.State _ _ Bool)
    ∃ j ≤ proposalTime N xs.length, proposals.answer (proposals.runFrom x j).control = some true ∧
      (proposals.runFrom x j).stacks = ports.up.load b w
        ((Listed.Field.dest N).list.bits xs ++ t) ∧
      ∀ s < j, proposals.answer (proposals.runFrom x s).control = none :=
  (proposal xs).first t

end ATL.Complexity.ATSPrintIndex.Tests
