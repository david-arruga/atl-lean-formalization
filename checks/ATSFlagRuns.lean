import ATL.Complexity.ATSFlagRuns

namespace ATL.Complexity.ATSFlagScan.Tests
open Encoding ATSStack ATSPrintIndex

private def scan (xs : List Row) (t : Nat := 1024) : Option Word :=
  let y := program.run (bits xs) t
  if program.answer y.control == some true &&
    y.stacks .src == [] && y.stacks .ordinal == [] && y.stacks .temp == [] then
    some (y.stacks .out).reverse
  else none

private def emptyRow : Row := ⟨[],[]⟩
private def labels : Row := ⟨[true,false],[]⟩
private def emptyMenus : Row := ⟨[],[[],[]]⟩
private def emptyActions : Row := ⟨[false],[[[],[]],[]]⟩
private def first : Row := ⟨[],[[[true]]]⟩
private def skipped : Row := ⟨[],[[[false,false,true]]]⟩
private def mixed : Row := ⟨[false,true],[[[true,false,true],[],[false]],[],[[true,true]]]⟩

#guard bits [] == [false]
#guard bits [emptyRow] == [true,false,false,false]
#guard scan [] 1 == none
#guard scan [] 2 == some [false]
#guard scan [emptyRow] 5 == none
#guard scan [emptyRow] 6 == some [false,false,true,false]
#guard scan [labels] == some (false :: (Flat.label true ++ Flat.label false ++ Flat.sep ++ [false]))
#guard scan [emptyMenus] == some (false :: (Flat.sep ++ Flat.sep ++ Flat.sep ++ [false]))
#guard scan [emptyActions] == some (render [emptyActions])
#guard scan [first] == some (false :: (Flat.sep ++ Flat.lastAddress ++
  Flat.lastAction ++ Flat.sep ++ [false]))
#guard scan [skipped] == some (false :: (Flat.sep ++ unary 32 ++ Flat.lastAddress ++
  Flat.lastAction ++ Flat.sep ++ [false]))
#guard scan [mixed] 10 == none
#guard scan [mixed] == some (render [mixed])
#guard scan [mixed,emptyRow,emptyMenus,skipped,first,emptyActions,labels] ==
  some (render [mixed,emptyRow,emptyMenus,skipped,first,emptyActions,labels])

example (rows : List Row) :
    ∃ t ≤ 1000*((bits rows).length+1)^2, program.observe (bits rows) t = some true ∧
      (program.run (bits rows) t).stacks .out = (render rows).reverse := by
  obtain ⟨t,l,e⟩ := installed rows
  rw [Program.runFrom_initial] at e
  exact ⟨t,l,by rw [Program.observe,e]; rfl,by rw [e]; rfl⟩

example (rows : List Row) (s r : Word) :
    program.Path ⟨.init,ATSPrintVisit.stacks (bits rows ++ s) r⟩
      (1+100*(bits rows).length^2)
      ⟨.done,ATSPrintVisit.stacks s ((render rows).reverse ++ r)⟩ :=
  writeTable rows s r

end ATL.Complexity.ATSFlagScan.Tests
