import ATL.Complexity.ATSClauseClock

namespace ATL.Complexity.ATSClauses.Binary.Tests
open Encoding

private def x : Word := [true,false,true]
private def y : Word := [false,true,false,true]
private def taut := three (x,true) (x,false) (x,true)
private def yes : Form := [taut,three (y,false) (x,true) (x,true)]
private def no : Form := [three (x,true) (x,true) (x,true),three (x,false) (x,false) (x,false)]
private def zero : Form := [three ([],true) ([],true) ([],true),
  three ([false],false) ([false],false) ([false],false)]
private def answer (w : Word) : Option Bool := do
  let s ← Listed.Wire.decode (translate w).out
  let b ← s.compile
  return modelCheck b

#guard (same x y).out == false
#guard (same x x).cost == 14
#guard (same x (x ++ [false])).out == false
#guard (seek x [y,x,x]).out == 1
#guard (seek x [[],y]).out == 2
#guard (seek [] [y,x,[]]).out == 2
#guard (seek (List.replicate 4096 true) [x,[],y]).cost ≤ 6*cells [x,[],y]+2
#guard (seek (List.replicate 2000 true) [List.replicate 2000 true]).cost == 8005
#guard (parse []).out.isNone
#guard (parse [true]).out.isNone
#guard (parse [false,true]).out.isNone
#guard (parse (printForm yes ++ [false])).out.isNone
#guard (parse (printForm yes).dropLast).out.isNone
#guard (parse (printForm no)).out.map names == some (names no)
#guard (parse (printForm zero)).out.map names == some (names zero)
#guard answer [] == some false
#guard answer [false] == some true
#guard answer (printForm [taut]) == some true
#guard answer (printForm [three ([],true) ([],false) ([],true)]) == some true
#guard answer (printForm no) == some false
#guard answer (printForm yes) == some true
#guard answer (printForm zero) == some true
#guard (translate (printForm yes)).cost ≤ 65565*((printForm yes).length+4)^3
#guard (translate (printForm no)).cost ≤ 65565*((printForm no).length+4)^3

example : ¬ Sat no := by
  rintro ⟨v,h⟩
  have a := h (three (x,true) (x,true) (x,true)) (.head _)
  have b := h (three (x,false) (x,false) (x,false)) (.tail _ (.head _))
  simp [three] at a b
  simp [a] at b

example : Sat zero := by
  refine ⟨List.isEmpty,?_⟩
  intro c e
  simp only [zero,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl | rfl <;> exact ⟨0,rfl⟩

end ATL.Complexity.ATSClauses.Binary.Tests
