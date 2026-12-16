import ATL.Complexity.LabelBootAnswer
import ATL.Complexity.TreeMeasured

/-! Compare both entry modes against the tree schedule with column access. -/
open ATL.Complexity ATL.Encoding

private def unary (n : Nat) := List.replicate n true ++ [false]
private def word (n k : Nat) := (List.range n).reverse.map k.testBit
private def atom : Word := [false,false,false,false]
private def neg (w : Word) := word 3 1 ++ w
private def either (w v : Word) := word 3 2 ++ w ++ v

private def dirty : IndexKernel.Input := ⟨fun i => 7+i,fun i => 3+i⟩

private def answer {k q p : Nat} (d : SharedTable.Dense k q p) (m : Nat)
    (f : ATL.InputFormula k p) : IO (Vector Bool q) := do
  let code := RegionRoot.code f
  let input : NextDriver.Input k q p := ⟨d,code,dirty,dirty.keys,dirty.values,dirty.keys⟩
  let t : MenuBanks.Table := fun i => ⟨37+i,dirty.keys,dirty.values⟩
  let some cache := MenuCache.build d t | throw (IO.userError "setup")
  let prior := MenuMeter.queryTime cache input
  let old : PrefixImage.Image := ⟨100,dirty.keys,dirty.values,fun _ => dirty.keys⟩
  let raw : TreeDriver.Data k q p := ⟨d,dirty,dirty.keys,dirty.values,dirty.keys⟩
  let flat : LabelTree.Data k q p :=
    ⟨LabelConvert.run d.labels dirty.values,d,dirty,dirty.keys,dirty.values,dirty.keys⟩
  let extra := 2*q*TreeCost.atoms (Instructions.code f)
  let clock := prior+11*code.size+(4*k+2)*PrefixBuildTrace.strategic (Instructions.code f)+4
  let measured := MenuMeter.ticks (LabelTree.machine flat (.prepared cache))
    (clock+extra+1) (.building (TreeCompile.initial old f))
  unless measured == clock+extra do throw (IO.userError "prepared difference")
  let some r := LabelTree.run flat (.prepared cache) old f (clock+extra)
    | throw (IO.userError "query")
  let denseTime := 4*f.payloadBits (indexWidth p)+2+4*(q*k)+485*m*code.size
  let before := MenuMeter.ticks (TreeDriver.machine raw (.dense t))
    (denseTime+1) (.building (TreeCompile.initial old f))
  let total := before+extra+q*(5*p+3)+2
  let observed := MenuMeter.ticks (LabelBoot.machine raw (.dense t) old f)
    (total+1) (.converting (.load 0 0 dirty.values))
  unless observed == total && before+extra ≤ denseTime do throw (IO.userError "dense difference")
  let some w := LabelBoot.run raw (.dense t) old f dirty.values total
    | throw (IO.userError "timeout")
  unless w q == dirty.keys q && r q == w q do throw (IO.userError "sentinel")
  for i in [:q] do
    unless r i == w i && w i ≤ 1 do throw (IO.userError "bit")
  return Vector.ofFn fun i : Fin q => w i.val == 1

def main : IO Unit := do
  -- Direct word-table input, without reconstructing a function-valued CGS.
  let forced : SharedTable.Dense 64 1 1 :=
    ⟨Vector.replicate 1 (Vector.replicate 64 ⟨1,by decide⟩),
     Vector.replicate 1 (Vector.replicate 1 true),Vector.replicate 1 #[0]⟩
  let only := DirectoryScan.compile forced
  unless only.active[0].isEmpty && DirectoryScan.decisions forced == 64 do
    throw (IO.userError "forced preparation")
  for full in [false,true] do
    let m := Vector.replicate 64 full
    let a : ATL.InputFormula 64 1 := .atom 0
    for f in [ATL.InputFormula.next m a,.always m a,.until m (.neg a) a] do
      unless (← answer forced 1 f) == Vector.replicate 1 true do
        throw (IO.userError "forced row")
  let mut count := 0
  let mut slots := 0
  let mut masks := 0
  let mut yes := 0
  for (q,menus) in [(1,[1]),(2,[2,2]),(3,[1,2,1,3]),(4,[1,1,1]),(5,[2,1,2]),(32,[1])] do
    let d := indexWidth q
    let rows := (List.range q).flatMap fun s =>
      let sizes := if q == 3 && s == 1 then [2,1,2,1] else menus
      let targets := (List.range sizes.prod).map fun i =>
        if q == 32 then min (s+1) (q-1) else if q == 2 then i%2 ^^^ (i/2) else (s+1+i/2)%q
      [s+1 == q] ++ sizes.flatMap unary ++ targets.flatMap (word d)
    let game := unary menus.length ++ unary 1 ++ unary q ++ word d 0 ++ rows
    for v in [:2^menus.length] do
      let m := (List.range menus.length).map v.testBit
      let op := fun (k : Nat) (w : Word) => word 3 k ++ m ++ w
      let reach := op 5 (neg atom ++ atom)
      let safe := op 4 (neg atom)
      let step := op 3 atom
      let empty := neg (either atom (neg atom))
      for f in [step,reach,safe,op 5 (empty ++ atom),op 4 empty,
          op 3 safe,op 4 reach,op 5 (step ++ safe),either (neg step) reach] do
        let some x := decodeGame (game ++ f) | throw (IO.userError "bad fixture")
        let u := SharedTable.dense x
        let got ← answer u x.game.transitionCount x.formula
        let ref := (RegionEval.eval x x.formula).bits
        unless got == ref && got == SparseEval.eval x x.formula && got[x.start.val] == x.check do
          throw (IO.userError s!"mismatch {q} {m} {f}")
        if q == 32 && f == reach && !(got.toList.all id) then throw (IO.userError "chain")
        count := count+1
        slots := slots+q
        yes := yes+(got.toList.filter id).length
      masks := masks+1
  IO.println s!"forced=6 masks={masks} vectors={count} bits={slots} yes={yes}"
