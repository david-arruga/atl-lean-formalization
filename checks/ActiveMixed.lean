import ATL.Complexity.ModelCheckingDense

/-! Compare both entry contracts, enforce projection and a one-tick
short timeout on the indexed machine, and check mixed signatures. -/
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
  let t : MenuBanks.Table := fun i => ⟨37+i,dirty.keys,dirty.values⟩
  let some cache := MenuCache.build d t | throw (IO.userError "setup")
  let old : PrefixImage.Image := ⟨100,dirty.keys,dirty.values,fun _ => dirty.keys⟩
  let raw : TreeDriver.Data k q p := ⟨d,dirty,dirty.keys,dirty.values,dirty.keys⟩
  let .done _ bank := WordPath.execute (LabelPack.machine d.labels)
      (LabelConvert.cost q p) (.load 0 0 dirty.values) | throw (IO.userError "conversion")
  let some image := TreeCompile.run old f (PrefixCompile.bound k f.decode.nodeCount)
    | throw (IO.userError "compiler")
  let data : ActiveSchedule.Input k q p := ⟨d.targets,cache,bank,image,dirty⟩
  let A := ActiveMachine.machine data dirty.keys
  let z := ActiveMachine.start (k := k) (q := q) dirty.keys dirty.values
  let n := MenuMeter.ticks A (477*m*code.size+1) z
  let run := ActiveMachine.run data dirty.keys dirty.keys dirty.values
  unless n ≤ 477*m*code.size && (run (n-1)).isNone do throw (IO.userError "halt")
  let some r := run n | throw (IO.userError "query")
  let denseTime := 4*f.payloadBits (indexWidth p)+2+4*(q*k)+485*m*code.size
  let clock := denseTime+q*(5*p+3)+2
  let some w := LabelBoot.run raw (.dense t) old f dirty.values clock
    | throw (IO.userError "dense timeout")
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
