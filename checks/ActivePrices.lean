import ATL.Complexity.ModelCheckingDense

/-! Scale one dimension at a time. Compare an indexed atom with the
dense first halt, then exercise the price meter on all constructors. -/
open ATL ATL.Complexity IndexedCost IndexedMeter

private def prices : Prices
  | .read => 4
  | .write => 6
  | .multiply => 2
  | _ => 0

def main : IO Unit := do
  let junk := fun i : Nat => i+19
  let old : PrefixImage.Image := ⟨7,junk,junk,fun _ => junk⟩
  let t : MenuBanks.Table := fun _ => ⟨99,junk,junk⟩
  let mut count := 0
  for (k,p) in [(1,1),(32,1),(1,32),(128,1),(1,128)] do
    let d : SharedTable.Dense k 1 (p+1) :=
      ⟨#v[Vector.replicate k ⟨1,by decide⟩],#v[Vector.replicate (p+1) true],#v[#[0]]⟩
    let raw : TreeDriver.Data k 1 (p+1) := ⟨d,⟨junk,junk⟩,junk,junk,junk⟩
    let some c := MenuCache.build d t | throw (IO.userError "menus")
    let .done _ bank := WordPath.execute (LabelPack.machine d.labels)
        (LabelConvert.cost 1 (p+1)) (.load 0 0 junk) | throw (IO.userError "labels")
    let a : InputFormula k (p+1) := .atom ⟨p,Nat.lt_succ_self _⟩
    let m := Vector.replicate k false
    for f in [a,.neg a,.disj a a,.next m a,.always m a,.until m (.neg a) a] do
      let l := f.decode.nodeCount
      let some image := TreeCompile.run old f (PrefixCompile.bound k l)
        | throw (IO.userError "tree")
      let data : ActiveSchedule.Input k 1 (p+1) := ⟨d.targets,c,bank,image,raw.endpoints⟩
      let g := ActiveMachine.machine data junk
      let s := ActiveMachine.start (k := k) (q := 1) junk junk
      let n := MenuMeter.ticks g (477*l+1) s
      let actual := cost prices g indexed n s
      let h := LabelBoot.machine raw (.dense t) old f
      let z := LabelBoot.State.converting (k := k) (p := p+1) (.load (q := 1) 0 0 junk)
      let r := PrefixBuildTrace.strategic (Encoding.Instructions.code f)
      let total := DenseBound.budget k 1 (p+1) 1 l r
      let j := MenuMeter.ticks h (total+1) z
      unless j ≤ total && n ≤ 477*l && cost (fun _ => 0) g indexed n s == n+2 &&
          n+2 ≤ actual && actual ≤ 7*n+2 && cost prices h dense j z ≤ 7*j+2 do
        throw (IO.userError "price")
      if f == a then
        IO.println s!"k={k} p={p+1} indexed={n} dense={j} weighted={actual}"
      count := count+1
  IO.println s!"queries={count}"
