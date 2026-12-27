import Lean
import ATL.Complexity.SparseRuns
import ATL.Satisfiability.SingleGuard

/-! Inspect the checked terms behind the stated endpoints. A file
import alone is insufficient. Follow the type and body references
within ATL modules, including generated auxiliary declarations.
The independent global dependency walk and replay are still required. -/
open Lean in
run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let port := [`ATL.Complexity.Marker.Single.join_of_port,
    `ATL.Complexity.Marker.Single.sourcePort, `ATL.Complexity.StackPort.target,
    `ATL.Complexity.StackPort.output, `ATL.Complexity.StackPort.finish,
    `ATL.Complexity.StackPort.simulate, `ATL.Complexity.StackPort.step]
  let block := [`ATL.Block.equivalent, `ATL.Block.Sample.until, `ATL.Block.Sample.always,
    `ATL.Block.compose_pre, `ATL.Block.plans_pre, `ATL.Block.recover,
    `ATL.Block.inverse, `ATL.finiteSatisfiable_of_satisfies, `ATL.SingleArena.finiteMenus]
  let paid := [`ATL.Complexity.Sparse.translateTimed, `ATL.Complexity.Sparse.checkEmit,
    `ATL.Complexity.Sparse.compressEmit, `ATL.Complexity.LiteralMachine.emit]
  let checks :=
    [(`ATL.Block.finite_plans, [`ATL.Block.plans_listed, `ATL.Block.tables]),
     (`ATL.Complexity.Marker.Single.complete,
        [`ATL.Complexity.Marker.Single.complete_of_joined,
         `ATL.Complexity.Marker.Single.membership] ++ port),
     (`ATL.Complexity.Sparse.Reader.hardness,
        [`ATL.Complexity.Marker.Single.singleRun, `ATL.Complexity.SingleLiteral.singleRun,
         `ATL.Complexity.Sparse.Reader.exact, `ATL.SingleArena.finiteMenus] ++ port),
     (`ATL.Complexity.Sparse.singleComplete,
        [`ATL.Complexity.Sparse.singleUpper, `ATL.Complexity.StackPort.preimage,
         `ATL.Complexity.Sparse.policyTest, `ATL.Complexity.Sparse.singleHard] ++ port),
     (`ATL.Complexity.Sparse.Reader.reduction,
        [`ATL.Complexity.Sparse.Reader.exact, `ATL.Complexity.Sparse.selfCorrect] ++ block ++ paid)]
  for (root,required) in checks do
    let mut todo := [root]
    let mut seen : NameSet := {}
    repeat
      let n::rest := todo | break
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some i := env.getModuleIdxFor? n | continue
      unless (`ATL).isPrefixOf env.header.moduleNames[i.toNat]! do continue
      let some ci := kernel.find? n | throwError "missing checked term {n}"
      todo := ci.type.getUsedConstants.toList ++ todo
      if let some body := ci.value? true then
        todo := body.getUsedConstants.toList ++ todo
    for n in required do
      unless seen.contains n do throwError "{root} missing expected dependency {n}"
    for n in seen do
      if (root == `ATL.Complexity.Marker.Single.complete ||
          root == `ATL.Complexity.Sparse.Reader.hardness) && n == `ATL.Block.equivalent then
        throwError "the hardness route now uses the full block embedding"
      if root == `ATL.Complexity.Sparse.Reader.reduction && n == `ATL.Block.finite_plans then
        throwError "reassess the documented role of finite plan enumeration"
      if (`ATL.SingleArena.Guard).isPrefixOf n then
        throwError "guard diagnostic entered the dependency graph of {root}"
