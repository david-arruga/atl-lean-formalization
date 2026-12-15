import Lean
import ATL.Examples.InfiniteBranching
import ATL.Examples.SafetyWitnesses
import ATL.Examples.PlayerSupport

import ATL
import ATL.Examples.Countdown
import ATL.Examples.Switch
import ATL.Examples.MatchingBits
import ATL.Examples.Release
import ATL.Examples.MergedOutcomes
import ATL.Examples.Railway

/-! Diagnostic only. Walk the union of dependencies from checked constants,
without using the imported axiom summaries. This complements per-theorem
queries and kernel replay. It does not replace either of them. -/
open Lean in
run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let mut todo : List Name := []
  for (n, _) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    if (`ATL).isPrefixOf env.header.moduleNames[i.toNat]! then
      todo := n :: todo
  let roots := todo.length
  if roots == 0 then throwError "empty ATL environment"
  let mut seen : NameSet := {}
  let mut assumptions : NameSet := {}
  let mut count := 0
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    count := count+1
    let some ci := kernel.find? n | throwError "missing checked declaration {n}"
    todo := ci.type.getUsedConstants.toList ++ todo
    if let some body := ci.value? true then
      todo := body.getUsedConstants.toList ++ todo
    match ci with
    | .axiomInfo _ => assumptions := assumptions.insert n
    | .inductInfo v => todo := v.all ++ v.ctors ++ todo
    | .recInfo v =>
      todo := v.all ++ todo
      for rule in v.rules do
        todo := rule.ctor :: rule.rhs.getUsedConstants.toList ++ todo
    | _ => pure ()
  IO.println s!"roots={roots}, visited={count}, axioms={assumptions.toList}"
  for n in assumptions do
    unless [`propext,`Classical.choice,`Quot.sound].contains n do
      throwError "unexpected axiom {n}"
