import IndependentEndpointAudit
import Lean.Util.FoldConsts

/-! Inspect bodies AND types in the transitive kernel declaration dependency graph.
Imports alone are not proof dependencies. -/
open Lean Elab Command

partial def auditVisit (env : Environment) (name : Name) : StateM NameSet Unit := do
  if (← get).contains name then return
  modify (·.insert name)
  if let some info := env.find? name then
    for dep in info.type.getUsedConstants do auditVisit env dep
    if let some value := info.value? (allowOpaque := true) then
      for dep in value.getUsedConstants do auditVisit env dep

run_cmd do
  let env ← getEnv
  let roots := #[``NearyPCP4.EffectiveParameters.source_iff_indexed,
    ``NearyPCP4.EffectiveComputability.encoded_solvable_not_computable,
    ``NearyPCP4.EffectiveComputability.solvable_not_computable,
    ``NearyPCP4.IndependentEndpointAudit.distinct_nonempty_not_computable]
  let forbidden := #[``Pcp5Lean.EndToEnd.source_halts_iff_indexed_pcp,
    ``Pcp5Lean.EndToEnd.source_halts_iff_pcp5,
    ``Pcp5Lean.PCP5Problem.solvable_pairs_iff,
    ``Pcp5Lean.PCP5Problem.source_halts_iff_solvable,
    ``Pcp5Lean.PCP5Problem.encoded_solvable_not_computable,
    ``Pcp5Lean.PCP5Problem.solvable_not_computable]
  for root in roots do
    let (_, seen) := (auditVisit env root).run {}
    for bad in forbidden do
      if seen.contains bad then throwError "{root} depends on forbidden PCP endpoint {bad}"
    logInfo m!"{root}: checked {seen.toArray.size} reachable constants; forbidden PCP endpoints absent"

#print axioms NearyPCP4.EffectiveParameters.source_iff_indexed
#print axioms NearyPCP4.EffectiveComputability.fixed_pairs_primrec
#print axioms NearyPCP4.EffectiveComputability.encoded_solvable_not_computable
#print axioms NearyPCP4.EffectiveComputability.solvable_not_computable
#print axioms NearyPCP4.IndependentEndpointAudit.distinct_nonempty_not_computable
