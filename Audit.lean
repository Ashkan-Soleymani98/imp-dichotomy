import ImpDichotomy

/-!
Logical-dependency audit for the checked milestones. Run with `lake env lean Audit.lean`.
Standard Lean axioms may occur. An unproved theorem from the paper must not appear
as an extra axiom, and `sorryAx` must not occur in any result below.
-/

set_option maxHeartbeats 0

-- Fail the audit if any dependency falls outside Lean's standard classical axioms.
run_cmd do
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  -- Keep Lean's dependency traversal cache across roots. All already found
  -- axioms stay in `state.axioms`, so sharing visits cannot hide a dependency.
  let mut state : Lean.CollectAxioms.State := {}
  for (name, _) in env.constants.toList do
    if (`ImpDichotomy).isPrefixOf name then
      let (_, next) := ((Lean.CollectAxioms.collect name).run env).run state
      let unexpected := next.axioms.filter (fun ax => !permitted.contains ax)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {name}: {unexpected}"
      state := next
      checked := checked + 1
  Lean.logInfo m!"Axiom audit passed for all {checked} project declarations."
