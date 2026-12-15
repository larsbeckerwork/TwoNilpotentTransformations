module

import Solution
import Lean.Util.CollectAxioms
meta import Lean.Util.CollectAxioms

/-!
# Axiom check

Inspect the axiom dependencies recorded by Lean for every exported
declaration of the library and the four comparison theorems. Private
lemmas used by any of these declarations contribute transitively.
-/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Nilpotent).isPrefixOf mod || mod == `Solution then
      modules := modules + 1
      for decl in data.constants do
        declarations := declarations + 1
        for ax in ← collectAxioms decl.name do
          unless allowed.contains ax do
            throwError "{mod} declaration {decl.name} depends on {ax}"
  if declarations == 0 then throwError "No project declarations found"
  logInfo m!"Checked {declarations} exported declarations in {modules} modules."
#print axioms NilpotentActions.discrete_jump_bound
#print axioms NilpotentActions.discrete_convergence
#print axioms NilpotentActions.continuous_jump_bound
#print axioms NilpotentActions.continuous_convergence
#print axioms NilpotentActions.GradedModel.testingSeries
