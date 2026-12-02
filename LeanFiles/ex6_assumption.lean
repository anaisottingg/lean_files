import Lean

open Lean Lean.Expr Lean.Meta Lean.Elab.Tactic

def myAssumption (mvarId : MVarId) : MetaM Bool := do
  -- Check that mvarId is not already assigned.
  mvarId.checkNotAssigned `myAssumption
  -- Use the local context of mvarId.
  mvarId.withContext do
    -- The target is the type of mvarId.
    let target ← mvarId.getType
    -- For each hypothesis in the local context:
    for ldecl in ← getLCtx do
      -- If the hypothesis is an implementation detail, skip it.
      if ldecl.isImplementationDetail then
        continue
      -- If the type of the hypothesis is definitionally equal to the target type:
      if ← isDefEq ldecl.type target then
        -- Use the local hypothesis to prove the goal.
        mvarId.assign ldecl.toExpr
        -- Stop and return true.
        return true
    -- If we have not found any suitable local hypothesis, return false.
    return false

elab "my_assumption" : tactic => do
  let goal ← getMainGoal
  if ← myAssumption goal then
    replaceMainGoal []   -- goal is closed
  else
    throwError "my_assumption failed"

-- It finds `h : p` and closes the goal `p`
example (p q : Prop) (hp : p) (_hq : q) : p := by
  my_assumption
