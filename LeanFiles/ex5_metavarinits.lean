import Lean

open Lean Lean.Expr Lean.Meta

#eval show MetaM Unit from do
  -- Create two fresh metavariables of type Nat.
  let mvar1 ← mkFreshExprMVar (Expr.const ``Nat []) (userName := `mvar1)
  let mvar2 ← mkFreshExprMVar (Expr.const ``Nat []) (userName := `mvar2)
  -- Create a fresh metavariable of type Nat → Nat.
  -- The mkArrow function creates a function type.
  let mvar3 ← mkFreshExprMVar (← mkArrow (.const ``Nat []) (.const ``Nat []))
    (userName := `mvar3)

  -- Define a helper function that prints each metavariable.
  let printMVars : MetaM Unit := do
    let var1 ← instantiateMVars mvar1
    let var2 ← instantiateMVars mvar2
    let var3 ← instantiateMVars mvar3
    IO.println s!"  meta1: {← ppExpr var1}"
    IO.println s!"  meta2: {← ppExpr var2}"
    IO.println s!"  meta3: {← ppExpr var3}"

  IO.println "Initially, all metavariables are unassigned:"
  printMVars

  -- Assign mvar1
  mvar1.mvarId!.assign (.app mvar3 mvar2)
  IO.println "After assigning mvar1:"
  printMVars

  -- Assign mvar2
  mvar2.mvarId!.assign (.const ``Nat.zero [])
  IO.println "After assigning mvar2:"
  printMVars

  -- Assign mvar3
  mvar3.mvarId!.assign (.const ``Nat.succ [])
  IO.println "After assigning mvar3:"
  printMVars

/-
info: Initially, all metavariables are unassigned:
  meta1: ?mvar1
  meta2: ?mvar2
  meta3: ?mvar3
After assigning mvar1:
  meta1: ?mvar3 ?mvar2
  meta2: ?mvar2
  meta3: ?mvar3
After assigning mvar2:
  meta1: ?mvar3 Nat.zero
  meta2: Nat.zero
  meta3: ?mvar3
After assigning mvar3:
  meta1: Nat.zero.succ
  meta2: Nat.zero
  meta3: Nat.succ
-/
