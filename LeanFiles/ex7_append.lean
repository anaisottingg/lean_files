import Lean

open Lean Lean.Expr Lean.Meta

def appendAppend (xs ys : List α) := (xs.append ys).append xs

set_option pp.all true in
set_option pp.explicit true in

/-
ugly: The .{u_1} suffixes must be given for every polymorphic constant
and the type α is passed around everywhere.
-/
#print appendAppend


-- Function application

def appendAppendRHSExpr₁ (u : Level) (α xs ys : Expr) : Expr :=
  mkAppN (.const ``List.append [u])
    #[α, mkAppN (.const ``List.append [u]) #[α, xs, ys], xs]


def appendAppendRHSExpr₂ (xs ys : Expr) : MetaM Expr := do
  mkAppM ``List.append #[← mkAppM ``List.append #[xs, ys], xs]


-- Lambda abstraction

def doubleExpr₁ : Expr :=
  .lam `x (.const ``Nat []) (mkAppN (.const ``Nat.add []) #[.bvar 0, .bvar 0])
    BinderInfo.default

set_option pp.fieldNotation false in
#eval ppExpr doubleExpr₁


def doubleExpr₂ : MetaM Expr :=
  withLocalDecl `x BinderInfo.default (.const ``Nat []) λ x => do
    let body ← mkAppM ``Nat.add #[x, x]
    mkLambdaFVars #[x] body

set_option pp.fieldNotation false in
#eval show MetaM _ from do
  ppExpr (← doubleExpr₂)
















-- mkAppOptM

@[instance_reducible]
def revOrd : Ord Nat where
  compare x y := compare y x

def ordExpr : MetaM Expr := do
  mkAppOptM ``compare #[none, Expr.const ``revOrd [], mkNatLit 0, mkNatLit 1]

/-
info: Ord.compare.{0} Nat revOrd
  (OfNat.ofNat.{0} Nat 0 (instOfNatNat 0))
  (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1))
-/
#eval format <$> ordExpr

-- λ (f : Nat → Nat), ∀ (n : Nat), f n = f (n + 1)
def somePropExpr : MetaM Expr := do
  let funcType ← mkArrow (.const ``Nat []) (.const ``Nat [])
  withLocalDecl `f BinderInfo.default funcType fun f => do
    let feqn ← withLocalDecl `n BinderInfo.default (.const ``Nat []) fun n => do
      let lhs := .app f n
      let rhs := .app f (← mkAppM ``Nat.succ #[n])
      let eqn ← mkEq lhs rhs
      mkForallFVars #[n] eqn
    mkLambdaFVars #[f] feqn

elab "someProp" : term => somePropExpr

set_option pp.fieldNotation false

#check someProp
#reduce someProp Nat.succ
