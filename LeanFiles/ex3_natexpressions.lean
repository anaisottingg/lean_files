import Lean

open Lean

/- Constants -/
def z' := Expr.const `Nat.zero []
#eval z'

def z := Expr.const ``Nat.zero []
#eval z

open Nat

-- unsafe
def z₁ := Expr.const `zero []
#eval z₁

-- safe
def z₂ := Expr.const ``zero []
#eval z₂

/- Function app -/

def one := Expr.app (.const ``Nat.succ []) z
#eval one

def natExpr: Nat → Expr
| 0     => z
| n + 1 => .app (.const ``Nat.succ []) (natExpr n)
#eval natExpr 2

def sumExpr : Nat → Nat → Expr
| n, m => mkAppN (.const ``Nat.add []) #[natExpr n, natExpr m]
#eval sumExpr 0 1

/- Lambda abs -/

def constZero : Expr :=
  .lam `x (.const ``Nat []) (.const ``Nat.zero []) BinderInfo.default
#eval constZero
