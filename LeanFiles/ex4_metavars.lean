import Lean

open Lean Lean.Expr Lean.Meta

example {α} (a : α) (f : α → α) (h : ∀ a, f a = a) : f (f a) = a := by
  apply Eq.trans -- ?m1 := @Eq.trans α (f (f a)) ?b a, ?m2 ?m3
  apply h -- ?m2 := h (f a), ?b  := f a
  apply h -- ?m3 := h a
-- @Eq.trans α (f (f a)) (f a) a (h (f a)) (h a)
