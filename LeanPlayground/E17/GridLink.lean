module

public import LeanPlayground.E17.GridBase

/-! # A single party with two live labels -/
@[expose] public noncomputable section
namespace E17.Grid

def Edge (x y : G) : Prop := x.1 ≠ y.1 ∧ x.2 ≠ y.2

def Linked (x x' y y' : G) : Prop :=
  Edge x y ∧
  ((x.1 = x'.1 ∧ y.1 = y'.1) ∨ (x.1 = y'.1 ∧ y.1 = x'.1)) ∧
  ((x.2 = x'.2 ∧ y.2 = y'.2) ∨ (x.2 = y'.2 ∧ y.2 = x'.2))

def Matched (p q : W) : Prop :=
  ∃ x x' : G, x ≠ x' ∧ (∀ z, p z ≠ 0 ↔ z = x ∨ z = x') ∧
    (∀ y, q y ≠ 0 → Edge x y → ∃ y', Linked x x' y y' ∧ p x * q y = p x' * q y') ∧
    (∀ y', q y' ≠ 0 → Edge x' y' → ∃ y, Linked x x' y y' ∧ p x * q y = p x' * q y')

end E17.Grid
