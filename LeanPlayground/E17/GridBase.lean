module

public import LeanPlayground.E17.GridMask
public import LeanPlayground.E17.Sparse

/-! # Column weights and binary local refinements on the two-qutrit grid -/
@[expose] public noncomputable section
namespace E17.Grid
open Matrix

def weights {J : Type} [Fintype J] (A : Matrix J (word 3 2) ℂ) : W :=
  fun x => ((Aᴴ * A) (x.1,x.2,()) (x.1,x.2,())).re

def Null (p q : W) : Prop :=
  ∀ x y, p x ≠ 0 → q y ≠ 0 → x.1 = y.1 ∨ x.2 = y.2

def Pair (p q : W) : Prop :=
  ∃ x x' y y' : G, x ≠ x' ∧ y ≠ y' ∧
    (∀ z, p z ≠ 0 ↔ z = x ∨ z = x') ∧ (∀ z, q z ≠ 0 ↔ z = y ∨ z = y') ∧
    x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧
    ((x.1 = x'.1 ∧ y.1 = y'.1) ∨ (x.1 = y'.1 ∧ y.1 = x'.1)) ∧
    ((x.2 = x'.2 ∧ y.2 = y'.2) ∨ (x.2 = y'.2 ∧ y.2 = x'.2)) ∧
    p x * q y = p x' * q y'

inductive Plan : W → W → Prop where
  | leaf {p q : W} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : Null p q ∨ Pair p q) : Plan p q
  | left {p r q : W} (h : Plan p q) (g : Plan r q) : Plan (p+r) q
  | right {p q r : W} (h : Plan p q) (g : Plan p r) : Plan p (q+r)

theorem Plan.nonneg {p q : W} (h : Plan p q) : 0 ≤ p ∧ 0 ≤ q := by
  induction h with
  | leaf hp hq _ => exact ⟨hp,hq⟩
  | left _ _ ih ig => exact ⟨add_nonneg ih.1 ig.1, ih.2⟩
  | right _ _ ih ig => exact ⟨ih.1, add_nonneg ih.2 ig.2⟩

end E17.Grid
