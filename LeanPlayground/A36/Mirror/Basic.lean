module

public import LeanPlayground.A36.Mirror.Factor
public import LeanPlayground.A36.ThreePrime.Fourier
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Data.ZMod.Units

/-! # Multiplicative Fourier coefficients of the reflected kernel -/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset

variable {n : ℕ} [NeZero n]

/-- Uniform average over the units of the residue ring. -/
def unitAvg (f : (ZMod n)ˣ → ℂ) : ℂ := (n.totient : ℂ)⁻¹ * ∑ a, f a

/-- Average each point over its four independent unit orbits. -/
def kernel (χ ψ : MulChar (ZMod n) ℂ) (x y z w : ZMod n) : ℂ :=
  unitAvg fun a => unitAvg fun b => unitAvg fun c => unitAvg fun d =>
    χ a.val * χ⁻¹ b.val * ψ c.val * ψ⁻¹ d.val *
      character ((a.val*x + b.val*y)*(c.val*z) + (a.val*x - b.val*y)*(d.val*w))

/-- A row estimate in which the order of the two pointwise bounds matters. -/
def Cert (n : ℕ) [NeZero n] (B : ℝ) : Prop :=
  ∃ (h : MulChar (ZMod n) ℂ → ZMod n → ℝ)
    (D : ZMod n → MulChar (ZMod n) ℂ → ZMod n → ℝ)
    (E : ZMod n → ℝ),
    (∀ χ z, 0 < h χ z) ∧
    (∀ x χ z ψ, (∑ y, ∑ w, ‖kernel χ ψ x y z w‖ * (h χ w / h χ z)) ≤ D x χ z) ∧
    (∀ x χ, ∑ z, D x χ z ≤ E x) ∧
    (∑ x, E x) ≤ (n : ℝ)^3 * B

end A36.Mirror
