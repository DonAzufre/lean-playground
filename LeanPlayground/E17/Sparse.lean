module

public import LeanPlayground.E17.Separable

/-!
# Product Kraus operators with at most one nonzero entry in each row

This restricted class permits joint choices of the local operators. A
complete family need not come from a tree of local measurements.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped Kronecker

def pick {O H : Type} [DecidableEq H] (x : O → H) (a : O → ℂ) : Matrix O H ℂ :=
  Matrix.of fun i j => if x i = j then a i else 0

def RowSparse {O H : Type} [DecidableEq H] (A : Matrix O H ℂ) : Prop :=
  ∃ (x : O → H) (a : O → ℂ), A = pick x a

def volume (d n : ℕ) : ℝ := ((d:ℝ) * (d-1))^n

def sparseBlock (d n k : ℕ) (δ : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A B : I → Matrix (Out k) (word d n) ℂ),
    ProductTP A B ∧ (∀ i, RowSparse (A i)) ∧ (∀ i, RowSparse (B i)) ∧
    testClose (∑ i, act (A i) (B i) (copies d n)) (bellProj (Out k)) δ

/-- A distribution of pairs of local lists. Equal indices select a common
coherent component. Distinct indices have small joint point probabilities. -/
structure Sampler {H : Type} [DecidableEq H] (O : Type) (R : Bi H) (c r : ℝ) where
  I : Type
  [fin : Fintype I]
  w : I → ℝ
  x : I → O → H
  y : I → O → H
  a : I → O → ℂ
  nonneg : ∀ l, 0 ≤ w l
  mass : ∑ l, w l = 1
  unit : ∀ l i, star (a l i) * a l i = 1
  entry : ∀ l i j, a l i * R (x l i, y l i) (x l j, y l j) * star (a l j) = (c:ℂ)
  same : ∀ i u v, (∑ l, if x l i = u ∧ y l i = v then w l else 0) ≤ c
  diff : ∀ i j, i ≠ j → ∀ u v, (∑ l, if x l i = u ∧ y l j = v then w l else 0) ≤ r

attribute [instance] Sampler.fin

end E17
