module

public import LeanPlayground.E17.Sparse

/-!
# Binary orientation codes for zero-error separable distillation

A hash label chooses the orientation of every output row. Distinct rows
collide exactly when their nonzero difference is missed. A design first
draws a code, then samples edges with the orientations held fixed.
-/
@[expose] public noncomputable section
namespace E17

structure BinaryHash (k : ℕ) (T : Type) (Δ : Out k → Out k → Option T) (p : ℝ) where
  I : Type
  [fin : Fintype I]
  w : I → ℝ
  bit : I → Out k → Bool
  miss : I → T → Bool
  nonneg : ∀ l, 0 ≤ w l
  mass : ∑ l, w l = 1
  link : ∀ l i j t, Δ i j = some t → (bit l i = bit l j ↔ miss l t = true)
  prob : ∀ t, (∑ l, if miss l t then w l else 0) = 1-p

attribute [instance] BinaryHash.fin

structure Design (k : ℕ) (T : Type) (Δ : Out k → Out k → Option T)
    {H : Type} [DecidableEq H] (R : Bi H) (c r q : ℝ) where
  I : Type
  [fin : Fintype I]
  w : I → ℝ
  miss : I → T → Bool
  S : I → Sampler (Out k) R c 1
  nonneg : ∀ l, 0 ≤ w l
  mass : ∑ l, w l = 1
  prob : ∀ t, (∑ l, if miss l t then w l else 0) = q
  zero : ∀ l i j t, Δ i j = some t → miss l t = false → ∀ a : (S l).I,
    R ((S l).x a i, (S l).y a j) ((S l).x a i, (S l).y a j) = 0
  diff : ∀ i j, i ≠ j → ∀ u v, (∑ l, w l * ∑ a : (S l).I,
    if (S l).x a i = u ∧ (S l).y a j = v then (S l).w a else 0) ≤ r

attribute [instance] Design.fin

end E17
