module

public import LeanPlayground.A36.Mirror.Assemble
public import LeanPlayground.A36.Mirror.HigherCert
public import LeanPlayground.A36.Mirror.Prime

/-! # The averaged reflection estimate

Character orthogonality and the coprime product rule give one scalar loss
per distinct prime at least eleven. The local estimate is uniform in its
exponent. All characters and transforms in the statement are unnormalized.
-/

@[expose] public section

namespace A36.Mirror

open Finset

theorem power_cert (p k : ℕ) [NeZero p] (hp : p.Prime) (hl : 11 ≤ p) (hk : 0 < k) :
    Cert (p^k) (factor p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h₁,h₂⟩ := prime_cert hl
  match k with
  | 0 => omega
  | 1 => simpa using h₁
  | k+2 =>
    simp only [pow_succ' p (k+1)]
    exact higher_cert hl ⟨k,rfl⟩ h₂

/-- Bound the unit average of the centered reflection term in the second trace. -/
theorem bound {n : ℕ} [NeZero n] (ho : Odd n) (f g : ZMod n → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖∑ u : (ZMod n)ˣ, ∑ x : ZMod n, ∑ y, ∑ z, ∑ w,
      f x * f y * g z * g w * character (u.val * ((x+y)*z + (x-y)*w))‖ ≤
      (n.totient:ℝ) * (n:ℝ)^3 * ∏ p ∈ n.primeFactors, factor p :=
  assemble power_cert ho f g hf hg

end A36.Mirror
