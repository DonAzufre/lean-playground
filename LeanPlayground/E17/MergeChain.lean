module

public import LeanPlayground.E17.MergeImplication

/-!
# Lower bounds obtained by iterating the compression formula

Chains start with one ebit in dimension two. Each step can round the net
yield down, as in rational certificates. This inductive predicate records
the numerical argument separately from its operational interpretation.
-/

@[expose] public noncomputable section
namespace E17.Estimate

inductive Derives : ℕ → ℝ → Prop where
  | base : Derives 2 1
  | step {d k : ℕ} {r u v : ℝ} (prev : Derives k u) (hk : 2 ≤ k) (hd : k < d)
      (hr : 0 < r) (hr' : r < ((d:ℝ)-2)/(d-1))
      (hv : v ≤ keepProb d k r * u - mergeCost d r) : Derives d v

theorem Derives.sound {d : ℕ} {v : ℝ} (p : Derives d v) (h : Transition) : v ≤ D d := by
  induction p with
  | base => exact distill_two.ge
  | @step d k r u v _ hk hd hr hr' hv ih =>
    exact hv.trans ((sub_le_sub (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) le_rfl).trans
      (h d k hk hd r hr hr'))

end E17.Estimate
