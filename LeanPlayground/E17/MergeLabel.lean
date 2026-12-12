module

public import LeanPlayground.E17.MergeBasic
public import LeanPlayground.E17.MergeImplication

/-!
# Public labels for the coherent subset measurement

A permutation labels the first `k` symbols in its ordering. Each subset
is represented equally often. Conditional on the symbol held by Bob, the
other endpoint is among these symbols with probability `(k-1)/(d-1)`.
-/

@[expose] public noncomputable section
namespace E17.Merge

abbrev Labels (d : ℕ) := Equiv.Perm (Fin d)

namespace Label

def count (d k : ℕ) : ℝ := (Fintype.card (Labels d) : ℝ) * k / d

def frac (d k : ℕ) : ℝ := ((k : ℝ) - 1) / ((d : ℝ) - 1)

def yes (p r : ℝ) : ℝ :=
  (Real.sqrt p * Real.sqrt (1-r) + Real.sqrt (1-p) * Real.sqrt r) / Real.sqrt p

def no (p r : ℝ) : ℝ :=
  (Real.sqrt (1-p) * Real.sqrt (1-r) - Real.sqrt p * Real.sqrt r) / Real.sqrt (1-p)

variable {d k : ℕ}

theorem count_pos (hk : 2 ≤ k) (hd : k < d) : 0 < count d k := by
  have hk' : 0 < k := by omega
  have hd' : 0 < d := by omega
  unfold count
  positivity

theorem frac_bounds (hk : 2 ≤ k) (hd : k < d) : 0 < frac d k ∧ frac d k < 1 := by
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hd' : (k : ℝ) < d := by exact_mod_cast hd
  have h : 0 < (d : ℝ) - 1 := by linarith
  exact ⟨div_pos (by linarith) h, (div_lt_one h).mpr (by linarith)⟩

end Label

open Label

def signal (d k : ℕ) (r : ℝ) (x y : Fin d) (τ : Labels d) : ℝ :=
  if (τ y).val < k then
    (if (τ x).val < k then yes (frac d k) r else no (frac d k) r) / Real.sqrt (count d k)
  else 0

theorem signal_miss (d k : ℕ) (r : ℝ) (x y : Fin d) (τ : Labels d)
    (h : ¬(τ y).val < k) : signal d k r x y τ = 0 := ite_eq_right h

theorem signal_hit {d k : ℕ} (hk : 2 ≤ k) (hd : k < d) {r : ℝ} (_hr : 0 < r)
    (_hr' : r < ((d : ℝ) - 2) / (d - 1)) :
    ∃ a : ℝ, a^2 * ((k : ℝ) * (k - 1)) =
      (Fintype.card (Labels d) : ℝ)⁻¹ * Estimate.keepProb d k r * ((d : ℝ) * (d - 1)) ∧
      ∀ x y (τ : Labels d), (τ x).val < k → (τ y).val < k → signal d k r x y τ = a := by
  refine ⟨yes (frac d k) r / Real.sqrt (count d k), ?_, ?_⟩
  · obtain ⟨hp, hp'⟩ := frac_bounds hk hd
    have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
    have hd' : (k : ℝ) < d := by exact_mod_cast hd
    have h1 : 0 < (k : ℝ) - 1 := by linarith
    have h2 : 0 < (d : ℝ) - 1 := by linarith
    have h3 : 0 < (k : ℝ) := by linarith
    have h4 : 0 < (d : ℝ) := by linarith
    have h5 : 0 < (Fintype.card (Labels d) : ℝ) := by positivity
    unfold yes
    rw [div_pow, Real.sq_sqrt (count_pos hk hd).le, div_pow, Real.sq_sqrt hp.le,
      ← Real.sqrt_mul hp.le, ← Real.sqrt_mul (sub_nonneg.mpr hp'.le)]
    change Estimate.keepProb d k r / frac d k / count d k * _ = _
    unfold frac count
    field_simp
  · intro x y τ hx hy
    simp only [signal, ite_eq_left hy, ite_eq_left hx]

end E17.Merge
