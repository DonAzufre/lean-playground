module

public import LeanPlayground.A36.ThreePrime.Fourier
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# Fourier cuts of sequences

Fix one ultrafilter refining the tail filter. For a window of spatial
coordinates, sequences negligible relative to every coordinate of the
window form a complex vector subspace. Projecting along this subspace
commutes with the Fourier transform and leaves each surviving sequence
asymptotic to itself. The reciprocal pairing now counts the survivors
on both sides. The same ultrafilter works simultaneously for all windows.
-/

@[expose] public noncomputable section

namespace A36.Cubic

open Finset Filter Topology ThreePrime

private abbrev tail : Filter ℕ := (hyperfilter ℕ).toFilter

/-- If `u` is negligible relative to `v` and `w` is not, then `u` is
negligible relative to `w`. -/
private theorem relative {u v w : ℕ → ℂ}
    (hu : Tendsto (fun k => u k / v k) tail (𝓝 0))
    (hw : ¬ Tendsto (fun k => w k / v k) tail (𝓝 0)) :
    Tendsto (fun k => u k / w k) tail (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hu hw ⊢
  simp only [dist_zero_right] at hu hw ⊢
  obtain ⟨δ,hδ⟩ := not_forall.mp hw
  obtain ⟨hd,hδ⟩ := not_imp.mp hδ
  have hv := Ultrafilter.eventually_not.mpr hδ
  intro ε hε
  filter_upwards [hv, hu (ε*δ) (mul_pos hε hd)] with k hk hk'
  have hpos := hd.trans_le (le_of_not_gt hk)
  have hkv : v k ≠ 0 := by intro h; simp [h] at hpos
  rw [show u k / w k = (u k / v k) / (w k / v k) from
    (div_div_div_cancel_right₀ hkv _ _).symm, norm_div, div_lt_iff₀ hpos]
  exact hk'.trans_le (mul_le_mul_of_nonneg_left (le_of_not_gt hk) hε.le)

variable {n : ℕ} [NeZero n]

private def small (z : ℕ → ZMod n → ℂ) (S : Finset (ZMod n)) :
    Submodule ℂ (ℕ → ℂ) where
  carrier := {u | ∀ j ∈ S, Tendsto (fun k => u k / z k j) tail (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv j hj
    simpa only [Pi.add_apply, add_div, add_zero] using (hu j hj).add (hv j hj)
  smul_mem' := by
    intro c u hu j hj
    simpa only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_zero] using
      (hu j hj).const_mul c

omit [NeZero n] in
private theorem projection_limit (z : ℕ → ZMod n → ℂ) (S : Finset (ZMod n))
    {W : Submodule ℂ (ℕ → ℂ)} (hW : IsCompl W (small z S)) (u : ℕ → ℂ)
    (hu : ∀ k, u k ≠ 0) (hbig : u ∉ small z S) :
    Tendsto (fun k => W.projection (small z S) hW u k / u k) tail (𝓝 1) := by
  let P := W.projection (small z S) hW
  change ¬ ∀ j ∈ S, Tendsto (fun k => u k / z k j) tail (𝓝 0) at hbig
  obtain ⟨j,hj⟩ := not_forall.mp hbig
  obtain ⟨hj,hj'⟩ := not_imp.mp hj
  have hsmall : u - P u ∈ small z S := Submodule.sub_projection_mem hW u
  have h := relative (hsmall j hj) hj'
  have h' := (tendsto_const_nhds (x := (1:ℂ))).sub h
  rw [sub_zero] at h'
  apply h'.congr
  intro k
  change 1 - (u k - P u k) / u k = P u k / u k
  rw [sub_div, div_self (hu k), sub_sub_cancel]

private theorem sum_limit (z : ℕ → ZMod n → ℂ) (S : Finset (ZMod n))
    {W : Submodule ℂ (ℕ → ℂ)} (hW : IsCompl W (small z S))
    (u : ZMod n → ℕ → ℂ) (hu : ∀ j k, u j k ≠ 0) (T : Finset (ZMod n))
    (ht : ∀ j, j ∈ T ↔ u j ∉ small z S) :
    Tendsto (fun k => ∑ j, W.projection (small z S) hW (u j) k / u j k) tail (𝓝 (T.card : ℂ)) := by
  have h (j) : Tendsto (fun k => W.projection (small z S) hW (u j) k / u j k) tail
      (𝓝 (if j ∈ T then 1 else 0)) := by
    split
    · rename_i hj
      exact projection_limit z S hW _ (hu j) ((ht j).mp hj)
    · rename_i hj
      have hzero := Submodule.projection_apply_of_mem_right hW
        (not_not.mp (mt (ht j).mpr hj))
      simp [hzero]
  simpa only [sum_boole, filter_mem_eq_inter, univ_inter] using
    tendsto_finsetSum univ (fun j _ => h j)

private theorem survives (z : ℕ → ZMod n → ℂ) (S : Finset (ZMod n))
    {W : Submodule ℂ (ℕ → ℂ)} (hW : IsCompl W (small z S))
    (u : ZMod n → ℕ → ℂ) (hu : ∀ j k, u j k ≠ 0) (T : Finset (ZMod n))
    (ht : ∀ j, j ∈ T ↔ u j ∉ small z S) :
    ∀ᶠ k in tail, ∀ j, W.projection (small z S) hW (u j) k ≠ 0 ↔ j ∈ T := by
  rw [eventually_all]
  intro j
  by_cases hj : j ∈ T
  · have h := projection_limit z S hW _ (hu j) ((ht j).mp hj)
    filter_upwards [h.eventually_ne one_ne_zero] with k hk
    exact iff_of_true (fun he => hk (by rw [he, zero_div])) hj
  · have hzero := Submodule.projection_apply_of_mem_right hW
      (not_not.mp (mt (ht j).mpr hj))
    simp [hzero,hj]

private theorem projection_transform (z : ℕ → ZMod n → ℂ) (P : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ))
    (k : ℕ) (j : ZMod n) :
    transform (fun i => P (fun l => z l i) k) j = P (fun l => transform (z l) j) k := by
  have h : (fun l => transform (z l) j) =
      ∑ i, character (j*i) • (fun l => z l i) := by
    funext l
    simp only [transform, Finset.sum_apply (M := fun _ : ℕ => ℂ), Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [h, map_sum, Finset.sum_apply (M := fun _ : ℕ => ℂ), transform]
  exact sum_congr rfl fun i _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Every cut separating the growth rates of the coordinates determines
a reflected Fourier cut of equal cardinality. These Fourier cuts are
nested as the spatial windows increase. -/
theorem sequence_cuts (z : ℕ → ZMod n → ℂ)
    (hz : ∀ k i, z k i ≠ 0) (he : ∀ k i, z k (-i) = z k i)
    (hw : ∀ k i, transform (z k) i ≠ 0)
    (hp : ∀ k (v : ZMod n → ℂ), ∑ i, v i / z k i = ∑ i, transform v i / transform (z k) i) :
    ∃ T : Finset (ZMod n) → Finset (ZMod n), Monotone T ∧
      ∀ S : Finset (ZMod n), (∀ i, i ∉ S → ∀ j ∈ S,
        Tendsto (fun k => z k i / z k j) atTop (𝓝 0)) →
      S.card = (T S).card ∧ (∀ j, -j ∈ T S ↔ j ∈ T S) ∧
      ∃ g : ZMod n → ℂ, (∀ i, g (-i) = g i) ∧ (∀ i, g i ≠ 0 ↔ i ∈ S) ∧
        (∀ i, transform g i ≠ 0 ↔ i ∈ T S) := by
  classical
  let Z (i) (k) := z k i
  let Y (i) (k) := transform (z k) i
  let T (S) := univ.filter fun i => Y i ∉ small z S
  have hT (S i) : i ∈ T S ↔ Y i ∉ small z S := by simp only [T, mem_filter, mem_univ, true_and]
  refine ⟨T, ?_, ?_⟩
  · intro S R h i hi
    exact (hT R i).mpr fun h' => (hT S i).mp hi (fun j hj => h' j (h hj))
  intro S hgap
  have hS (i) : i ∈ S ↔ Z i ∉ small z S := by
    constructor
    · intro hi h
      have h₀ := h i hi
      have h₁ : Tendsto (fun k => Z i k / z k i) tail (𝓝 1) := by
        simp only [Z, div_self (hz _ _), tendsto_const_nhds]
      exact zero_ne_one (tendsto_nhds_unique h₀ h₁)
    · intro h
      exact by_contra fun hi => h fun j hj => (hgap i hi j hj).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨W, hW⟩ := (small z S).exists_isCompl
  let P := W.projection (small z S) hW.symm
  let g (k : ℕ) (i : ZMod n) := P (Z i) k
  have hg (k j) : transform (g k) j = P (Y j) k := projection_transform z P k j
  refine ⟨?_, ?_, ?_⟩
  · have h₁ := sum_limit z S hW.symm Z (fun i k => hz k i) S hS
    have h₂ := sum_limit z S hW.symm Y (fun i k => hw k i) (T S) (hT S)
    have h₃ : Tendsto (fun k => ∑ i, P (Y i) k / Y i k) tail (𝓝 (S.card : ℂ)) := by
      refine h₁.congr fun k => ?_
      change (∑ i, g k i / z k i) = _
      simp only [hp, hg, Y]
    exact_mod_cast tendsto_nhds_unique h₃ h₂
  · intro j
    have hy : Y (-j) = Y j := funext fun k => transform_even (he k) j
    rw [hT, hT, hy]
  · obtain ⟨k, h₁, h₂⟩ := ((survives z S hW.symm Z (fun i k => hz k i) S hS).and
      (survives z S hW.symm Y (fun i k => hw k i) (T S) (hT S))).exists
    refine ⟨g k, ?_, h₁, fun j => by rw [hg]; exact h₂ j⟩
    intro j
    have hz' : Z (-j) = Z j := funext fun l => he l j
    simp only [g, hz']

end A36.Cubic
