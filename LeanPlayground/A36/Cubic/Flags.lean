module

public import LeanPlayground.A36.Cubic.Cut
import LeanPlayground.A36.Flags.Cumulative
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fourier flags for limiting logarithmic heights

Every strict prefix has a reflected frequency support of the same size.
At each distinct height in that prefix, cut just below its layer. The
resulting even vectors have nested spatial and frequency supports and
are linearly independent. Inverting the coordinates gives the lower
prefixes without any separate estimates for the Fourier heights.
-/

@[expose] public noncomputable section

namespace A36.Cubic

open Finset Filter Topology ThreePrime

variable {n : ℕ} [NeZero n]

/-- Each strict upper prefix admits an equal-sized reflected Fourier
support and at least one independent even vector per distinct height. -/
def Prefix (x : ZMod n → ℝ) : Prop :=
  ∀ c : ℝ, let S := univ.filter fun i => c < x i
           let L := S.image x
           ∃ T : Finset (ZMod n), S.card = T.card ∧ (∀ j, -j ∈ T ↔ j ∈ T) ∧
             ∃ f : L → ZMod n → ℂ, LinearIndependent ℂ f ∧
               (∀ l j, f l (-j) = f l j) ∧ (∀ l j, f l j ≠ 0 → j ∈ S) ∧
               (∀ l j, transform (f l) j ≠ 0 → j ∈ T)

/-- A strict gap between limiting heights implies separation of the
coordinate sizes. -/
theorem ratio_zero {z w : ℕ → ℂ} {R : ℕ → ℝ} {x y : ℝ}
    (hR : Tendsto R atTop atTop) (hz : ∀ k, z k ≠ 0) (hw : ∀ k, w k ≠ 0)
    (hx : Tendsto (fun k => Real.log ‖z k‖ / R k) atTop (𝓝 x))
    (hy : Tendsto (fun k => Real.log ‖w k‖ / R k) atTop (𝓝 y)) (hxy : x < y) :
    Tendsto (fun k => z k / w k) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := Real.tendsto_exp_atBot.comp
    (Tendsto.neg_mul_atTop (sub_neg.mpr hxy) (hx.sub hy) hR)
  refine h.congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with k hk
  rw [Function.comp_apply, ← sub_div, div_mul_cancel₀ _ hk.ne', norm_div,
    ← Real.log_div (norm_ne_zero_iff.mpr (hz k)) (norm_ne_zero_iff.mpr (hw k)),
    Real.exp_log (div_pos (norm_pos_iff.mpr (hz k)) (norm_pos_iff.mpr (hw k)))]

private theorem reciprocal_pairing (z : ZMod n → ℂ)
    (hu : ∀ j, transform z j * transform (fun i => (z i)⁻¹) (-j) = n) (v : ZMod n → ℂ) :
    ∑ i, v i / z i = ∑ j, transform v j / transform z j := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hi (j) : (transform z j)⁻¹ = transform (fun i => (z i)⁻¹) (-j) / n := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_div_assoc, hu, div_self hn]
  simp_rw [div_eq_mul_inv, hi, div_eq_mul_inv, ← mul_assoc]
  rw [← sum_mul, transform_pairing, ← div_eq_mul_inv, mul_div_cancel_left₀ _ hn]

/-- Upper prefixes of a sequence with reciprocal Fourier coordinates. -/
theorem upper_prefix (z : ℕ → ZMod n → ℂ) (R : ℕ → ℝ) (x : ZMod n → ℝ)
    (hR : Tendsto R atTop atTop) (hz : ∀ k j, z k j ≠ 0)
    (he : ∀ k j, z k (-j) = z k j)
    (hu : ∀ k j, transform (z k) j * transform (fun i => (z k i)⁻¹) (-j) = n)
    (hx : ∀ j, Tendsto (fun k => Real.log ‖z k j‖ / R k) atTop (𝓝 (x j))) :
    Prefix x := by
  have hw (k j) : transform (z k) j ≠ 0 := by
    intro h
    have h' := hu k j
    rw [h, zero_mul] at h'
    exact (Nat.cast_ne_zero.mpr (NeZero.ne n)) h'.symm
  obtain ⟨T,ht,hcut⟩ := sequence_cuts z hz he hw (fun k => reciprocal_pairing _ (hu k))
  have gap (i j) (h : x i < x j) : Tendsto (fun k => z k i / z k j) atTop (𝓝 0) :=
    ratio_zero hR (fun k => hz k i) (fun k => hz k j) (hx i) (hx j) h
  intro c S L
  obtain ⟨hcard,heven,_⟩ := hcut S fun i hi j hj => gap i j
    ((le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ i,h⟩))).trans_lt
      (mem_filter.mp hj).2)
  refine ⟨T S,hcard,heven,?_⟩
  let U (l : L) := univ.filter fun i => l.val ≤ x i
  have level (l : L) : ∃ j ∈ S, x j = l.val := mem_image.mp l.property
  have hsub (l : L) : U l ⊆ S := by
    obtain ⟨j,hj,h⟩ := level l
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans_le
      (h.le.trans (mem_filter.mp hi).2)⟩
  have cut (l : L) := (hcut (U l) (fun i hi j hj => gap i j
    ((lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ i,h⟩))).trans_le
      (mem_filter.mp hj).2))).2.2
  choose f hf hS hT using cut
  refine ⟨f, A36.Flags.triangular f ?_, hf, fun l i hi => hsub l ((hS l i).mp hi),
    fun l i hi => ht (hsub l) ((hT l i).mp hi)⟩
  intro l
  obtain ⟨i,_,hi⟩ := level l
  refine ⟨i,(hS l i).mpr (mem_filter.mpr ⟨mem_univ _,hi.ge⟩),fun k hk => ?_⟩
  by_contra h
  exact (show l.val < k.val from hk).not_ge
    (((mem_filter.mp ((hS k i).mp h)).2).trans hi.le)

/-- The limiting heights of reciprocal Fourier pairs have equal-size
Fourier flags in both decreasing and increasing order. -/
theorem flags (z : ℕ → ZMod n → ℂ) (R : ℕ → ℝ) (x : ZMod n → ℝ)
    (hR : Tendsto R atTop atTop) (hz : ∀ k j, z k j ≠ 0)
    (he : ∀ k j, z k (-j) = z k j)
    (hu : ∀ k j, transform (z k) j * transform (fun i => (z k i)⁻¹) (-j) = n)
    (hx : ∀ j, Tendsto (fun k => Real.log ‖z k j‖ / R k) atTop (𝓝 (x j))) :
    Prefix x ∧ Prefix (fun j => -x j) := by
  refine ⟨upper_prefix z R x hR hz he hu hx,
    upper_prefix (fun k i => (z k i)⁻¹) R _ hR (fun k i => inv_ne_zero (hz k i))
      (fun k i => congrArg Inv.inv (he k i)) ?_ ?_⟩
  · intro k j
    simp only [inv_inv, mul_comm]
    simpa only [neg_neg] using hu k (-j)
  · intro j
    simp only [norm_inv, Real.log_inv, neg_div]
    exact (hx j).neg

end A36.Cubic
