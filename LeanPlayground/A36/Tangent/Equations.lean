module

public import LeanPlayground.A36.ThreePrime.Leading
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Infinitesimal constraints from reciprocal Fourier transforms

Use field derivations over the rationals. These need not be continuous
and no rule for differentiating a complex exponential is used. The
identities come from the algebraic equations satisfied at a single time.
-/

@[expose] public section

namespace A36.Tangent

open ThreePrime Finset

variable {n : ℕ} [NeZero n]

/-- Relative change of a coordinate under a field derivation. -/
noncomputable def velocity (D : Derivation ℚ ℂ ℂ) (z : ZMod n → ℂ) (i : ZMod n) : ℂ :=
  D (z i) / z i

/-- The same relative change on the Fourier side works in both the
original and reciprocal equations. -/
def Compatible (z u : ZMod n → ℂ) : Prop :=
  ∃ U : ZMod n → ℂ, ∀ i,
    transform (fun j => z j * u j) i = transform z i * U i ∧
    transform (fun j => (z j)⁻¹ * u j) (-i) =
      transform (fun j => (z j)⁻¹) (-i) * U i

theorem compatible_one (z : ZMod n → ℂ) : Compatible z 1 :=
  ⟨1, fun i => by simp⟩

theorem char_const (D : Derivation ℚ ℂ ℂ) (j : ZMod n) : D (character j) = 0 := by
  have h := congrArg D (char_power j)
  rw [D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, D.map_one_eq_zero] at h
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hc : character j ≠ 0 := fun he =>
    zero_ne_one ((zero_pow (NeZero.ne n)).symm.trans (he ▸ char_power j))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)).resolve_left (pow_ne_zero _ hc)

theorem differentiate_transform (D : Derivation ℚ ℂ ℂ) (z : ZMod n → ℂ) (i : ZMod n) :
    D (transform z i) = transform (fun j => D (z j)) i := by
  rw [transform, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [D.leibniz, char_const, smul_zero, zero_add, smul_eq_mul, mul_comm]

variable {z : ZMod n → ℂ}

theorem compatible_velocity (hz : ∀ j, ‖z j‖ = 1) (hu : Uniform z)
    (D : Derivation ℚ ℂ ℂ) : Compatible z (velocity D z) := by
  have hn (j) : z j ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hw := transform_ne_zero hz hu
  have he : (fun j => z j * velocity D z j) = fun j => D (z j) :=
    funext fun j => mul_div_cancel₀ _ (hn j)
  have hi (j) : (z j)⁻¹ * velocity D z j = -D (z j)⁻¹ := by
    rw [velocity, D.leibniz_inv, smul_eq_mul, div_eq_mul_inv]
    ring
  refine ⟨velocity D (transform z), fun i => ⟨?_, ?_⟩⟩
  · rw [he, ← differentiate_transform, velocity, mul_div_cancel₀ _ (hw i)]
  · have h := congrArg D (transform_mul_inverse hz hu i)
    rw [D.leibniz, D.map_natCast, smul_eq_mul, smul_eq_mul] at h
    have hneg : transform (fun j => (z j)⁻¹ * velocity D z j) (-i) =
        -D (transform (fun j => (z j)⁻¹) (-i)) := by
      rw [differentiate_transform]
      simp only [transform, hi, neg_mul, sum_neg_distrib]
    rw [hneg, velocity, ← mul_div_assoc, eq_div_iff (hw i), neg_mul, mul_comm,
      neg_eq_iff_add_eq_zero]
    exact h

theorem derivative_product {ι : Type*} (D : Derivation ℚ ℂ ℂ) (v : ι → ℂ)
    (hv : ∀ i, v i ≠ 0) (S : Finset ι) :
    D (∏ i ∈ S, v i) = (∏ i ∈ S, v i) * ∑ i ∈ S, D (v i) / v i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi, D.leibniz, smul_eq_mul, smul_eq_mul, ih, mul_add,
      mul_comm (v i) (∏ j ∈ S, v j), mul_assoc _ (v i), mul_div_cancel₀ _ (hv i)]
    ring

theorem velocity_sum (hn : 1 < n) (t : ℝ) (D : Derivation ℚ ℂ ℂ) :
    ∑ j : ZMod n, velocity D (phase t) j = 0 := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa only [Nat.cast_one] using
      (mt (ZMod.natCast_eq_zero_iff 1 n).mp (Nat.not_dvd_of_pos_of_lt Nat.one_pos hn))
  have hprod := phase_prod t 0 1 n h1 (by rw [ZMod.natCast_self, zero_mul])
  simp only [zero_add, mul_one] at hprod
  have h := derivative_product D (fun j : ℕ => phase t (j : ZMod n))
    (fun j => phase_ne_zero t _) (range n)
  rw [hprod, D.map_one_eq_zero, one_mul] at h
  refine Eq.trans ?_ h.symm
  refine sum_bij (fun j _ => j.val) (fun j _ => mem_range.mpr j.val_lt)
    (fun _ _ _ _ he => ZMod.val_injective _ he) ?_ ?_
  · intro i hi
    exact ⟨i, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intro j _
    rw [ZMod.natCast_zmod_val]
    rfl

private theorem shifted (x : ZMod n → ℂ) (k i : ZMod n) :
    transform (fun j => x (j+k)) i = transform x i * character (i * -k) := by
  rw [transform, transform, sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun j => ?_
  rw [Equiv.coe_addRight, mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add, add_neg_cancel_right]

/-- All compatible vectors are mutually isotropic for every displacement. -/
theorem alternating {u v : ZMod n → ℂ} (hu : Compatible z u) (hv : Compatible z v)
    (k : ZMod n) :
    ∑ i : ZMod n, z (i+k) / z i * (u i * v (i+k) - u (i+k) * v i) = 0 := by
  obtain ⟨U, hU⟩ := hu
  obtain ⟨V, hV⟩ := hv
  have hp (f g : ZMod n → ℂ) := transform_pairing
    (fun i => z (i+k) * f (i+k)) (fun i => (z i)⁻¹ * g i)
  have eq (i) :
      transform (fun j => z (j+k) * v (j+k)) i *
        transform (fun j => (z j)⁻¹ * u j) (-i) =
      transform (fun j => z (j+k) * u (j+k)) i *
        transform (fun j => (z j)⁻¹ * v j) (-i) := by
    rw [shifted (fun j => z j * v j), shifted (fun j => z j * u j),
      (hV i).1, (hV i).2, (hU i).1, (hU i).2]
    ring
  have h := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  rw [hp v u, hp u v] at h
  have hh := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0) h
  rw [← sub_eq_zero, ← sum_sub_distrib] at hh
  refine Eq.trans (sum_congr rfl ?_) hh
  intro i _
  rw [div_eq_mul_inv]
  ring

end A36.Tangent
