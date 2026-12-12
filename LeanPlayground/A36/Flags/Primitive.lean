module

public import LeanPlayground.A36.Flags.Trace
import Mathlib.Tactic.Positivity

/-!
# Trace bound for functions constant on the fibers of a partition

Averaging a Fourier character on each fiber does not change its pairing
with a function constant on that fiber. Bessel's inequality applied to
these averages bounds the dimension of the subspace whose transform
vanishes at every nonunit frequency.
-/

@[expose] public noncomputable section

namespace A36.Flags

open Finset Module ThreePrime
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ} [NeZero n] {κ : Type} [Fintype κ] [DecidableEq κ]

private abbrev E (n : ℕ) := EuclideanSpace ℂ (ZMod n)

private def primitiveSpace (g : ZMod n → κ) : Submodule ℂ (E n) where
  carrier := {v | (∀ x y, g x = g y → v x = v y) ∧
    (∀ k, ¬IsUnit k → transform v k = 0)}
  zero_mem' := by simp [transform]
  add_mem' := by
    rintro v w ⟨hv, hs⟩ ⟨hw, hs'⟩
    refine ⟨fun x y h => by simp [hv x y h, hw x y h], ?_⟩
    intro k hk
    simp only [transform, PiLp.add_apply, add_mul, sum_add_distrib]
    exact (congrArg₂ (· + ·) (hs k hk) (hs' k hk)).trans (add_zero _)
  smul_mem' := by
    rintro c v ⟨hv, hs⟩
    refine ⟨fun x y h => by simp [hv x y h], ?_⟩
    intro k hk
    simp only [transform, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    exact (congrArg (c * ·) (hs k hk)).trans (mul_zero _)

private abbrev fiber (g : ZMod n → κ) (a : κ) := univ.filter fun x => g x = a

private def averaged (g : ZMod n → κ) (k : ZMod n) : E n :=
  WithLp.toLp 2 fun x => conj ((∑ y ∈ fiber g (g x), character (k * y)) /
    ((fiber g (g x)).card : ℂ))

private theorem averaged_inner (g : ZMod n → κ) (k : ZMod n) (v : E n)
    (he : ∀ x y, g x = g y → v x = v y) :
    ⟪averaged g k, v⟫_ℂ = transform v k := by
  rw [PiLp.inner_apply, transform, ← sum_fiberwise univ g,
    ← sum_fiberwise univ g (fun x => v x * character (k * x))]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : (fiber g a).Nonempty
  · obtain ⟨u, hu⟩ := ha
    have hcard : ((fiber g a).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_pos.mpr ⟨u, hu⟩).ne'
    calc
      _ = ∑ _x ∈ fiber g a, v u * ((∑ y ∈ fiber g a, character (k * y)) /
          ((fiber g a).card : ℂ)) := by
        refine sum_congr rfl fun x hx => ?_
        have hx' := (mem_filter.mp hx).2
        rw [RCLike.inner_apply, he x u (hx'.trans (mem_filter.mp hu).2.symm)]
        simp [averaged, hx']
      _ = v u * ∑ y ∈ fiber g a, character (k * y) := by
        rw [sum_const, nsmul_eq_mul, mul_left_comm, mul_div_cancel₀ _ hcard]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun x hx => ?_
        rw [he x u ((mem_filter.mp hx).2.trans (mem_filter.mp hu).2.symm)]
  · simp [show univ.filter (fun x => g x = a) = ∅ from not_nonempty_iff_eq_empty.mp ha]

private theorem averaged_norm (g : ZMod n → κ) (k : ZMod n) :
    ‖averaged g k‖ ^ 2 = ∑ a, ‖∑ x ∈ fiber g a, character (k*x)‖ ^ 2 /
      ((fiber g a).card : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_fiberwise univ g]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ _x ∈ fiber g a, (‖∑ y ∈ fiber g a, character (k*y)‖ /
        ((fiber g a).card : ℝ)) ^ 2 := by
      refine sum_congr rfl fun x hx => ?_
      simp only [averaged, WithLp.ofLp_toLp, (mem_filter.mp hx).2, Complex.norm_conj,
        norm_div, Complex.norm_natCast]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, div_pow]
      by_cases ha : ((fiber g a).card : ℝ) = 0
      · simp [ha]
      rw [sq ((fiber g a).card : ℝ), ← mul_div_assoc, mul_div_mul_left _ _ ha]

private theorem unit_energy (v : E n) (hv : ‖v‖ = 1)
    (hs : ∀ j, ¬IsUnit j → transform v j = 0) :
    ∑ k : (ZMod n)ˣ, ‖transform v k.val‖ ^ 2 = (n : ℝ) := by
  calc
    _ = ∑ j, ‖transform v j‖ ^ 2 := by
      refine Fintype.sum_of_injective Units.val (fun _ _ h => Units.ext h) _ _ ?_ (fun _ => rfl)
      intro j hj
      have hj' : ¬IsUnit j := fun h => hj ⟨h.unit, h.unit_spec⟩
      simp [hs j hj']
    _ = _ := by rw [parseval, hv, one_pow, mul_one]

/-- Bound the dimension of a family supported on primitive frequencies
whose values depend only on the label `g x`. Empty fibers contribute zero. -/
theorem primitive_bound {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (g : ZMod n → κ) (f : ι → ZMod n → ℂ)
    (hli : LinearIndependent ℂ f) (he : ∀ i x y, g x = g y → f i x = f i y)
    (hs : ∀ i j, ¬IsUnit j → transform (f i) j = 0) :
    (n : ℝ) * Fintype.card ι ≤ ∑ a : κ,
      (∑ k : (ZMod n)ˣ, ‖∑ x ∈ univ.filter (fun x => g x = a), character (k.val * x)‖ ^ 2) /
        ((univ.filter (fun x => g x = a)).card : ℝ) := by
  let V := primitiveSpace g
  let u : ι → V := fun i => ⟨WithLp.toLp 2 (f i), he i, hs i⟩
  have hu : LinearIndependent ℂ u :=
    LinearIndependent.of_comp ((WithLp.linearEquiv 2 ℂ _).toLinearMap.comp V.subtype) hli
  let b := stdOrthonormalBasis ℂ V
  let v : Fin (finrank ℂ V) → E n := V.subtypeₗᵢ ∘ b
  have hv : Orthonormal ℂ v := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have hsum (i : Fin (finrank ℂ V)) :
      ∑ k : (ZMod n)ˣ, ‖transform (v i) k.val‖ ^ 2 = (n : ℝ) :=
    unit_energy _ (hv.norm_eq_one i) (b i).property.2
  have htest (k : (ZMod n)ˣ) : ∑ i, ‖transform (v i) k.val‖ ^ 2 ≤
      ∑ a, ‖∑ x ∈ fiber g a, character (k.val * x)‖ ^ 2 / ((fiber g a).card : ℝ) := by
    rw [← averaged_norm]
    refine le_trans (le_of_eq ?_) (hv.sum_inner_products_le (s := univ) (averaged g k.val))
    refine sum_congr rfl fun i _ => ?_
    rw [norm_inner_symm, averaged_inner g k.val (v i) (b i).property.1]
  have h := sum_le_sum (s := univ) (fun k _ => htest k)
  rw [sum_comm, sum_comm (s := (univ : Finset (ZMod n)ˣ)) (t := (univ : Finset κ))] at h
  simp only [hsum, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← sum_div] at h
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hu.fintype_card_le_finrank)
    (by positivity)) h

end A36.Flags
