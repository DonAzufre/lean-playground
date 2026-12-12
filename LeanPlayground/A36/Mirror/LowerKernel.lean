module

public import LeanPlayground.A36.Mirror.HigherPartial
public import LeanPlayground.A36.Mirror.Envelope
import Mathlib.Tactic.FieldSimp

/-!
# Lowering the modulus of the reflected kernel

When both points on the first side are divisible by the prime,
the additive character descends one level. A multiplicative
character either descends too or gives a zero average.
-/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset

private def pairAvg {n : ℕ} [NeZero n] (χ : MulChar (ZMod n) ℂ)
    (F : (ZMod n)ˣ → (ZMod n)ˣ → ℂ) : ℂ :=
  unitAvg fun a => χ a.val * unitAvg fun b => χ⁻¹ b.val * F a b

private theorem kernel_pair {n : ℕ} [NeZero n] (χ ψ : MulChar (ZMod n) ℂ)
    (x y z w : ZMod n) :
    kernel χ ψ x y z w = pairAvg χ fun a b => pairAvg ψ fun c d =>
      character ((a.val*x + b.val*y)*(c.val*z) + (a.val*x - b.val*y)*(d.val*w)) := by
  simp only [kernel, pairAvg, ← mul_unitAvg, mul_assoc]

private theorem pair_descend {m n : ℕ} [NeZero m] [NeZero n]
    (e : (ZMod m)ˣ →* (ZMod n)ˣ) (he : Function.Surjective e)
    (χ : MulChar (ZMod m) ℂ) :
    (∀ F : (ZMod n)ˣ → (ZMod n)ˣ → ℂ,
      (pairAvg χ fun a b => F (e a) (e b)) = 0) ∨
    ∃ χ' : MulChar (ZMod n) ℂ, ∀ F : (ZMod n)ˣ → (ZMod n)ˣ → ℂ,
      (pairAvg χ fun a b => F (e a) (e b)) = pairAvg χ' F := by
  by_cases hk : e.ker ≤ χ.toUnitHom.ker
  · let E := MonoidHom.liftOfSurjective _ he ⟨_, hk⟩
    have hE : E.comp e = χ.toUnitHom := MonoidHom.liftOfRightInverse_comp ..
    let χ' := MulChar.ofUnitHom E
    have hu (a : (ZMod m)ˣ) : χ a.val = χ' (e a).val := by
      rw [← MulChar.coe_toUnitHom, ← hE, MonoidHom.comp_apply, MulChar.ofUnitHom_coe]
    right
    refine ⟨χ', fun F => ?_⟩
    have hv (x : (ZMod n)ˣ) : (unitAvg fun b => χ⁻¹ b.val * F x (e b)) =
        unitAvg fun b => χ'⁻¹ b.val * F x b := by
      simp only [MulChar.inv_apply_eq_inv', hu]
      exact unitAvg_surjective e he (fun b => (χ' b.val)⁻¹ * F x b)
    simp only [pairAvg, hu, hv]
    exact unitAvg_surjective e he (fun a => χ' a.val * unitAvg fun b => χ'⁻¹ b.val * F a b)
  · left
    obtain ⟨u,hu,hnu⟩ := Set.not_subset.mp hk
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hu hnu
    have hχ : χ u.val ≠ 1 := fun h => hnu (Units.ext (by
      rw [MulChar.coe_toUnitHom, h, Units.val_one]))
    intro F
    let f (a : (ZMod m)ˣ) := χ a.val * unitAvg fun b => χ⁻¹ b.val * F (e a) (e b)
    have hf (a : (ZMod m)ˣ) : f (u*a) = χ u.val * f a := by
      simp only [f, Units.val_mul, map_mul e, hu, one_mul, map_mul χ, mul_assoc]
    have hh := unitAvg_shift u f
    simp only [hf, mul_unitAvg] at hh
    exact (mul_eq_zero.mp (show (χ u.val - 1) * unitAvg f = 0 by
      rw [sub_mul, one_mul, hh, sub_self])).resolve_left (sub_ne_zero.mpr hχ)

variable {p d : ℕ} [NeZero p] [NeZero d]

/-- Quotient from the large ring to the preceding modulus. -/
def prev : ZMod (p*d) →+* ZMod d := ZMod.castHom (dvd_mul_left d p) _

/-- The additive embedding of the preceding modulus as the nonunits. -/
def stride (p : ℕ) (x : ZMod d) : ZMod (p*d) := ↑(p*x.val)

private theorem character_stride (x : ZMod d) (z : ZMod (p*d)) :
    character (stride p x * z) = character (x * prev z) := by
  have h (v : ℕ) :
      character (stride p x * (v : ZMod (p*d))) = character (x * prev (v : ZMod (p*d))) := by
    rw [stride, ← Nat.cast_mul, character_natCast, map_natCast,
      ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, character_natCast,
      ZMod.natCast_zmod_val]
    push_cast
    congr 1
    have hp := Nat.cast_ne_zero (R := ℂ) |>.mpr (NeZero.ne p)
    have hd := Nat.cast_ne_zero (R := ℂ) |>.mpr (NeZero.ne d)
    field_simp
  simpa only [ZMod.natCast_zmod_val] using h z.val

private theorem descend (χ ψ : MulChar (ZMod (p*d)) ℂ) (x y : ZMod d) (z w : ZMod (p*d)) :
    kernel χ ψ (stride p x) (stride p y) z w = 0 ∨
    ∃ χ' ψ' : MulChar (ZMod d) ℂ,
      kernel χ ψ (stride p x) (stride p y) z w = kernel χ' ψ' x y (prev z) (prev w) := by
  let e := ZMod.unitsMap (dvd_mul_left d p)
  let F (a b c u : (ZMod d)ˣ) :=
    character ((a.val*x + b.val*y)*(c.val*prev z) + (a.val*x - b.val*y)*(u.val*prev w))
  have h (a b c u : (ZMod (p*d))ˣ) :
      character ((a.val*stride p x + b.val*stride p y)*(c.val*z) +
        (a.val*stride p x - b.val*stride p y)*(u.val*w)) = F (e a) (e b) (e c) (e u) := by
    have hg {q : ℕ} (a b x y z w : ZMod q) :
        (a*x+b*y)*z + (a*x-b*y)*w = x*(a*(z+w))+y*(b*(z-w)) := by ring
    have he (a : (ZMod (p*d))ˣ) : (e a).val = prev a.val := rfl
    simp only [F, he, hg, AddChar.map_add_eq_mul, character_stride, map_mul, map_add, map_sub]
  have hrow : kernel χ ψ (stride p x) (stride p y) z w =
      pairAvg χ fun a b => pairAvg ψ fun c u => F (e a) (e b) (e c) (e u) := by
    simp only [kernel_pair, h]
  rw [hrow]
  have he : Function.Surjective e := ZMod.unitsMap_surjective _
  rcases pair_descend e he χ with hχ | ⟨χ',hχ⟩
  · exact Or.inl (hχ (fun a b => pairAvg ψ fun c u => F a b (e c) (e u)))
  rw [hχ (fun a b => pairAvg ψ fun c u => F a b (e c) (e u))]
  rcases pair_descend e he ψ with hψ | ⟨ψ',hψ⟩
  · left
    have hz (a b : (ZMod d)ˣ) :
        (pairAvg ψ fun c u => F a b (e c) (e u)) = 0 := hψ (F a b)
    simp only [hz]
    simp only [pairAvg, mul_zero, unitAvg_const]
  · right
    refine ⟨χ', ψ', ?_⟩
    have hz (a b : (ZMod d)ˣ) :
        (pairAvg ψ fun c u => F a b (e c) (e u)) = pairAvg ψ' (F a b) := hψ (F a b)
    simp only [hz, kernel_pair]
    rfl

private theorem prev_card (r : ZMod d) : #{x : ZMod (p*d) | prev x = r} = p := by
  have h (q : ZMod d) : #{x : ZMod (p*d) | prev x = q} =
      #{x : ZMod (p*d) | prev x = r} := by
    obtain ⟨a,ha⟩ : ∃ a : ZMod (p*d), prev a = r-q :=
      ZMod.castHom_surjective _ (r-q)
    apply card_bij' (fun x _ => x+a) (fun y _ => y-a)
    · intro x hx
      simp only [mem_filter, mem_univ, map_add, (mem_filter.mp hx).2, ha, true_and]
      abel
    · intro x hx
      simp only [mem_filter, mem_univ, map_sub, (mem_filter.mp hx).2, ha, true_and]
      abel
    · exact fun _ _ => add_sub_cancel_right _ _
    · exact fun _ _ => sub_add_cancel _ _
  have hc := sum_fiberwise (univ : Finset (ZMod (p*d))) prev (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, ZMod.card] at hc
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos d) <| calc
    _ = ∑ _q : ZMod d, #{x : ZMod (p*d) | prev x = r} := by simp [ZMod.card]
    _ = _ := (sum_congr rfl fun q _ => (h q).symm).trans (hc.trans (mul_comm p d))

private theorem sum_prev (f : ZMod d → ℝ) :
    ∑ x : ZMod (p*d), f (prev x) = p * ∑ r, f r := by
  rw [← sum_fiberwise univ prev (fun x : ZMod (p*d) => f (prev x)), mul_sum]
  refine sum_congr rfl fun r _ => ?_
  calc
    _ = ∑ _x ∈ {x : ZMod (p*d) | prev x = r}, f r :=
      sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2
    _ = _ := by rw [sum_const, prev_card, nsmul_eq_mul]

private theorem stride_preimage [Fact p.Prime] (hd : ∃ k : ℕ, d = p ^ (k+1))
    {x : ZMod (p*d)} (hx : ¬ IsUnit x) : ∃ a : ZMod d, stride p a = x := by
  have hu := not_ne_iff.mp (mt (unit_iff_residue hd x).mpr hx)
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hu
  obtain ⟨a,ha⟩ := hu
  have hal : a < d := by
    have := x.val_lt
    rw [ha] at this
    exact Nat.lt_of_mul_lt_mul_left this
  refine ⟨a, ?_⟩
  rw [stride, ZMod.val_natCast_of_lt hal, ← ha, ZMod.natCast_zmod_val]

private def extend (F : ZMod d → ZMod d → ZMod d → ZMod d → ℝ)
    (x y z w : ZMod (p*d)) : ℝ :=
  ∑ a, ∑ b, if x = stride p a then
    if y = stride p b then F a b (prev z) (prev w) else 0 else 0

private theorem extend_sum (F : ZMod d → ZMod d → ZMod d → ZMod d → ℝ) :
    ∑ x : ZMod (p*d), ∑ y, ∑ z, ∑ w, extend F x y z w =
      (p:ℝ)^2 * ∑ a, ∑ b, ∑ c, ∑ u, F a b c u := by
  have h (G : ZMod (p*d) → ZMod (p*d) → ZMod (p*d) → ZMod (p*d) → ZMod d → ℝ) :
      (∑ x, ∑ y, ∑ z, ∑ w, ∑ a, G x y z w a) =
      ∑ a, ∑ x, ∑ y, ∑ z, ∑ w, G x y z w a := by
    simp_rw [sum_comm (f := fun w a => G _ _ _ w a)]
    simp_rw [sum_comm (f := fun z a => ∑ w, G _ _ z w a)]
    simp_rw [sum_comm (f := fun y a => ∑ z, ∑ w, G _ y z w a)]
    rw [sum_comm]
  unfold extend
  rw [h,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [h,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [sum_prev, ← mul_sum]
  rw [sum_prev (p := p) (fun c => ∑ u, F a b c u)]
  ring

/-- If both spatial points are nonunits, their total normalized cost
is at most the cost of the previous modulus divided by the prime. -/
theorem lower_partial [Fact p.Prime] (hd : ∃ k : ℕ, d = p ^ (k+1)) {B : ℝ}
    (h : Envelope d B) :
    ∃ G : ZMod (p*d) → ZMod (p*d) → ZMod (p*d) → ZMod (p*d) → ℝ,
      (∀ x y z w, 0 ≤ G x y z w) ∧
      (∀ x y z w (χ ψ : MulChar (ZMod (p*d)) ℂ),
        ¬IsUnit x → ¬IsUnit y → ‖kernel χ ψ x y z w‖ ≤ G x y z w) ∧
      ∑ x, ∑ y, ∑ z, ∑ w, G x y z w ≤ (p*d:ℝ)^3 * (B/p) := by
  obtain ⟨F,hF,hS⟩ := h
  have hf (a b c u : ZMod d) : 0 ≤ F a b c u := (norm_nonneg _).trans (hF a b c u 1 1)
  have hx (x y z w : ZMod (p*d)) (a b : ZMod d) :
      0 ≤ if x = stride p a then
        if y = stride p b then F a b (prev z) (prev w) else 0 else 0 := by
    split_ifs <;> first | exact hf _ _ _ _ | exact le_rfl
  refine ⟨extend F, fun x y z w => sum_nonneg fun a _ => sum_nonneg fun b _ =>
    hx x y z w a b, ?_, ?_⟩
  · intro x y z w χ ψ hnx hny
    obtain ⟨a,rfl⟩ := stride_preimage hd hnx
    obtain ⟨b,rfl⟩ := stride_preimage hd hny
    have hx' := hx (stride p a) (stride p b) z w
    refine le_trans ?_ (single_le_sum (fun i _ => sum_nonneg fun j _ => hx' i j) (mem_univ a))
    refine le_trans ?_ (single_le_sum (fun j _ => hx' a j) (mem_univ b))
    simp only [ite_true]
    rcases descend χ ψ a b z w with hz|⟨χ',ψ',he⟩
    · rw [hz,norm_zero]
      exact hf _ _ _ _
    · rw [he]
      exact hF _ _ _ _ _ _
  · rw [extend_sum]
    refine (mul_le_mul_of_nonneg_left hS (sq_nonneg (p:ℝ))).trans_eq ?_
    have hp := Nat.cast_ne_zero (R := ℝ) |>.mpr (NeZero.ne p)
    field_simp

end A36.Mirror
