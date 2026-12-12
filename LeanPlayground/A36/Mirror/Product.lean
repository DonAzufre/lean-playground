module

public import LeanPlayground.A36.Mirror.Average
public import LeanPlayground.A36.ThreePrime.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Tensor factorization of the unit-averaged kernel

The two copies of the spatial ring are parametrized by the complementary
strides. The two frequency variables use the ordinary CRT projections.
-/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset ThreePrime

variable {m n : ℕ} [NeZero m] [NeZero n]

omit [NeZero m] [NeZero n] in
/-- Units factor under CRT. -/
def unitsCRT (hc : m.Coprime n) :
    (ZMod (m*n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans MulEquiv.prodUnits

omit [NeZero m] [NeZero n] in
theorem unitsCRT_val (hc : m.Coprime n) (a : (ZMod (m*n))ˣ) :
    ((unitsCRT hc a).1.val, (unitsCRT hc a).2.val) = ZMod.chineseRemainder hc a.val :=
  rfl

omit [NeZero m] [NeZero n] in
def splitChar (hc : m.Coprime n) (χ : MulChar (ZMod (m*n)) ℂ) :
    MulChar (ZMod m) ℂ × MulChar (ZMod n) ℂ :=
  let f := χ.toUnitHom.comp (unitsCRT hc).symm.toMonoidHom
  (MulChar.ofUnitHom (f.comp (MonoidHom.inl _ _)),
   MulChar.ofUnitHom (f.comp (MonoidHom.inr _ _)))

omit [NeZero m] [NeZero n] in
theorem splitChar_apply (hc : m.Coprime n) (χ : MulChar (ZMod (m*n)) ℂ)
    (a : (ZMod (m*n))ˣ) :
    χ a.val = (splitChar hc χ).1 (unitsCRT hc a).1.val *
      (splitChar hc χ).2 (unitsCRT hc a).2.val := by
  simp only [splitChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
    MonoidHom.inl_apply, MonoidHom.inr_apply, MulEquiv.coe_toMonoidHom,
    ← Units.val_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul,
    Prod.mk.eta, MulEquiv.symm_apply_apply, MulChar.coe_toUnitHom]

theorem unitAvg_crt (hc : m.Coprime n) (f : (ZMod m)ˣ → ℂ) (g : (ZMod n)ˣ → ℂ) :
    (unitAvg fun u => f (unitsCRT hc u).1 * g (unitsCRT hc u).2) =
      unitAvg f * unitAvg g := by
  unfold unitAvg
  rw [Nat.totient_mul hc, Nat.cast_mul, mul_inv]
  rw [← Equiv.sum_comp ((unitsCRT hc).symm.toEquiv)]
  simp only [Fintype.sum_prod_type, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    MulEquiv.apply_symm_apply, ← mul_sum, ← sum_mul]
  ring

theorem character_grid (hc : m.Coprime n) (x : ZMod m × ZMod n) (z : ZMod (m*n)) :
    character (grid hc x * z) =
      character (x.1 * (ZMod.chineseRemainder hc z).1) *
      character (x.2 * (ZMod.chineseRemainder hc z).2) := by
  have h (t : ℕ) : character (grid hc x * (t : ZMod (m*n))) =
      character (x.1 * (ZMod.chineseRemainder hc (t : ZMod (m*n))).1) *
      character (x.2 * (ZMod.chineseRemainder hc (t : ZMod (m*n))).2) := by
    rw [grid_apply, ← Nat.cast_mul, character_natCast, map_natCast, Prod.fst_natCast,
      Prod.snd_natCast]
    have a : character (x.1 * (t : ZMod m)) =
        Complex.exp (2 * Real.pi * Complex.I * (x.1.val*t : ℕ) / m) := by
      rw [← character_natCast (n := m), Nat.cast_mul, ZMod.natCast_zmod_val]
    have b : character (x.2 * (t : ZMod n)) =
        Complex.exp (2 * Real.pi * Complex.I * (x.2.val*t : ℕ) / n) := by
      rw [← character_natCast (n := n), Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [a,b, ← Complex.exp_add]
    push_cast
    congr 1
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _ )
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    field_simp
  simpa only [ZMod.natCast_zmod_val] using h z.val

theorem character_mix (hc : m.Coprime n) (x y : ZMod m × ZMod n) (z w : ZMod (m*n))
    (a b : ZMod (m*n)) :
    character ((a*grid hc x + b*grid hc y)*z + (a*grid hc x - b*grid hc y)*w) =
      character (((ZMod.chineseRemainder hc a).1*x.1 + (ZMod.chineseRemainder hc b).1*y.1)*
          (ZMod.chineseRemainder hc z).1 +
        ((ZMod.chineseRemainder hc a).1*x.1 - (ZMod.chineseRemainder hc b).1*y.1)*
          (ZMod.chineseRemainder hc w).1) *
      character (((ZMod.chineseRemainder hc a).2*x.2 + (ZMod.chineseRemainder hc b).2*y.2)*
          (ZMod.chineseRemainder hc z).2 +
        ((ZMod.chineseRemainder hc a).2*x.2 - (ZMod.chineseRemainder hc b).2*y.2)*
          (ZMod.chineseRemainder hc w).2) := by
  have hd {q : ℕ} (x y z w a b : ZMod q) :
      (a*x+b*y)*z + (a*x-b*y)*w = x*(a*(z+w))+y*(b*(z-w)) := by ring
  simp only [hd, AddChar.map_add_eq_mul, character_grid, map_mul, map_add, map_sub,
    Prod.fst_mul, Prod.snd_mul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

theorem unitAvg_crt' (hc : m.Coprime n) (f : (ZMod (m*n))ˣ → ℂ)
    (g : (ZMod m)ˣ → ℂ) (h : (ZMod n)ˣ → ℂ)
    (hf : ∀ a, f a = g (unitsCRT hc a).1 * h (unitsCRT hc a).2) :
    unitAvg f = unitAvg g * unitAvg h := (unitAvg_congr hf).trans (unitAvg_crt hc g h)

set_option maxHeartbeats 700000 in
theorem kernel_crt (hc : m.Coprime n) (χ ψ : MulChar (ZMod (m*n)) ℂ)
    (x y : ZMod m × ZMod n) (z w : ZMod (m*n)) :
    kernel χ ψ (grid hc x) (grid hc y) z w =
      kernel (splitChar hc χ).1 (splitChar hc ψ).1 x.1 y.1
        (ZMod.chineseRemainder hc z).1 (ZMod.chineseRemainder hc w).1 *
      kernel (splitChar hc χ).2 (splitChar hc ψ).2 x.2 y.2
        (ZMod.chineseRemainder hc z).2 (ZMod.chineseRemainder hc w).2 := by
  unfold kernel
  apply unitAvg_crt' hc; intro a
  apply unitAvg_crt' hc; intro b
  apply unitAvg_crt' hc; intro c
  apply unitAvg_crt' hc; intro d
  rw [character_mix hc, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv',
    splitChar_apply hc χ a, splitChar_apply hc χ b, splitChar_apply hc ψ c, splitChar_apply hc ψ d]
  simp only [map_mul, Prod.fst_mul, Prod.snd_mul, ← unitsCRT_val, MulChar.inv_apply_eq_inv',
    mul_inv]
  ring

private theorem splitSum {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β × γ) (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ)
    (hf : ∀ a, f a = g (e a).1 * h (e a).2) :
    ∑ a, f a = (∑ b, g b) * (∑ c, h c) := by
  rw [Fintype.sum_equiv e f (fun x => g x.1 * h x.2) hf, Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul]

variable {B C : ℝ}

private theorem row_nonneg
    {D : ZMod n → MulChar (ZMod n) ℂ → ZMod n → ℝ}
    {h : MulChar (ZMod n) ℂ → ZMod n → ℝ}
    (hh : ∀ χ z, 0 < h χ z)
    (hd : ∀ x χ z ψ, (∑ y, ∑ w, ‖kernel χ ψ x y z w‖ * (h χ w / h χ z)) ≤ D x χ z)
    (x χ z) : 0 ≤ D x χ z :=
  le_trans (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (div_nonneg (hh _ _).le (hh _ _).le)) (hd x χ z 1)

set_option maxHeartbeats 800000 in
/-- Row certificates multiply without a loss under a coprime factorization. -/
theorem Cert.mul (hc : m.Coprime n) (hm : Cert m B) (hn : Cert n C) :
    Cert (m*n) (B*C) := by
  obtain ⟨h,D,E,hh,hD,hE,hB⟩ := hm
  obtain ⟨g,F,G,hg,hF,hG,hC⟩ := hn
  let X := (grid hc).symm
  let Z := (ZMod.chineseRemainder hc).toEquiv
  let A := splitChar hc
  have D0 := row_nonneg hh hD
  have F0 := row_nonneg hg hF
  have E0 (x) := (sum_nonneg fun z _ => D0 x 1 z).trans (hE x 1)
  have G0 (x) := (sum_nonneg fun z _ => F0 x 1 z).trans (hG x 1)
  refine ⟨fun χ z => h (A χ).1 (Z z).1 * g (A χ).2 (Z z).2,
    fun x χ z => D (X x).1 (A χ).1 (Z z).1 * F (X x).2 (A χ).2 (Z z).2,
    fun x => E (X x).1 * G (X x).2,
    fun _ _ => mul_pos (hh _ _) (hg _ _), ?_, ?_, ?_⟩
  · intro x χ z ψ
    refine le_trans (le_of_eq ?_) (mul_le_mul
      (hD (X x).1 (A χ).1 (Z z).1 (A ψ).1)
      (hF (X x).2 (A χ).2 (Z z).2 (A ψ).2)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (norm_nonneg _) (div_nonneg (hg _ _).le (hg _ _).le)) (D0 _ _ _))
    apply splitSum X; intro y
    apply splitSum Z; intro w
    have hk := kernel_crt hc χ ψ (X x) (X y) z w
    simp only [X, Equiv.apply_symm_apply] at hk
    rw [hk, norm_mul, mul_div_mul_comm]
    exact mul_mul_mul_comm _ _ _ _
  · intro x χ
    refine le_trans (le_of_eq ?_) (mul_le_mul (hE (X x).1 (A χ).1)
      (hG (X x).2 (A χ).2) (sum_nonneg fun _ _ => F0 _ _ _) (E0 _))
    exact splitSum Z _ _ _ (fun _ => rfl)
  · rw [Nat.cast_mul, mul_pow, mul_mul_mul_comm ((m : ℝ)^3)]
    refine le_trans (le_of_eq ?_) (mul_le_mul hB hC
      (sum_nonneg fun x _ => G0 x) ((sum_nonneg fun x _ => E0 x).trans hB))
    exact splitSum X _ _ _ (fun _ => rfl)

end A36.Mirror
