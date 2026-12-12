module

public import LeanPlayground.A36.Mirror.Product
public import LeanPlayground.A36.Mirror.Plain

/-! # Rearranging a fourfold sum under the CRT map -/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset ThreePrime

variable {α β : Type} [Fintype α] [Fintype β]

def quad (F : α → α → α → α → ℂ) : ℂ := ∑ x, ∑ y, ∑ z, ∑ w, F x y z w

theorem quad_congr {F G : α → α → α → α → ℂ} (h : ∀ x y z w, F x y z w = G x y z w) :
    quad F = quad G :=
  sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
    sum_congr rfl fun w _ => h x y z w

theorem quad_mul (F : α → α → α → α → ℂ) (c : ℂ) :
    (quad fun x y z w => F x y z w * c) = quad F * c := by
  simp only [quad, ← sum_mul]

theorem quad_sum (F : α → α → α → α → β → ℂ) :
    (quad fun x y z w => ∑ i, F x y z w i) = ∑ i, quad fun x y z w => F x y z w i := by
  symm
  unfold quad
  rw [sum_comm]; apply sum_congr rfl; intro x _
  rw [sum_comm]; apply sum_congr rfl; intro y _
  rw [sum_comm]; apply sum_congr rfl; intro z _
  rw [sum_comm]

theorem quad_flip (F : α → α → α → α → β → β → β → β → ℂ) :
    (quad fun x y z w => quad (F x y z w)) =
    quad fun a b c d => quad fun x y z w => F x y z w a b c d := by
  change (quad fun x y z w => ∑ a, ∑ b, ∑ c, ∑ d, F x y z w a b c d) =
    ∑ a, ∑ b, ∑ c, ∑ d, quad fun x y z w => F x y z w a b c d
  simp_rw [quad_sum]


theorem quad_prod (F : α × β → α × β → α × β → α × β → ℂ) :
    quad F = quad fun x y z w => quad fun i j k l => F (x,i) (y,j) (z,k) (w,l) := by
  simp only [quad, Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  have hs {γ : Type} [Fintype γ] (G : β → β → γ → ℂ) :
      (∑ i, ∑ j, ∑ k, G i j k) = ∑ k, ∑ i, ∑ j, G i j k := by
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
  rw [hs]
  apply sum_congr rfl; intro z _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [hs]

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem quad_crt (hc : n.Coprime m)
    (F : ZMod (n*m) → ZMod (n*m) → ZMod (n*m) → ZMod (n*m) → ℂ) :
    quad F = quad fun x y z w => quad fun i j k l =>
      F (grid hc (x,i)) (grid hc (y,j)) ((ZMod.chineseRemainder hc).symm (z,k))
        ((ZMod.chineseRemainder hc).symm (w,l)) := by
  rw [← quad_prod (fun a b c d => F (grid hc a) (grid hc b)
    ((ZMod.chineseRemainder hc).symm c) ((ZMod.chineseRemainder hc).symm d))]
  symm
  exact Fintype.sum_equiv (grid hc) _ _ fun _ => Fintype.sum_equiv (grid hc) _ _ fun _ =>
    Fintype.sum_equiv (ZMod.chineseRemainder hc).symm.toEquiv _ _ fun _ =>
    Fintype.sum_equiv (ZMod.chineseRemainder hc).symm.toEquiv _ _ fun _ => rfl

def wave (v : (ZMod n)ˣ) (x y z w : ZMod n) :=
  character (v.val*((x+y)*z+(x-y)*w))

theorem wave_crt (hc : n.Coprime m) (u : (ZMod (n*m))ˣ)
    (x y z w : ZMod n × ZMod m) :
    wave u (grid hc x) (grid hc y) ((ZMod.chineseRemainder hc).symm z)
      ((ZMod.chineseRemainder hc).symm w) =
    wave (unitsCRT hc u).1 x.1 y.1 z.1 w.1 * wave (unitsCRT hc u).2 x.2 y.2 z.2 w.2 := by
  have he {k : ℕ} (u a b c d : ZMod k) :
      u*((a+b)*c+(a-b)*d) = (u*a+u*b)*c+(u*a-u*b)*d := by ring
  simp only [wave, he, character_mix hc, RingEquiv.apply_symm_apply, ← unitsCRT_val]

theorem quad_avg (F : α → α → α → α → (ZMod n)ˣ → ℂ) :
    (quad fun x y z w => unitAvg (F x y z w)) =
      unitAvg fun u => quad fun x y z w => F x y z w u := by
  simp only [quad, ← unitAvg_sum]

/-- The projection onto one multiplicative character at the first coordinate. -/
def slice (f : ZMod n → ZMod m → ℂ) (χ : MulChar (ZMod n) ℂ) (x : ZMod n) (i : ZMod m) :=
  proj χ (fun a => f a i) x

theorem move_proj (f g : ZMod n → ZMod m → ℂ) (v : (ZMod m)ˣ) (χ ψ : MulChar (ZMod n) ℂ) :
    (quad fun x y z w => plain v (f x) (f y) (g z) (g w) * kernel χ ψ x y z w) =
    quad fun x y z w =>
      plain v (slice f χ⁻¹ x) (slice f χ y) (slice g ψ⁻¹ z) (slice g ψ w) *
        kernel χ ψ x y z w := by
  have e (a b c d : ZMod m → ℂ) (k : ℂ) :
      plain v a b c d * k =
      quad fun i j l t => a i * b j * c l * d t * k * wave v i j l t := by
    unfold plain
    simp only [sum_mul]
    apply quad_congr (F := fun i j l t => a i * b j * c l * d t * wave v i j l t * k)
    intro i j l t
    ring
  simp_rw [e]
  rw [quad_flip]
  conv_rhs => rw [quad_flip]
  apply quad_congr; intro i j k l
  rw [quad_mul, quad_mul]
  exact congrArg (· * wave v i j k l) (proj_quad χ ψ
    (fun x => f x i) (fun y => f y j) (fun z => g z k) (fun w => g w l)).symm

theorem slice_expand (f g : ZMod n → ZMod m → ℂ) (v : (ZMod m)ˣ) :
    (unitAvg fun u : (ZMod n)ˣ => quad fun x y z w =>
      plain v (f x) (f y) (g z) (g w) * wave u x y z w) =
    ∑ χ, ∑ ψ, quad fun x y z w =>
      plain v (slice f χ⁻¹ x) (slice f χ y) (slice g ψ⁻¹ z) (slice g ψ w) *
        kernel χ ψ x y z w := by
  rw [← quad_avg]
  simp_rw [mul_unitAvg, wave, ← sum_kernel, mul_sum, quad_sum, move_proj]

theorem norm_quad_le (F : α → α → α → α → ℂ) :
    ‖quad F‖ ≤ ∑ x, ∑ y, ∑ z, ∑ w, ‖F x y z w‖ :=
  (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)))

theorem Cert.slice_le {C : ℝ} (hc : Cert n C) (ho : Odd m) (v : (ZMod m)ˣ)
    (f g : ZMod n → ZMod m → ℂ) (hf : ∀ x i, ‖f x i‖ ≤ 1) (hg : ∀ x i, ‖g x i‖ ≤ 1) :
    ‖unitAvg fun u : (ZMod n)ˣ => quad fun x y z w =>
      plain v (f x) (f y) (g z) (g w) * wave u x y z w‖ ≤
        (m:ℝ)^3 * ((n:ℝ)^3 * C) := by
  rw [slice_expand]
  have he := hc.weighted (fun χ x => rms (slice f χ x)) (fun ψ z => rms (slice g ψ z))
    (rms_proj_le f hf) (rms_proj_le g hg) (fun _ _ => rms_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ m^3))
  simp only [mul_sum]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun χ _ => le_trans (norm_sum_le _ _)
    (sum_le_sum fun ψ _ => le_trans (norm_quad_le _)
    (sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ =>
      sum_le_sum fun w _ => ?_)))
  rw [norm_mul, ← mul_assoc ((m:ℝ)^3)]
  exact mul_le_mul_of_nonneg_right (plain_le ho v _ _ _ _) (norm_nonneg _)

private theorem plain_crt (hc : n.Coprime m) (u : (ZMod (n*m))ˣ) (f g : ZMod (n*m) → ℂ) :
    plain u f f g g =
    quad fun x y z w =>
      plain (unitsCRT hc u).2
        (fun i => f (grid hc (x,i))) (fun j => f (grid hc (y,j)))
        (fun k => g ((ZMod.chineseRemainder hc).symm (z,k)))
        (fun l => g ((ZMod.chineseRemainder hc).symm (w,l))) *
        wave (unitsCRT hc u).1 x y z w := by
  change quad (fun x y z w => f x * f y * g z * g w * wave u x y z w) = _
  rw [quad_crt hc]
  apply quad_congr; intro x y z w
  unfold plain
  simp only [sum_mul]
  unfold quad
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  dsimp only
  rw [wave_crt]
  unfold wave
  ring

private theorem unitAvg_split (hc : n.Coprime m)
    (F : (ZMod (n*m))ˣ → ℂ) (G : (ZMod n)ˣ → (ZMod m)ˣ → ℂ)
    (h : ∀ u, F u = G (unitsCRT hc u).1 (unitsCRT hc u).2) :
    unitAvg F = unitAvg fun v => unitAvg fun u => G u v := by
  rw [unitAvg_comm]
  unfold unitAvg
  rw [Fintype.sum_equiv (unitsCRT hc).toEquiv F (fun p => G p.1 p.2) h,
    Fintype.sum_prod_type, Nat.totient_mul hc, Nat.cast_mul, mul_inv]
  simp only [← mul_sum, mul_assoc]

private theorem unitAvg_le (F : (ZMod n)ˣ → ℂ) {B : ℝ} (h : ∀ u, ‖F u‖ ≤ B) :
    ‖unitAvg F‖ ≤ B := by
  rw [unitAvg, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n)))]
  apply (norm_sum_le _ _).trans
  simpa only [sum_const, nsmul_eq_mul, card_univ, ZMod.card_units_eq_totient] using
    sum_le_sum (s := univ) (fun u _ => h u)

/-- Isolate the selected prime powers in the first factor. The unselected
factor contributes only the norm bound for an ordinary Fourier transform. -/
theorem Cert.bound {B : ℝ} (h : Cert n B) (hc : n.Coprime m) (ho : Odd m)
    (f g : ZMod (n*m) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖∑ u : (ZMod (n*m))ˣ, plain u f f g g‖ ≤
      ((n*m).totient:ℝ) * ((n*m:ℕ):ℝ)^3 * B := by
  let F (x : ZMod n) (i : ZMod m) := f (grid hc (x,i))
  let G (z : ZMod n) (k : ZMod m) := g ((ZMod.chineseRemainder hc).symm (z,k))
  have hq := unitAvg_split hc (fun u => plain u f f g g)
    (fun u v => quad fun x y z w => plain v (F x) (F y) (G z) (G w) * wave u x y z w)
    (fun u => plain_crt hc u f g)
  have he : ‖unitAvg fun u : (ZMod (n*m))ˣ => plain u f f g g‖ ≤
      (m:ℝ)^3 * ((n:ℝ)^3 * B) := by
    rw [hq]
    exact unitAvg_le _ fun v => h.slice_le ho v F G (fun _ _ => hf _) (fun _ _ => hg _)
  rw [unitAvg, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos (n*m))))] at he
  apply he.trans_eq
  rw [Nat.cast_mul, mul_pow]
  ring

end A36.Mirror
