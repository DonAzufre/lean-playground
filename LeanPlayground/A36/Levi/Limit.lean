module

public import LeanPlayground.A36.Levi.Coeff
public import LeanPlayground.A36.Levi.Frame
public import LeanPlayground.A36.Levi.Barrier
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primitive frames constant on equal-height classes

A frame for a larger penalty passes every test with a smaller penalty.
Compactness then gives a single frame passing every finite test.
Unbounded penalties force each vector to be constant on every level
set. The test with zero penalty gives the remaining quadratic bound.
-/

@[expose] public noncomputable section

namespace A36.Levi

open Filter Topology Finset
open MvPolynomial (aeval pderiv)

variable {n r : ℕ} [NeZero n]

private theorem form_penalty (w : ZMod n → ℝ) (lam δ L : ℝ) (v : ZMod n → ℂ) :
    form (coeff w lam δ L) v =
      3 * form (fun i j => |w i - w j|) v +
      (δ - 3/4 * lam) * form (fun _ _ => 1) v -
      L * form (fun i j => if w i = w j then 1 else 0) v := by
  unfold form
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold coeff
  split <;> ring

private theorem form_antitone (w : ZMod n → ℝ) (lam δ : ℝ) (v : ZMod n → ℂ) :
    Antitone (fun L => form (coeff w lam δ L) v) := by
  intro L M h
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold coeff
  apply sub_le_sub_left
  split <;> first | exact h | exact le_rfl

private theorem equal_height {w : ZMod n → ℝ} {lam δ : ℝ} (v : ZMod n → ℂ)
    (h : ∀ L : ℝ, 0 ≤ form (coeff w lam δ L) v) :
    ∀ i j, w i = w j → v i = v j := by
  let P (i j : ZMod n) : ℝ := if w i = w j then 1 else 0
  have hn (i j : ZMod n) : 0 ≤ P i j * ‖v i - v j‖ ^ 2 := by
    unfold P
    split <;> positivity
  have hrow (i : ZMod n) : 0 ≤ ∑ j, P i j * ‖v i - v j‖ ^ 2 :=
    sum_nonneg fun j _ => hn i j
  have hz : form P v = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => ?_) (sum_nonneg fun i _ => hrow i)
    obtain ⟨L,hL⟩ := exists_gt ((3 * form (fun i j => |w i - w j|) v +
      (δ - 3/4 * lam) * form (fun _ _ => 1) v) / form P v)
    have hlt := (div_lt_iff₀ hp).mp hL
    have hh := h L
    rw [form_penalty] at hh
    exact (not_le.mpr hlt) (sub_nonneg.mp hh)
  intro i j hij
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => hrow i)).mp hz i (mem_univ i)
  have hj := (sum_eq_zero_iff_of_nonneg (fun j _ => hn i j)).mp hi j (mem_univ j)
  simpa [P, hij, sub_eq_zero] using hj

private theorem pass_to_limit {w : ZMod n → ℝ} (lam δ : ℝ)
    (hf : ∀ L : ℝ, 0 < L → ∃ a : Fin r → EuclideanSpace ℂ (ZMod n),
      Orthonormal ℂ a ∧ (∀ l, Primitive (a l)) ∧ ∀ l, 0 ≤ form (coeff w lam δ L) (a l)) :
    ∃ a : Fin r → EuclideanSpace ℂ (ZMod n), Orthonormal ℂ a ∧
      (∀ l, Primitive (a l)) ∧ ∀ l L, 0 ≤ form (coeff w lam δ L) (a l) := by
  choose b hb using fun k : ℕ => hf (k+1) (by positivity)
  obtain ⟨a,ha,φ,hφ,ht⟩ := (frame_compact n r).tendsto_subseq
    (x := b) (fun k => ⟨(hb k).1, (hb k).2.1⟩)
  refine ⟨a,ha.1,ha.2,?_⟩
  intro l L
  have hc : Continuous (fun c : Fin r → EuclideanSpace ℂ (ZMod n) =>
      form (coeff w lam δ L) (c l)) :=
    (form_continuous _).comp ((PiLp.continuous_ofLp _ _).comp (continuous_apply l))
  refine ge_of_tendsto (hc.continuousAt.tendsto.comp ht) ?_
  have hp : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  filter_upwards [hp.eventually (eventually_ge_atTop L)] with k hk
  exact ((hb (φ k)).2.2 l).trans (form_antitone w lam δ _ (hk.trans (le_add_of_nonneg_right zero_le_one)))

/-- A family of strict local minima on the cone gives a limiting frame
whose vectors are constant on each level of the height vector. -/
theorem limit_frame (hn : 1 < n) {z : ZMod n → ℂ}
    (ht : ∀ y ∈ locus z, Torus y) (s : Fin r → ZMod n)
    (V : Fin r → ZMod n → MvPolynomial (ZMod n) Coeff)
    (hV : ∀ i P, P ∈ ideal z → (∑ j, V i j * pderiv j P) ∈ ideal z)
    (D : MvPolynomial (ZMod n) Coeff)
    (hdiag : ∀ i j, aeval z (V i (s j)) = if i = j then aeval z D else 0)
    {w : ZMod n → ℝ} (hw : w ∈ cone (regular z D)) (lam δ : ℝ)
    (hm : ∀ L : ℝ, 0 < L → ∃ B : ZMod n → ZMod n → ℝ,
      ∀ᶠ u in 𝓝 w, u ∈ cone (regular z D) → u ≠ w →
        quad (coeff w lam δ L) B w < quad (coeff w lam δ L) B u) :
    ∃ a : Fin r → EuclideanSpace ℂ (ZMod n), Orthonormal ℂ a ∧
      (∀ l, Primitive (a l)) ∧ (∀ i j, w i = w j → ∀ l, a l i = a l j) ∧
      ∀ l, (lam - 4/3 * δ) * (n : ℝ) ≤ 2 * form (fun i j => |w i - w j|) (a l) := by
  have hf (L : ℝ) (hL : 0 < L) : ∃ a : Fin r → EuclideanSpace ℂ (ZMod n),
      Orthonormal ℂ a ∧ (∀ l, Primitive (a l)) ∧ ∀ l, 0 ≤ form (coeff w lam δ L) (a l) := by
    obtain ⟨B,hB⟩ := hm L hL
    obtain ⟨x,⟨hx,hD⟩,hA⟩ :=
      cone_test (fun y hy => (ht y hy).nz) V hV D (coeff w lam δ L) B hw hB
    exact frame hx ht s V hV D hD hdiag _ hA
  obtain ⟨a,ha,hp,hf'⟩ := pass_to_limit lam δ hf
  refine ⟨a,ha,hp,fun i j hij l => equal_height _ (hf' l) i j hij,?_⟩
  intro l
  have h := hf' l 0
  rw [form_penalty, form_const hn _ (hp l) (ha.norm_eq_one l), zero_mul, sub_zero] at h
  linarith only [h]

end A36.Levi
