module

public import LeanPlayground.E17.SparseSample
public import LeanPlayground.E17.SparseDesign

/-!
# A single-site antisymmetric design from a binary hash

Independently choose a uniformly weighted directed edge. Its orientation
at each output index is the corresponding hash bit. Equal bits yield a
uniform distinct pair of endpoints and opposite bits yield a uniform
repeated endpoint.
-/

@[expose] public noncomputable section
namespace E17

open SparseSample

variable {d : ℕ} {I : Type} [Fintype I]

private theorem edge_pos (hd : 2 ≤ d) : 0 < (d:ℝ)*(d-1) := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  exact mul_pos (zero_lt_one.trans hd') (sub_pos.mpr hd')

private theorem edge_mass (hd : 2 ≤ d) :
    (∑ _ : Edge d, ((d:ℝ) * (d-1))⁻¹) = 1 := by
  simpa only [Finset.mul_sum, mul_one] using
    (congrArg (fun x => ((d:ℝ)*(d-1))⁻¹ * x) (total_edges d)).trans (inv_mul_cancel₀ (edge_pos hd).ne')

private def edgeSampler {k : ℕ} (hd : 2 ≤ d) (b : Out k → Bool) :
    Sampler (Out k) (rho d) ((d:ℝ) * (d-1))⁻¹ 1 where
  I := Edge d
  w _ := ((d:ℝ)*(d-1))⁻¹
  x e i := left e (b i)
  y e i := right e (b i)
  a _ i := sign (b i)
  nonneg _ := inv_nonneg.mpr (edge_pos hd).le
  mass := edge_mass hd
  unit _ i := by cases b i <;> simp [sign]
  entry e i j := signed_entry e (b i) (b j)
  same i u v := by
    have := edge_pos hd
    have h := congrArg (fun x => ((d:ℝ)*(d-1))⁻¹ * x) (hit_same u v (b i))
    simp only [hit, Finset.mul_sum, mul_ite, mul_one, mul_zero] at h
    rw [h]
    split <;> first | exact le_rfl | positivity
  diff i j _ u v := by
    refine le_trans ?_ (edge_mass hd).le
    refine Finset.sum_le_sum fun e _ => ?_
    have := edge_pos hd
    split <;> first | exact le_rfl | positivity

private theorem edge_prob (w : I → ℝ) (hw : ∑ i, w i = 1)
    (p q : I → Bool) (u v : Fin d) :
    (∑ i, w i * ∑ e : Edge d, if left e (p i) = u ∧ right e (q i) = v then
      ((d:ℝ)*(d-1))⁻¹ else 0) =
      ((d:ℝ)*(d-1))⁻¹ * (if u = v then ((d:ℝ)-1) * (1 -
        ∑ i, if p i = q i then w i else 0) else ∑ i, if p i = q i then w i else 0) := by
  have h (i : I) :
      (w i * ∑ e : Edge d, if left e (p i) = u ∧ right e (q i) = v then
        ((d:ℝ)*(d-1))⁻¹ else 0) =
      ((d:ℝ)*(d-1))⁻¹ * (w i * hit u v (p i) (q i)) := by
    rw [mul_left_comm _ (w i), hit]
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  have he (i : I) : w i * hit u v (p i) (q i) =
      if u = v then ((d:ℝ)-1) * (w i - if p i = q i then w i else 0)
      else if p i = q i then w i else 0 := by
    by_cases hi : p i = q i
    · rw [hi, hit_same]
      split <;> simp
    have hq : q i = !(p i) := by cases hp : p i <;> cases hq : q i <;> simp_all
    rw [show hit u v (p i) (q i) = _ from hq.symm ▸ hit_cross u v (p i)]
    simp [hi, mul_ite, mul_comm]
  simp only [h, ← Finset.mul_sum, he, Finset.sum_ite_irrel, Finset.sum_sub_distrib, hw]

/-- Uniform directed edges with the prescribed binary orientation law. -/
theorem design_one {d k : ℕ} {T : Type} {Δ : Out k → Out k → Option T}
    (hd : 2 ≤ d) (hΔ : ∀ i j, Δ i j = none ↔ i = j)
    (B : BinaryHash k T Δ ((d:ℝ)⁻¹)) :
    Nonempty (Design k T Δ (rho d) ((d:ℝ)*(d-1))⁻¹ ((d:ℝ)^2)⁻¹ (1-(d:ℝ)⁻¹)) := by
  refine ⟨{
    I := B.I
    w := B.w
    miss := B.miss
    S := fun l => edgeSampler hd (B.bit l)
    nonneg := B.nonneg
    mass := B.mass
    prob := B.prob
    zero := ?_
    diff := ?_
  }⟩
  · intro l i j t h ht e
    have hn : B.bit l i ≠ B.bit l j := by
      intro he
      have hh := (B.link l i j t h).mp he
      simp [ht] at hh
    have he : left e (B.bit l i) = right e (B.bit l j) := by
      cases hi : B.bit l i <;> cases hj : B.bit l j <;> simp_all [left, right]
    change rho d (left e (B.bit l i), right e (B.bit l j))
      (left e (B.bit l i), right e (B.bit l j)) = 0
    simp [rho, wedge, he]
  · intro i j hij u v
    obtain ⟨t, ht⟩ : ∃ t, Δ i j = some t := by
      cases h : Δ i j with
      | none => exact (hij ((hΔ i j).mp h)).elim
      | some t => exact ⟨t, rfl⟩
    have hp : (∑ l, if B.bit l i = B.bit l j then B.w l else 0) = 1 - (d:ℝ)⁻¹ := by
      simp only [fun l => B.link l i j t ht, B.prob]
    apply le_of_eq
    refine (edge_prob B.w B.mass (fun l => B.bit l i) (fun l => B.bit l j) u v).trans ?_
    have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    have := sub_pos.mpr hd'
    rw [hp]
    split <;> field_simp
    ring

end E17
