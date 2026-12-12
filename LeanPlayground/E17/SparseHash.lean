module

public import LeanPlayground.E17.SparseDesign

/-!
# Random linear forms for sparse protocols

Identify the output labels with binary vectors. A uniformly chosen linear
form distinguishes each nonzero difference with probability one half.
Mixing it with the zero form gives separation probability exactly 1/d.
-/

@[expose] public noncomputable section
namespace E17
open Matrix

private abbrev Bits (k : ℕ) := Fin k → ZMod 2

private theorem half_zero {k : ℕ} {t : Bits k} (ht : t ≠ 0) (w : ℝ) :
    2 * (∑ x : Bits k, if x ⬝ᵥ t = 0 then w else 0) = (Fintype.card (Bits k) : ℝ) * w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ht
  have flip : ∀ x y : ZMod 2, x ≠ 0 → (x + y = 0 ↔ y ≠ 0) := by decide
  have h := Equiv.sum_comp (Equiv.addLeft (Pi.single i 1 : Bits k))
    (fun x => if x ⬝ᵥ t = 0 then w else 0)
  rw [two_mul]
  nth_rw 1 [← h]
  rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addLeft, add_dotProduct, single_dotProduct, one_mul, flip _ _ hi]
  by_cases hx : x ⬝ᵥ t = 0 <;> simp [hx]

/-- At most `2^k - 1` distinct nonzero differences need to be checked,
including in the degenerate case `k = 0`. -/
theorem binary_hash {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (Δ : Out k → Out k → Option T),
      Fintype.card T + 1 = 2^k ∧ (∀ i j, Δ i j = none ↔ i = j) ∧
      Nonempty (BinaryHash k T Δ ((d:ℝ)⁻¹)) := by
  have hc : Fintype.card (Bits k) = 2^k := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  let e : Out k ≃ Bits k := Fintype.equivOfCardEq ((Fintype.card_fin _).trans hc.symm)
  let T := {t : Bits k // t ≠ 0}
  let Δ : Out k → Out k → Option T := fun i j =>
    if h : e i - e j = 0 then none else some ⟨e i - e j, h⟩
  refine ⟨T, inferInstance, Δ, ?_, ?_, ?_⟩
  · change Fintype.card {t : Bits k // ¬ t = 0} + 1 = _
    rw [Fintype.card_subtype_compl (fun t => t = 0), Fintype.card_subtype_eq,
      Nat.sub_add_cancel Fintype.card_pos, hc]
  · intro i j
    simp [Δ, sub_eq_zero]
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hc0 : 0 < (Fintype.card (Bits k) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let w := 2 / (d:ℝ) / Fintype.card (Bits k)
  have hw : (Fintype.card (Bits k) : ℝ) * w = 2 / (d:ℝ) := mul_div_cancel₀ _ hc0.ne'
  let weight : Option (Bits k) → ℝ
    | none => 1 - 2 / (d:ℝ)
    | some _ => w
  let vector : Option (Bits k) → Bits k := fun l => l.getD 0
  refine ⟨{ I := Option (Bits k), w := weight
            bit := fun l i => decide (vector l ⬝ᵥ e i = 0)
            miss := fun l t => decide (vector l ⬝ᵥ t.val = 0)
            nonneg := ?_, mass := ?_, link := ?_, prob := ?_ }⟩
  · rintro (_|x)
    · exact sub_nonneg.mpr ((div_le_iff₀ hd0).mpr (by linarith))
    · exact div_nonneg (by positivity) hc0.le
  · rw [Fintype.sum_option]
    simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hw]
    ring
  · intro l i j t h
    have same : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) ↔ x = y := by decide
    dsimp only [Δ] at h
    split at h
    · contradiction
    · obtain rfl := Option.some.inj h
      rw [decide_eq_decide, decide_eq_true_eq, same, dotProduct_sub, sub_eq_zero]
  · intro t
    rw [Fintype.sum_option]
    simp only [vector, weight, Option.getD_none, Option.getD_some, zero_dotProduct,
      decide_eq_true_eq, ↓reduceIte]
    have h := half_zero t.property w
    rw [hw] at h
    rw [div_eq_mul_inv] at h ⊢
    linarith only [h]

end E17
