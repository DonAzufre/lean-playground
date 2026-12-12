module

public import LeanPlayground.E17.SparsePack
public import LeanPlayground.E17.SparseFill

/-!
# Exact Bell output from coherent lists with forbidden cross pairs

On every input basis pair the diagonal Kraus effect is charged either
by the matched labels or by the mismatched ones. The two sets of labels
have disjoint support, so we can normalize using only the larger charge.
-/

@[expose] public noncomputable section
namespace E17.Sampler
open scoped ComplexOrder

variable {H O : Type} [DecidableEq H] [Fintype O] [DecidableEq O]
  {R : Bi H} {c r : ℝ}

private theorem exact_load (S : Sampler O R c r)
    (hz : ∀ l i j, i ≠ j → R (S.x l i, S.y l j) (S.x l i, S.y l j) = 0)
    (hc : 0 < c) (hb : ((Fintype.card O : ℝ) - 1) * r ≤ c) (u v : H) :
    (∑ i : O, ∑ j : O, ∑ l, if S.x l i = u ∧ S.y l j = v then S.w l else 0)
      ≤ (Fintype.card O : ℝ) * c := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : R (u,v) (u,v) = 0
  · calc
      _ ≤ ∑ j : O, (r - if i = j then r else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst j
          rw [ite_eq_left rfl, sub_self]
          apply le_of_eq
          refine Finset.sum_eq_zero fun l _ => ?_
          apply ite_eq_right
          rintro ⟨rfl, rfl⟩
          have he := S.entry l i i
          rw [h, mul_zero, zero_mul] at he
          exact (Complex.ofReal_ne_zero.mpr hc.ne') he.symm
        rw [ite_eq_right hij, sub_zero]
        exact S.diff i j hij u v
      _ = ((Fintype.card O : ℝ) - 1) * r := by
        simp [Finset.sum_sub_distrib, nsmul_eq_mul, sub_mul]
      _ ≤ _ := hb
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact S.same i u v
    intro j _ hji
    refine Finset.sum_eq_zero fun l _ => ?_
    apply ite_eq_right
    rintro ⟨rfl, rfl⟩
    exact h (hz l i j hji.symm)

/-- Mismatched labels lie in the zero diagonal of the input state.
If their total load fits the matched-label budget, the protocol is exact. -/
theorem exact [Fintype H] [Nonempty O] (S : Sampler O R c r)
    (hz : ∀ l i j, i ≠ j → R (S.x l i, S.y l j) (S.x l i, S.y l j) = 0)
    (hc : 0 < c) (_hr : 0 ≤ r) (hb : ((Fintype.card O : ℝ) - 1) * r ≤ c)
    (hR : R.PosSemidef) (htr : R.trace = 1) :
    ∃ (I : Type) (_ : Fintype I) (A B : I → Matrix O H ℂ),
      ProductTP A B ∧ (∀ i, RowSparse (A i)) ∧ (∀ i, RowSparse (B i)) ∧
      testClose (∑ i, act (A i) (B i) R) (bellProj O) 0 := by
  let m := (Fintype.card O : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  let t := (m*c)⁻¹
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨A, B, w, ha, hb', he, hw, hs⟩ := S.pack t ht.le
  have hw' (u : H × H) : w u ≤ 1 := by
    rw [hw]
    exact (mul_le_mul_of_nonneg_left (S.exact_load hz hc hb u.1 u.2) ht.le).trans_eq
      (inv_mul_cancel₀ (mul_pos hm hc).ne')
  obtain ⟨C, D, hcd, hh, hg, hx⟩ := sparse_fill A B ha hb' w hw' he hR
  refine ⟨_, inferInstance, C, D, hcd, hh, hg, ?_⟩
  let T := ∑ i, act (C i) (D i) R
  have hT : T.PosSemidef := Matrix.posSemidef_sum _ fun i _ =>
    hR.mul_mul_conjTranspose_same (Matrix.kronecker (C i) (D i))
  have htrace : T.trace = 1 := by
    unfold T
    rw [Matrix.trace_sum, hcd.sum_trace, htr]
  have hbound : 1 - overlap T / m ≤ 0 := by
    rw [sub_nonpos, one_le_div hm]
    rw [hs] at hx
    refine le_trans ?_ hx
    change m ≤ (m*c)⁻¹ * m^2 * c
    field_simp
    exact le_rfl
  intro M h h'
  refine (testClose_bell hT htrace M h h').trans ?_
  rw [Real.sqrt_eq_zero_of_nonpos hbound, mul_zero]

end E17.Sampler
