module

public import LeanPlayground.E17.SparsePower
public import LeanPlayground.E17.SparsePack
public import LeanPlayground.E17.SparseFill

/-!
# A complete channel from a distribution of coherent lists

The lists may have repeated entries. Each occurrence contributes to the
diagonal of the total effect. We pay for all the off-diagonal index pairs
in the normalization, without conditioning on injectivity.
-/

@[expose] public noncomputable section
namespace E17
open scoped ComplexOrder

variable {H O : Type} [DecidableEq H] [Fintype O] [DecidableEq O]
  {R : Bi H} {c r : ℝ}

theorem Sampler.load (S : Sampler O R c r) (hr : 0 ≤ r) (u v : H) :
    (∑ i : O, ∑ j : O, ∑ l, if S.x l i = u ∧ S.y l j = v then S.w l else 0)
      ≤ (Fintype.card O : ℝ) * (c + Fintype.card O * r) := by
  calc
    _ ≤ ∑ i : O, ∑ j : O, ((if i = j then c else 0) + r) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl]
        exact (S.same i u v).trans (le_add_of_nonneg_right hr)
      · rw [ite_eq_right h, zero_add]
        exact S.diff i j h u v
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul, mul_add]

theorem Sampler.realize [Fintype H] [Nonempty O] (S : Sampler O R c r) (hc : 0 < c)
    (hr : 0 ≤ r) (hR : R.PosSemidef) (htr : R.trace = 1) :
    ∃ (I : Type) (_ : Fintype I) (A B : I → Matrix O H ℂ),
      ProductTP A B ∧ (∀ i, RowSparse (A i)) ∧ (∀ i, RowSparse (B i)) ∧
      testClose (∑ i, act (A i) (B i) R) (bellProj O)
        (2 * Real.sqrt ((Fintype.card O:ℝ) * r / c)) := by
  let m := (Fintype.card O:ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  let t := (m * (c + m*r))⁻¹
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨A,B,w,ha,hb,he,hw,hs⟩ := S.pack t ht.le
  have hw' (u : H × H) : w u ≤ 1 := by
    rw [hw]
    exact (mul_le_mul_of_nonneg_left (S.load hr u.1 u.2) ht.le).trans_eq
      (inv_mul_cancel₀ (by change m * (c + m*r) ≠ 0; positivity))
  obtain ⟨C,D,hcd,hh,hg,hx⟩ := sparse_fill A B ha hb w hw' he hR
  refine ⟨_, inferInstance, C,D,hcd,hh,hg,?_⟩
  let T := ∑ i, act (C i) (D i) R
  have hT : T.PosSemidef := Matrix.posSemidef_sum _ fun i _ =>
    hR.mul_mul_conjTranspose_same (Matrix.kronecker (C i) (D i))
  have htrace : T.trace = 1 := by
    unfold T
    rw [Matrix.trace_sum, hcd.sum_trace, htr]
  have hbound : 1 - overlap T / m ≤ m*r/c := by
    rw [hs] at hx
    calc
      _ ≤ 1 - (t*m^2*c)/m := sub_le_sub_left (div_le_div_of_nonneg_right hx hm.le) _
      _ = m*r/(c + m*r) := by
        have hpos : 0 < c + m*r := by positivity
        unfold t
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hc (le_add_of_nonneg_right (by positivity))
  intro M h h'
  exact (testClose_bell hT htrace M h h').trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hbound) (by norm_num))

theorem sparse_of_sample {d : ℕ} (hd : 2 ≤ d) (n k : ℕ)
    (S : Sampler (Out k) (rho d) ((d:ℝ) * (d-1))⁻¹ ((d:ℝ)^2)⁻¹) :
    sparseBlock d n k (2 * Real.sqrt ((2:ℝ)^k / ((d:ℝ)/(d-1))^n)) := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) - 1 := by linarith
  have hd0 : 0 < (d:ℝ) := by linarith
  obtain ⟨T⟩ := sample_power hd S n
  obtain ⟨hR, htr⟩ := copies_state hd n
  have e : (Fintype.card (Out k):ℝ) * (((d:ℝ)^2)^n)⁻¹ / (volume d n)⁻¹ =
      (2:ℝ)^k / ((d:ℝ)/(d-1))^n := by
    simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, volume,
      div_pow, mul_pow]
    field_simp
    rw [← pow_mul, ← pow_mul, mul_comm n 2]
  rw [← e]
  exact T.realize (by unfold volume; positivity) (by positivity) hR htr

end E17
