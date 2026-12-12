module

import LeanPlayground.E17

open E17 Filter
open scoped Topology ComplexOrder

/-- Verify the entry formula against the normalized antisymmetric projector. -/
example (d : ℕ) : rho d =
    ((d : ℂ) * (d-1))⁻¹ • ((1 : Bi (Fin d)) -
      Matrix.of (fun x y => if x = Prod.swap y then (1:ℂ) else 0)) := by
  ext x y
  simp [rho, wedge, Matrix.one_apply, Prod.ext_iff]

/-- The output target has exactly 2^k equal Schmidt coefficients. -/
example (k : ℕ) (x y : Fin (2^k) × Fin (2^k)) :
    bellProj (Fin (2^k)) x y =
      if x.1 = x.2 ∧ y.1 = y.2 then ((2:ℂ)^k)⁻¹ else 0 := by
  simp [bellProj, bellVector, Matrix.vecMulVec_apply, Complex.real_smul,
    apply_ite (star : ℂ → ℂ)]
  split_ifs <;> simp_all

example (d : ℕ) (hd : 2 ≤ d) (n k : ℕ) (S : Bi (Fin (2^k)))
    (h : Run (Fin (2^k)) (copies d n) S) : S.PosSemidef ∧ S.trace = 1 :=
  ⟨h.psd (copies_state hd n).1, h.trace_eq.trans (copies_state hd n).2⟩

/-- State the rate without Score, D or a rate functional as parameters. -/
private noncomputable def actual (d : ℕ) : ℝ :=
  sSup (insert 0 {r : ℝ | 0 ≤ r ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∃ S, Run (Fin (2^⌊r*n⌋₊)) (copies d n) S ∧
      (∀ M, M.PosSemidef → (1-M).PosSemidef →
        |(M * (S - bellProj (Fin (2^⌊r*n⌋₊)))).trace.re| ≤ δ)})

example (d : ℕ) (hd : 2 ≤ d) : actual d = LOCCClosure d :=
  (LOCC_eq hd).trans (LOCCClosure_eq hd).symm

example (d : ℕ) (hd : 2 ≤ d) :
    1 / ((d:ℝ)-1) ≤ actual d ∧ actual d ≤ Real.log (1 + 2/d) / Real.log 2 := by
  change _ ≤ LOCC d ∧ LOCC d ≤ _
  rw [LOCC_eq hd]
  exact ⟨distill_lower hd, distill_upper d hd⟩

example : 1/2 ≤ actual 3 ∧ actual 3 ≤ Real.log (27/4) / (4 * Real.log 2) ∧
    Real.log (27/4) / (4 * Real.log 2) < Real.log (5/3) / Real.log 2 :=
  qutrit_bounds

example : ∃ x : ℝ, 1 ≤ x ∧ x ≤ 2 / Real.log 2 ∧
    Tendsto (fun d : ℕ => (d:ℝ)*actual d) atTop (𝓝 x) :=
  ⟨L, convergence.1, convergence.2.1, LOCC_convergence⟩

#print axioms E17.copies_state
#print axioms E17.LOCC_eq
#print axioms E17.LOCCClosure_eq
#print axioms E17.distill_monotone
#print axioms E17.distill_lower
#print axioms E17.distill_upper
#print axioms E17.convergence
#print axioms E17.LOCC_convergence
#print axioms E17.limit_one_iff
#print axioms E17.second_upper
#print axioms E17.third_purity
#print axioms E17.third_upper
#print axioms E17.qutrit_bounds

example : 1/2 ≤ actual 3 ∧ actual 3 ≤ Real.log (81/8) / (5*Real.log 2) ∧
    Real.log (81/8) / (5*Real.log 2) < 167/250 := qutrit_fourth

example : fixedRate sepBlock ≤ Real.log (81/8) / (5*Real.log 2) :=
  sep_fixed_upper

#print axioms E17.FourCert.chain
#print axioms E17.fourth_purity
#print axioms E17.fourth_upper
#print axioms E17.sep_fourth_upper
#print axioms E17.sep_fixed_upper
#print axioms E17.fourth_strict
#print axioms E17.fourth_interval
#print axioms E17.qutrit_fourth

example {n k : ℕ} {S : Bi (Fin (2^k))} (h : Run _ (copies 3 n) S) :
    (bellProj (Fin (2^k)) * S).trace.re ≤
      Real.exp ((n:ℝ) * Real.log (81/8) / 5 - k * Real.log 2) :=
  h.bell_bound

example {n k : ℕ} {δ : ℝ} (h : preparesClosure 3 n k δ) :
    1 - Real.exp ((n:ℝ) * Real.log (81/8) / 5 - k * Real.log 2) ≤ δ :=
  closure_error h

#print axioms E17.Run.productTP
#print axioms E17.SepScore.mul
#print axioms E17.SepScore.bound
#print axioms E17.Run.bell_bound
#print axioms E17.sep_error
#print axioms E17.closure_error
#print axioms E17.strong_converse

example (d : ℕ) (hd : 2 ≤ d) :
    fixedRate (sparseBlock d) = Real.log ((d:ℝ)/(d-1)) / Real.log 2 := sparse_rate hd

example : Real.log (3/2) / Real.log 2 ≤ fixedRate sepBlock ∧
    fixedRate sepBlock ≤ Real.log (81/8) / (5*Real.log 2) := ⟨sep_lower, sep_fixed_upper⟩

#print axioms E17.sparse_rate
#print axioms E17.sep_lower
#print axioms E17.half_lt_sep

example : 1/3 < actual 4 := four_strict

example (d : ℕ) (hd : 4 ≤ d) :
    (4158:ℝ)/4132 / (d-1) ≤ actual d := improved_lower hd

example : ∃ x : ℝ, (4158:ℝ)/4132 ≤ x ∧ 1 < x ∧ x ≤ 2 / Real.log 2 ∧
    Tendsto (fun d : ℕ => (d:ℝ)*actual d) atTop (𝓝 x) :=
  ⟨L, limit_lower, limit_strict, convergence.2.1, LOCC_convergence⟩

#print axioms E17.Weak.weak_measure
#print axioms E17.Weak.weight_mean
#print axioms E17.Weak.weak_block
#print axioms E17.Weak.unassisted
#print axioms E17.four_lower
#print axioms E17.four_strict
#print axioms E17.improved_lower
#print axioms E17.improved_convergence
#print axioms E17.limit_strict

example : 1/2 < (92:ℝ)/183 ∧ (92:ℝ)/183 ≤ actual 3 ∧
    actual 3 ≤ Real.log (81/8) / (5*Real.log 2) ∧
    Real.log (81/8) / (5*Real.log 2) < 167/250 := qutrit_interval

example (d : ℕ) (hd : 3 ≤ d) : 1 / ((d:ℝ)-1) < actual d := strict_all hd

example : ∃ x : ℝ, 1 < (2079:ℝ)/2066 ∧ (2079:ℝ)/2066 ≤ x ∧ x ≤ 2/Real.log 2 ∧
    Tendsto (fun d : ℕ => (d:ℝ)*actual d) atTop (𝓝 x) := ⟨L, limit_interval⟩

#print axioms E17.Weak.steer
#print axioms E17.Weak.prob3_mean
#print axioms E17.Weak.steer_block
#print axioms E17.three_lower
#print axioms E17.qutrit_interval
#print axioms E17.strict_all
#print axioms E17.higher_interval
#print axioms E17.limit_interval

example (d e : ℕ) (hd : 2 ≤ d) (he : d < e) :
    ((d:ℝ)-1) * actual d < ((e:ℝ)-1) * actual e :=
  LOCC_strict hd (hd.trans he.le) he

example (d : ℕ) (hd : 2 ≤ d) :
    ((d:ℝ)-1) * actual d < sSup ((fun i : ℕ => ((i:ℝ)-1) * actual i) '' Set.Ici 2) := by
  rw [← show L = sSup ((fun i : ℕ => ((i:ℝ)-1) * actual i) '' Set.Ici 2) from limit_supremum]
  exact below_limit hd

#print axioms E17.Weak.Lift.produce
#print axioms E17.Weak.Lift.prob_gain
#print axioms E17.Weak.Lift.transfer
#print axioms E17.distill_step_strict
#print axioms E17.LOCC_strict
#print axioms E17.below_limit
#print axioms E17.limit_supremum

example : ∃ x : ℝ, (2079:ℝ)/2066 < x ∧ x ≤ 2 / Real.log 2 ∧
    Tendsto (fun d : ℕ => (d:ℝ)*actual d) atTop (𝓝 x) :=
  ⟨L, limit_gap, convergence.2.1, LOCC_convergence⟩

#print axioms E17.limit_gap
#print axioms E17.bounds

example (d k : ℕ) (hk : 2 ≤ k) (hd : k < d)
    (r : ℝ) (hr : 0 < r) (hr' : r < ((d:ℝ)-2)/(d-1)) :
    let p := ((k:ℝ)-1) / ((d:ℝ)-1)
    (Real.sqrt (p*(1-r)) + Real.sqrt ((1-p)*r))^2 * actual k -
      (r * Real.log (((d:ℝ)-2)/r) - (1-r) * Real.log (1-r)) / Real.log 2 ≤ actual d :=
  compression_transfer hk hd hr hr'

example : 0.5255045858 < actual 3 ∧ actual 3 < 0.667970000439 :=
  bounds.1

example (d : ℕ) (hd : 3 ≤ d) : 1.0510091716 / ((d:ℝ)-1) < actual d :=
  merged_lower_all hd

example : ∃ x : ℝ, 1.0838687468 < x ∧ x ≤ 2 / Real.log 2 ∧
    (∀ d : ℕ, 2 ≤ d →
      ((d:ℝ)-1) * actual d + 1 / (30 * ((d:ℝ)-1) * (1 + Real.log ((d:ℝ)-1))) < x) ∧
    Tendsto (fun d : ℕ => (d:ℝ)*actual d) atTop (𝓝 x) :=
  ⟨L, merged_lower.2, convergence.2.1, fun _ hd => quantitative_gap hd, LOCC_convergence⟩

#print axioms E17.Merge.transition
#print axioms E17.compression_transfer
#print axioms E17.merged_lower
#print axioms E17.merged_lower_all
#print axioms E17.doubling_gain
#print axioms E17.quantitative_gap

example : ∃ a : ℝ, 0 < a ∧ a^5 < 81/8 ∧
    ∀ n k : ℕ, ∀ S : Bi (Fin (2^k)), Run (Fin (2^k)) (copies 3 n) S →
      (bellProj (Fin (2^k)) * S).trace.re ≤ a^n / (2:ℝ)^k := by
  obtain ⟨a, ha, ha', h⟩ := strict_bell_bound
  exact ⟨a, by linarith, ha', fun _ _ _ hs => h hs⟩

example (n : ℕ) (hn : 0 < n) :
    sSup (Merge.steeringRates n) = sSup Merge.scalarRates ∧
    0.5255045858 < sSup (Merge.steeringRates n) ∧
    sSup (Merge.steeringRates n) ≤ 0.525504586 ∧ sSup (Merge.steeringRates n) ≤ actual 3 :=
  ⟨Merge.steering_supremum n hn, (Merge.steering_bounds n hn).1,
    (Merge.steering_bounds n hn).2, Merge.steering_le_LOCC n hn⟩

#print axioms E17.Merge.xor_gram
#print axioms E17.Merge.xor_gross
#print axioms E17.Merge.walsh_upper
#print axioms E17.Merge.steering_supremum
#print axioms E17.Merge.steering_bounds
#print axioms E17.Merge.steering_le_LOCC
#print axioms E17.FourCert.chain_swap
#print axioms E17.Refine.pair_bound
#print axioms E17.Refine.overlap_small
#print axioms E17.Refine.design
#print axioms E17.Refine.mix_limit
#print axioms E17.Refine.amplify_test
#print axioms E17.Refine.improved
#print axioms E17.strict_fourth
#print axioms E17.strict_fourth_sep
#print axioms E17.strict_fourth_finite
#print axioms E17.strict_bell_bound

example : 0.3546815935 < actual 4 ∧ actual 4 ≤ Real.log (10079402/2109375)/(4*Real.log 2) ∧
    Real.log (10079402/2109375)/(4*Real.log 2) < Real.log (3/2)/Real.log 2 := by
  refine ⟨bounds.2.1.1, bounds.2.1.2, ?_⟩
  rw [show (3:ℝ)/2 = 1 + 2/4 by norm_num]
  exact four_below_log_negativity

example (d : ℕ) (hd : 4 ≤ d) : 1.0640447805 / ((d:ℝ)-1) < actual d :=
  merged_from_four hd

#print axioms E17.merged_four
#print axioms E17.merged_from_four
#print axioms E17.DimFour.support
#print axioms E17.DimFour.cast_kernel
#print axioms E17.DimFour.chain
#print axioms E17.DimFour.purity
#print axioms E17.four_upper
#print axioms E17.four_below_log_negativity

example (d e : ℕ) (hd : 2 ≤ d) (he : d < e) :
    actual e ≤ actual d ∧ ((d:ℝ)-1)*actual d < ((e:ℝ)-1)*actual e :=
  ⟨LOCC_antitone hd (hd.trans he.le) he.le, LOCC_strict hd (hd.trans he.le) he⟩

example (n k : ℕ) (S : Bi (Fin (2^k))) (h : Run (Fin (2^k)) (copies 4 n) S) :
    (bellProj (Fin (2^k)) * S).trace.re ≤
      Real.exp ((n:ℝ) * (Real.log (10079402/2109375)/4) - k * Real.log 2) :=
  h.four_bell_bound

#print axioms E17.LOCC_antitone
#print axioms E17.four_budget
#print axioms E17.four_sep_score
#print axioms E17.Run.four_bell_bound

/-- The comparison only separates the two outer bounds. -/
example (n : ℕ) (hn : 0 < n) :
    sSup (Merge.steeringRates n) ≤ actual 3 ∧ actual 3 ≤ fixedRate sepBlock ∧
    sSup (Merge.steeringRates n) + 0.0594 < fixedRate sepBlock := by
  obtain ⟨h₁, h₂⟩ := steering_sep_gap n hn
  exact ⟨Merge.steering_le_LOCC n hn, LOCC_le_sep, h₁.trans_le h₂⟩

#print axioms E17.LOCC_le_sep
#print axioms E17.steering_sep_gap

example (d : ℕ) (hd : 3 ≤ d) :
    1.0838687468 / ((d:ℝ)-13/14) < actual d ∧ 1.0838687468 < (d:ℝ) * actual d :=
  ⟨(bounds.2.2.1 d hd).1, merged_scaled hd⟩

#print axioms E17.merged_envelope
#print axioms E17.merged_scaled

example (d : ℕ) (hd : 3 ≤ d) (v : ℝ) (p : Estimate.Derives d v) :
    ((d:ℝ)-1)*v + 0.115 < ((d:ℝ)-1) * fixedRate (sparseBlock d) :=
  chain_sparse_gap hd p

/-- Even exact data up to N leave the negativity endpoint compatible
with the listed numerical inequalities. No new protocol is assumed. -/
example (N : ℕ) (hN : 4 ≤ N) :
    ∃ f : ℕ → ℝ, (∀ d, d ≤ N → f d = actual d) ∧
      (∀ (d k : ℕ), 2 ≤ k → k < d → ∀ r : ℝ, 0 < r → r < ((d:ℝ)-2)/(d-1) →
        Estimate.keepProb d k r * f k - Estimate.mergeCost d r ≤ f d) ∧
      (∀ d, 2 ≤ d → f d ≤ Real.log (1 + 2 / (d:ℝ)) / Real.log 2) ∧
      AntitoneOn f (Set.Ici 2) ∧
      StrictMonoOn (fun d : ℕ => ((d:ℝ)-1) * f d) (Set.Ici 2) ∧
      Tendsto (fun d : ℕ => (d:ℝ) * f d) atTop (𝓝 (2 / Real.log 2)) := by
  obtain ⟨f,h⟩ := Estimate.delayed_profile hN
  exact ⟨f, h.agrees, fun _ _ hk hd _ hr hr' => h.transfer hk hd hr hr',
    h.negativity, h.antitone, h.strict, h.limit⟩

#print axioms E17.chain_sparse_gap
#print axioms E17.chain_sparse_limit
#print axioms E17.Estimate.delayed_compatible
#print axioms E17.Estimate.delayed_profile
#print axioms E17.Estimate.compatible_iff

example {n k : ℕ} {δ : ℝ} (hδ : δ < 1) (h : preparesClosure 4 n k δ) :
    (k:ℝ) ≤ n * (Real.log (10079402/2109375)/(4*Real.log 2)) - Real.log (1-δ)/Real.log 2 :=
  length_four hδ h

example : ∃ R : ℝ, R < Real.log (81/8)/(5*Real.log 2) ∧
    ∀ x δ : ℝ, R < x → δ < 1 →
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, x * n ≤ (k:ℝ) → ¬ preparesClosure 3 n k δ := by
  obtain ⟨R,hR,h⟩ := length_three
  exact ⟨R,hR,fun _ _ hx hδ => h.eventually_impossible hx hδ⟩

#print axioms E17.length_negativity
#print axioms E17.length_three
#print axioms E17.length_four
#print axioms E17.LengthBound.eventually_impossible

example : actual 3 ≤ qutritThreshold ∧ fixedRate sepBlock ≤ qutritThreshold ∧
    qutritThreshold < 0.667970000439 ∧ 0.667970000439 < Real.log (81/8)/(5*Real.log 2) :=
  ⟨explicit_qutrit.1, explicit_qutrit.2, qutrit_threshold_lt, Refine.decimal_improves⟩

example {n k : ℕ} {δ : ℝ} (hδ : δ < 1) (h : preparesClosure 3 n k δ) :
    (k:ℝ) ≤ n * qutritThreshold - Real.log (1-δ)/Real.log 2 :=
  length_qutrit hδ h

example : actual 4 < Real.log (24/5)/(4*Real.log 2) :=
  four_upper.trans_lt four_improves

#print axioms E17.Refine.sharp_star
#print axioms E17.Refine.sweep_gap
#print axioms E17.Refine.speed
#print axioms E17.Refine.sweep_count
#print axioms E17.Refine.aggregate_cost
#print axioms E17.Refine.base_eq
#print axioms E17.Refine.explicit_decay
#print axioms E17.Refine.rate_decimal
#print axioms E17.Refine.decimal_improves
#print axioms E17.explicit_qutrit
#print axioms E17.length_qutrit
#print axioms E17.explicit_sep_score
#print axioms E17.Run.explicit_bell_bound
#print axioms E17.qutrit_threshold_lt
#print axioms E17.four_improves

example {d c : ℕ} (hc : 2 ≤ c) (hd : c < d) :
    fixedRate (Box.frontPrepares d c) = ((c:ℝ)-1)/(d-1) * actual c ∧
    fixedRate (Box.frontPrepares d c) < actual d :=
  ⟨Box.operational_rate hc hd, Box.rate_lt hc hd⟩

example : fixedRate (Box.frontPrepares 3 2) = 1/2 ∧
    fixedRate (Box.frontPrepares 3 2) + 0.0255045858 < actual 3 := by
  rw [Box.binary_rate (by decide : 2 < 3)]
  constructor
  · norm_num
  · change _ < LOCC 3
    push_cast
    linarith only [merged_lower.1]

#print axioms E17.Box.twirl
#print axioms E17.Box.filter_bound
#print axioms E17.Box.split
#print axioms E17.Box.Bound.step
#print axioms E17.Box.Front.average_le
#print axioms E17.Box.collect_adaptive
#print axioms E17.Box.optimum_eq
#print axioms E17.Box.cap
#print axioms E17.Box.Front.converse
#print axioms E17.Box.reverse_transfer
#print axioms E17.Box.upper
#print axioms E17.Box.collect_front
#print axioms E17.Box.fixedRate_eq
#print axioms E17.Box.rate_eq
#print axioms E17.Box.operational_rate
#print axioms E17.Box.rate_lt
#print axioms E17.Box.binary_rate
#print axioms E17.Box.binary_score
#print axioms E17.Box.binary_upper

example {d n k : ℕ} (hd : 2 ≤ d) (δ : ℝ) :
    (∃ S, Run (Fin (2^k)) (copies d n) S ∧ testClose S (bellProj (Fin (2^k))) δ) ↔
      ∃ s, Score k (copies d n) s ∧ (2:ℝ)^k * (1-δ) ≤ s := prepares_iff_block hd

example {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (δ : ℝ) :
    (∃ S, Run (Fin (2^k)) (copies d 1) S ∧ testClose S (bellProj (Fin (2^k))) δ) ↔
      1 - (d:ℝ)/(d-1) / (2:ℝ)^k ≤ δ := single_prepares hd hk

example {δ : ℝ} : prepares 3 1 1 δ ↔ 1/4 ≤ δ := qutrit_single

example {d n k : ℕ} (hd : 2 < d) (hk : n ≤ k) (δ : ℝ) :
    Box.frontPrepares d 2 n k δ ↔ 1 - ((d:ℝ)/(d-1))^n / (2:ℝ)^k ≤ δ := by
  rw [Box.binary_error hd, Box.binary_large hd.le hk]

example (d : ℕ) (hd : 2 ≤ d) :
    fixedRate (ProductRows.ProductBlock d) = fixedRate (sparseBlock d) :=
  (ProductRows.rate hd).trans (sparse_rate hd).symm

#print axioms E17.bellTwirl_mul
#print axioms E17.bellTwirl_close_iff
#print axioms E17.Run.twirl
#print axioms E17.Box.FrontRun.twirl
#print axioms E17.prepares_iff_block
#print axioms E17.Box.frontPrepares_iff
#print axioms E17.Box.binary_greatest
#print axioms E17.Box.binary_output
#print axioms E17.Box.binary_error
#print axioms E17.Box.binary_large
#print axioms E17.ProductRows.diagonal
#print axioms E17.ProductRows.leaf
#print axioms E17.ProductRows.total
#print axioms E17.ProductRows.rate
#print axioms E17.ProductTP.single
#print axioms E17.binary_prepares
#print axioms E17.single_output
#print axioms E17.single_separable
#print axioms E17.single_prepares
#print axioms E17.single_closure
#print axioms E17.qutrit_single

/-- Two copies of the qutrit input give an exact Bell pair under SEP.
The first-operation restriction on LOCC has a positive error floor here. -/
example :
    (∃ (I : Type) (_ : Fintype I) (A B : I → Matrix (Fin 2) (word 3 2) ℂ),
      ProductTP A B ∧ (∀ i, RowSparse (A i)) ∧ (∀ i, RowSparse (B i)) ∧
      (∑ i, act (A i) (B i) (copies 3 2)) = bellProj (Fin 2)) ∧
    ∀ δ : ℝ, Box.frontPrepares 3 2 2 1 δ ↔ 1/8 ≤ δ := by
  refine ⟨sparse_exact_output (k := 1) (by decide : 2 ≤ 3) (by norm_num), ?_⟩
  intro δ
  rw [Box.binary_error (by decide : 2 < 3)]
  norm_num [Box.binaryValue, Box.average]

example (d n : ℕ) (hd : 2 ≤ d) :
    (ProductRows.ProductBlock d n 1 0 ↔ 2 ≤ ((d:ℝ)/(d-1))^n) ∧
    (sparseBlock d n 1 0 ↔ 2 ≤ ((d:ℝ)/(d-1))^n) :=
  ⟨product_one_iff hd, sparse_one_iff hd⟩

example (d : ℕ) (hd : 2 ≤ d) :
    sSup (insert 0 {r : ℝ | 0 ≤ r ∧ ∀ᶠ n : ℕ in atTop, sparseBlock d n ⌊r*n⌋₊ 0}) =
      Real.log ((d:ℝ)/(d-1)) / Real.log 2 := sparse_zero_rate hd

example (d : ℕ) (hd : 2 < d) (M : ℕ → ℕ) (hm : ∀ a : ℝ, 0 < a → a < 1 →
    Tendsto (fun n => (M n:ℝ) * a^n) atTop (𝓝 0)) (hm' : ∀ n, 1 ≤ M n) :
    fixedRate (Box.covered d M) = 1/((d:ℝ)-1) ∧ fixedRate (Box.covered d M) < actual d := by
  rw [Box.cover_rate hd hm hm', ← Box.binary_rate hd]
  exact ⟨rfl, Box.rate_lt le_rfl hd⟩

#print axioms E17.binary_hash
#print axioms E17.design_one
#print axioms E17.design_power
#print axioms E17.Design.condition
#print axioms E17.Sampler.exact
#print axioms E17.sparse_exact
#print axioms E17.sparse_one_iff
#print axioms E17.product_one_iff
#print axioms E17.qutrit_two_exact
#print axioms E17.testClose.eq_bell
#print axioms E17.sparse_exact_output
#print axioms E17.sparse_zero_achievable
#print axioms E17.sparse_zero_rate
#print axioms E17.product_zero_rate
#print axioms E17.Box.filter_average
#print axioms E17.Box.partition
#print axioms E17.Box.score_sum
#print axioms E17.Box.filter_cover
#print axioms E17.Box.covered.bound
#print axioms E17.Box.binary_decay
#print axioms E17.Box.cover_decay
#print axioms E17.Box.cover_impossible
#print axioms E17.Box.cover_rate

/-- An actual two-way protocol beats the best binary first filter.
No claim of optimality for the unrestricted protocol. -/
example : (∃ S, Run (Fin 2) (copies 3 2) S ∧
    ∀ M, M.PosSemidef → (1-M).PosSemidef →
      |(M * (S - bellProj (Fin 2))).trace.re| ≤ (3-2*Real.sqrt 2)/8) ∧
    (3-2*Real.sqrt 2)/8 < 0.021447 ∧ ¬Box.frontPrepares 3 2 2 1 0.021447 :=
  ⟨two_qutrit, two_qutrit_gap⟩

#print axioms E17.Box.complete_filter
#print axioms E17.Two.energy
#print axioms E17.Two.complete
#print axioms E17.Two.pick_round
#print axioms E17.Two.term
#print axioms E17.Two.reply_sum
#print axioms E17.Two.score
#print axioms E17.two_qutrit
#print axioms E17.two_qutrit_gap
