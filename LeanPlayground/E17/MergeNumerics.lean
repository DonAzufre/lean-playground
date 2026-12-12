module

public import LeanPlayground.E17.MergeImplication

/-!
# Rational certificates for coherent compression at non-dyadic costs

Each step supplies two lower bounds for square roots and two upper
bounds for logarithms. To verify the latter we factor out a power of two
and compare the remaining ratio with a power of a Taylor polynomial.
Every decimal below denotes a rational, checked by kernel reduction.
-/

@[expose] public noncomputable section
namespace E17.Estimate

private def poly (x : ℝ) := 1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120

private theorem poly_le_exp {x : ℝ} (hx : 0 ≤ x) : poly x ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

private theorem cost_cert {d w : ℕ} {r x y : ℝ} (hd : 2 < d)
    (hr : 0 < r) (hr1 : r < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : (d : ℝ) - 2 ≤ 2 ^ w * poly x ^ 16 * r) (he' : 1 ≤ poly y * (1-r)) :
    mergeCost d r ≤ r*w + (r*16*x + (1-r)*y) / 0.6931471803 := by
  have hd' : 2 < (d : ℝ) := by exact_mod_cast hd
  have ht := sub_pos.mpr hd'
  have hp := sub_pos.mpr hr1
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hx' : Real.log (((d : ℝ)-2)/r) ≤ w * Real.log 2 + 16*x := by
    have he1 : ((d : ℝ)-2)/r ≤ 2^w * Real.exp x ^ 16 := by
      apply (div_le_iff₀ hr).mpr
      exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold poly; positivity) (poly_le_exp hx) 16)
        (by positivity)) hr.le)
    have h := Real.log_le_log (by positivity) he1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_exp, Nat.cast_ofNat] at h
    exact h
  have hy' : -Real.log (1-r) ≤ y := by
    have he2 : (1-r)⁻¹ ≤ Real.exp y := by
      rw [← one_div, div_le_iff₀ hp]
      exact he'.trans (mul_le_mul_of_nonneg_right (poly_le_exp hy) hp.le)
    have h := Real.log_le_log (inv_pos.mpr hp) he2
    rwa [Real.log_inv, Real.log_exp] at h
  unfold mergeCost
  calc
    _ ≤ (r * (w * Real.log 2 + 16*x) + (1-r)*y) / Real.log 2 := by
      rw [sub_eq_add_neg, ← mul_neg]
      exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hx' hr.le)
        (mul_le_mul_of_nonneg_left hy' hp.le)) h₂.le
    _ = r*w + (r*16*x + (1-r)*y) / Real.log 2 := by field_simp; ring
    _ ≤ _ := add_le_add le_rfl
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) Real.log_two_gt_d9.le)

private theorem certify_step {d k : ℕ} {u v : ℝ}
    (w : ℕ) (r a b x y : ℝ)
    (hk : 2 ≤ k) (hd : k < d) (hr : 0 < r) (hr1 : r < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : (d : ℝ)-2 ≤ 2^w * poly x ^ 16 * r) (he' : 1 ≤ poly y * (1-r))
    (ha : a^2 ≤ (((k : ℝ)-1)/(d-1))*(1-r))
    (hb : b^2 ≤ (1-((k : ℝ)-1)/(d-1))*r)
    (hp : 0 ≤ a+b) (hu' : 0 ≤ u)
    (hv : v ≤ (a+b)^2*u - (r*w + (r*16*x + (1-r)*y)/0.6931471803)) :
    v ≤ keepProb d k r * u - mergeCost d r := by
  have hc := cost_cert (hk.trans_lt hd) hr hr1 hx hy he he'
  have hs : (a+b)^2 ≤ keepProb d k r := by
    apply pow_le_pow_left₀ hp _ 2
    exact add_le_add (Real.le_sqrt_of_sq_le ha) (Real.le_sqrt_of_sq_le hb)
  exact hv.trans (sub_le_sub (mul_le_mul_of_nonneg_right hs hu') hc)

private theorem certify (h : Transition) {d k : ℕ} {u v : ℝ}
    (w : ℕ) (r a b x y : ℝ) (hu : u ≤ D k)
    (hk : 2 ≤ k) (hd : k < d) (hr : 0 < r) (hr1 : r < 1)
    (hr2 : r < ((d : ℝ)-2)/(d-1)) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : (d : ℝ)-2 ≤ 2^w * poly x ^ 16 * r) (he' : 1 ≤ poly y * (1-r))
    (ha : a^2 ≤ (((k : ℝ)-1)/(d-1))*(1-r))
    (hb : b^2 ≤ (1-((k : ℝ)-1)/(d-1))*r)
    (hp : 0 ≤ a+b) (hu' : 0 ≤ u)
    (hv : v ≤ (a+b)^2*u - (r*w + (r*16*x + (1-r)*y)/0.6931471803)) :
    v ≤ D d := by
  have h₁ := certify_step w r a b x y hk hd hr hr1 hx hy he he' ha hb hp hu' hv
  have hp' : 0 ≤ keepProb d k r := sq_nonneg _
  exact h₁.trans ((sub_le_sub (mul_le_mul_of_nonneg_left hu hp') le_rfl).trans (h d k hk hd r hr hr2))

/-- A concrete value of the scalar qutrit objective before applying the rate transition. -/
theorem qutrit_certificate : 0.52550458580977127426357 ≤
    keepProb 3 2 0.0038444960568841304 - mergeCost 3 0.0038444960568841304 := by
  rw [← mul_one (keepProb _ _ _)]
  apply certify_step 8 0.0038444960568841304 0.705746237660221561 0.043843449093816344
    0.000995956552 0.00385190512737426118191743649 <;> norm_num [poly]

private theorem cert3 (h : Transition) : 0.52550458580977127426357 ≤ D 3 := by
  have ht := h 3 2 (by decide) (by decide) 0.0038444960568841304 (by norm_num) (by norm_num)
  rw [distill_two, mul_one] at ht
  exact qutrit_certificate.trans ht

/-- An additional branch of the comparison, from dimension four to three. -/
theorem level_four (h : Transition) : 0.3546815935 < LOCC 4 := by
  rw [LOCC_eq (by decide : 2 ≤ 4)]
  refine lt_of_lt_of_le (by norm_num : (0.3546815935:ℝ) < 0.35468159358603523224728) ?_
  apply certify h 12 0.0003930763034845225 0.816336092426199777 0.011446634199398565
    0.013555488906 0.00039315357822527944703814571 (cert3 h) <;> norm_num [poly]

private theorem cert5 (h : Transition) : 0.26753691103758286764095 ≤ D 5 := by
  apply certify h 12 0.0004209514749287327000000 0.706957936699585850 0.014507781962256199
    0.034614944656 0.00042104009987292834748068878 (cert3 h) <;> norm_num [poly]

private theorem cert9 (h : Transition) : 0.13474506341959718241115 ≤ D 9 := by
  apply certify h 16 0.0000638211320210084500000 0.707084216648900667 0.005648943796012155
    0.032186341239 0.00006382316867610955510195389 (cert5 h) <;> norm_num [poly]

private theorem cert17 (h : Transition) : 0.06757939192723755158739 ≤ D 17 := by
  apply certify h 20 0.0000109174788439259570000 0.707102921264350340 0.002336394534740008
    0.016890754967 0.00001091753844003187066371945 (cert9 h) <;> norm_num [poly]

private theorem cert34 (h : Transition) : 0.03281054927646067287632 ≤ D 34 := by
  apply certify h 23 0.0000019909566509677080000 0.696309930660312518 0.001012741001118746
    0.040640378481 0.00000199095863292453167679241 (cert17 h) <;> norm_num [poly]

private theorem cert70 (h : Transition) : 0.01570125366425350918211 ≤ D 70 := by
  apply certify h 27 0.0000003548914998491618000 0.691563952093007861 0.000430303128654669
    0.022249222415 0.00000035489156282316503188656 (cert34 h) <;> norm_num [poly]

private theorem cert145 (h : Transition) : 0.00752540612201887159875 ≤ D 145 := by
  apply certify h 31 0.0000000637676206938579300 0.692218633172604230 0.000182242427674561
    0.002706395071 0.00000006376762272701274091084 (cert70 h) <;> norm_num [poly]

private theorem cert303 (h : Transition) : 0.00358866475891485191105 ≤ D 303 := by
  apply certify h 34 0.0000000118233563158326820 0.690522401095976957 0.000078649408537192
    0.024580939930 0.00000001182335638572855983651 (cert145 h) <;> norm_num [poly]

private theorem cert636 (h : Transition) : 0.00170681625098998250458 ≤ D 636 := by
  apply certify h 38 0.0000000022177558201773470 0.689630734615532234 0.000034102963321009
    0.002451633594 0.00000000221775582263656744261 (cert303 h) <;> norm_num [poly]

private theorem cert1338 (h : Transition) : 0.00081065885993046975754 ≤ D 1338 := by
  apply certify h 41 0.0000000004212447365042145 0.689161740133046250 0.000014872024633470
    0.022888005037 0.00000000042124473659293806405 (cert636 h) <;> norm_num [poly]

private theorem cert2822 (h : Transition) : 0.00038421157067385996943 ≤ D 2822 := by
  apply certify h 44 0.0000000000809641865477347 0.688436932035831291 0.000006526222644475
    0.042689401242 0.00000000008096418655101229976 (cert1338 h) <;> norm_num [poly]

private theorem cert5967 (h : Transition) : 0.00018167369062810868760 ≤ D 5967 := by
  apply certify h 48 0.0000000000156854210373334 0.687638079262328385 0.000002875522636470
    0.018805568697 0.00000000001568542103745641622 (cert2822 h) <;> norm_num [poly]

private theorem cert12660 (h : Transition) : 0.00008562028511208173066 ≤ D 12660 := by
  apply certify h 51 0.0000000000030556179620059 0.686502186156906825 0.000001271042989827
    0.038098610114 0.00000000000305561796201056841 (cert5967 h) <;> norm_num [poly]

private theorem cert27048 (h : Transition) : 0.00004007350383237280470 ≤ D 27048 := by
  apply certify h 55 0.0000000000005961480366227 0.684132385264446681 0.000000563141746037
    0.014405427719 0.00000000000059614803662287770 (cert12660 h) <;> norm_num [poly]

private theorem cert58657 (h : Transition) : 0.00001847839004245033380 ≤ D 58657 := by
  apply certify h 58 0.0000000000001153406648452 0.679052463128839134 0.000000249310392140
    0.035486123259 0.00000000000011534066484520666 (cert27048 h) <;> norm_num [poly]

private theorem cert131585 (h : Transition) : 0.00000823708520878928906 ≤ D 131585 := by
  apply certify h 62 0.0000000000000216670610425 0.667658956721365878 0.000000109583612468
    0.017203195471 0.00000000000002166706104250024 (cert58657 h) <;> norm_num [poly]

private theorem cert319035 (h : Transition) : 0.00000339734541653929892 ≤ D 319035 := by
  apply certify h 66 0.0000000000000037512996845 0.642218863434176807 0.000000046947786198
    0.008875621272 0.00000000000000375129968450001 (cert131585 h) <;> norm_num [poly]

private theorem cert926624 (h : Transition) : 0.00000116969763445045513 ≤ D 926624 := by
  apply certify h 70 0.0000000000000005229817876 0.586768710017630273 0.000000018518111556
    0.025373961797 0.00000000000000052298178760001 (cert319035 h) <;> norm_num [poly]

private theorem cert4334933 (h : Transition) : 0.00000025003131396382589 ≤ D 4334933 := by
  apply certify h 76 0.0000000000000000392425963 0.462338855119147587 0.000000005554656436
    0.023737462843 0.00000000000000003924259630001 (cert926624 h) <;> norm_num [poly]

private theorem cert137619828 (h : Transition) : 0.00000000787581826279208 ≤ D 137619828 := by
  apply certify h 88 0.0000000000000000002414182 0.177480498904879391 0.000000000483542851
    0.038175620112 0.00000000000000000024141820001 (cert4334933 h) <;> norm_num [poly]

/-- Numerical consequences of the single compression inequality. -/
theorem optimized (h : Transition) :
    0.5255045858 < LOCC 3 ∧ 1.0838687468 < L := by
  constructor
  · rw [LOCC_eq (by decide : 2 ≤ 3)]
    exact lt_of_lt_of_le (by norm_num) (cert3 h)
  · have hL := scaled_le_limit (by decide : 2 ≤ 137619828)
    norm_num at hL
    linarith only [hL, cert137619828 h]

end E17.Estimate
