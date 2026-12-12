module

public import LeanPlayground.E17.MergeBounds

/-!
# A uniform lower bound approaching the certified limit lower bound

The scaled rates (d−1)D_d are nondecreasing. A certificate u ≤ D_i
therefore gives (i−1)u ≤ (d−1)D_d for all d ≥ i. To compare this with
a target B/(d−13/14), it suffices to check one rational inequality
at the end of each interval. Four extra intermediate dimensions fill
the intervals where the original sequence was too sparse.
-/

@[expose] public noncomputable section
namespace E17
namespace Estimate

private theorem cert7 (h : Transition) : 0.17923909602010594149820 ≤ D 7 := by
  apply certify h 16 0.0000586337469721507900000 0.816472643449870012 0.004420925505372179
    0.016455197743 0.00005863546599748837989238712 (cert5 h) <;> norm_num [poly]

private theorem cert14 (h : Transition) : 0.08311810001937634139130 ≤ D 14 := by
  apply certify h 20 0.0000105911899050750920000 0.784460386335275176 0.002018299922924002
    0.004840692639 0.00001059124599212291408159533 (cert9 h) <;> norm_num [poly]

private theorem cert28 (h : Transition) : 0.04009079381091671356690 ≤ D 28 := by
  apply certify h 23 0.0000019683645214735643000 0.769799601295270641 0.000895503370471751
    0.028376183592 0.00000196836645870555111748569 (cert17 h) <;> norm_num [poly]

private theorem cert20000000 (h : Transition) : 0.00000005419344002985932 ≤ D 20000000 := by
  apply certify h 83 0.0000000000000000015243864 0.465560534020368334 0.000000001092694291
    0.019060403167 0.00000000000000000152438640001 (cert4334933 h) <;> norm_num [poly]

private def covered (i : ℕ) : Prop :=
  ∀ d : ℕ, i ≤ d → 1.0838687468 / ((d:ℝ)-13/14) < LOCC d

private theorem lift_lower {i d : ℕ} {u : ℝ} (hc : u ≤ D i) (hi : 2 ≤ i) (hid : i ≤ d)
    (hgap : ((d:ℝ)-1) * (1.0838687468 - ((i:ℝ)-1)*u) < ((i:ℝ)-1)*u / 14) :
    1.0838687468 / ((d:ℝ)-13/14) < LOCC d := by
  have hi' : 2 ≤ (i:ℝ) := by exact_mod_cast hi
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hi.trans hid
  have h : ((i:ℝ)-1)*u ≤ ((d:ℝ)-1)*D d :=
    (mul_le_mul_of_nonneg_left hc (by linarith)).trans (distill_monotone hi (hi.trans hid) hid)
  rw [LOCC_eq (hi.trans hid)]
  refine lt_of_lt_of_le ?_ ((div_le_iff₀ (by linarith : (0:ℝ) < d-1)).mpr
    (show ((i:ℝ)-1)*u ≤ D d * (d-1) by rwa [mul_comm (D d)]))
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith only [hgap]

private theorem interval {i j : ℕ} {u : ℝ} (hc : u ≤ D i) (hi : 2 ≤ i)
    (hs : ((i:ℝ)-1)*u ≤ 1.0838687468)
    (hgap : ((j:ℝ)-2) * (1.0838687468 - ((i:ℝ)-1)*u) < ((i:ℝ)-1)*u / 14)
    (next : covered j) : covered i := by
  intro d hid
  rcases lt_or_ge d j with h | h
  · have h' : (d:ℝ)+1 ≤ j := by exact_mod_cast h
    exact lift_lower hc hi hid ((mul_le_mul_of_nonneg_right
      (by linarith : (d:ℝ)-1 ≤ j-2) (sub_nonneg.mpr hs)).trans_lt hgap)
  · exact next d h

private theorem tail (h : Transition) : covered 137619828 := by
  intro d hd
  apply lift_lower (cert137619828 h) (by decide) hd
  have hd' : 137619828 ≤ (d:ℝ) := by exact_mod_cast hd
  norm_num
  linarith

private theorem uniform (h : Transition) : covered 3 := by
  have h4 := level_four h
  rw [LOCC_eq (by decide : 2 ≤ 4)] at h4
  apply interval (j := 4) (cert3 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 5) h4.le (by decide) (by norm_num) (by norm_num)
  apply interval (j := 7) (cert5 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 9) (cert7 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 14) (cert9 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 17) (cert14 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 28) (cert17 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 34) (cert28 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 70) (cert34 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 145) (cert70 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 303) (cert145 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 636) (cert303 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 1338) (cert636 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 2822) (cert1338 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 5967) (cert2822 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 12660) (cert5967 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 27048) (cert12660 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 58657) (cert27048 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 131585) (cert58657 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 319035) (cert131585 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 926624) (cert319035 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 4334933) (cert926624 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 20000000) (cert4334933 h) (by decide) (by norm_num) (by norm_num)
  apply interval (j := 137619828) (cert20000000 h) (by decide) (by norm_num) (by norm_num)
  exact tail h

end Estimate

/-- A lower bound with the same leading coefficient as the limit certificate. -/
theorem merged_envelope {d : ℕ} (hd : 3 ≤ d) :
    1.0838687468 / ((d:ℝ)-13/14) < LOCC d :=
  Estimate.uniform Merge.transition d hd

theorem merged_envelope_stronger {d : ℕ} (hd : 5 ≤ d) :
    1.0640447805 / ((d:ℝ)-1) < 1.0838687468 / ((d:ℝ)-13/14) := by
  have hd' : 5 ≤ (d:ℝ) := by exact_mod_cast hd
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem merged_scaled {d : ℕ} (hd : 3 ≤ d) : 1.0838687468 < (d:ℝ) * LOCC d := by
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  rw [mul_comm, ← div_lt_iff₀ (by linarith : 0 < (d:ℝ))]
  exact (div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)).trans
    (merged_envelope hd)

end E17
