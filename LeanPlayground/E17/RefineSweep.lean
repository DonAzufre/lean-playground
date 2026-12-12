module

public import LeanPlayground.E17.RefineMix

/-!
# Quantitative contraction of a deterministic sweep

The energy lost in each layer is 9999 times the squared displacement.
Accumulating displacements controls the difference between the exchange
gradient at the input and at the time each layer is applied. A Poincaré
bound for the input then forces a uniform loss over a full sweep.
-/

@[expose] public noncomputable section
namespace E17.Refine

open Matrix

variable {m : ℕ}

private theorem weighted_square (a b : ℂ) {k : ℝ} (hk : 0 ≤ k) :
    k * ‖a + b‖^2 ≤ (k+1) * ‖a‖^2 + k * (k+1) * ‖b‖^2 := by
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2) hk
  linarith only [h, sq_nonneg (‖a‖ - k * ‖b‖)]

private theorem weighted_drift (u v w : Row m → ℂ) {k : ℝ} (hk : 0 ≤ k) :
    k * energy (u-w) ≤ (k+1) * energy (u-v) + k * (k+1) * energy (v-w) := by
  simp only [energy, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  simpa only [sub_add_sub_cancel] using weighted_square (u x - v x) (v x - w x) hk

private theorem layer_drift (i : Fin m) (u : Row m → ℂ) :
    9999 * energy (u - layer i *ᵥ u) = energy u - energy (layer i *ᵥ u) := by
  rw [loss_layer]
  have he (x : Row m) : (u - layer i *ᵥ u) x = (1/10000:ℂ) * (u x - u (exch i x)) := by
    rw [Pi.sub_apply, layer_apply]
    ring
  simp only [energy, he, norm_mul, norm_div, norm_one, mul_pow, ← Finset.mul_sum]
  norm_num
  ring

/-- Cauchy–Schwarz for the accumulated displacement, with the sum of
squared increments expressed as a telescoping difference of energies. -/
private theorem sweep_drift (l : List (Fin m)) (u : Row m → ℂ) :
    9999 * energy (u - sweep l *ᵥ u) ≤
      (l.length:ℝ) * (energy u - energy (sweep l *ᵥ u)) := by
  induction l with
  | nil => simp [sweep, energy]
  | cons i l ih =>
    rw [sweep_cons, ← Matrix.mulVec_mulVec, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases (Nat.zero_le l.length).eq_or_lt with hl|hl
    · have hn : l = [] := List.eq_nil_of_length_eq_zero hl.symm
      subst l
      simpa [sweep] using (layer_drift i u).le
    let v := sweep l *ᵥ u
    have hk : 0 < (l.length:ℝ) := Nat.cast_pos.mpr hl
    have h := weighted_drift u v (layer i *ᵥ v) hk.le
    apply le_of_mul_le_mul_left _ hk
    have h₁ := mul_le_mul_of_nonneg_left ih (show 0 ≤ (l.length:ℝ)+1 by positivity)
    have h₂ := congrArg ((l.length:ℝ) * (l.length+1:ℝ) * ·) (layer_drift i v)
    dsimp only [v] at h h₂
    linarith only [h, h₁, h₂]

private def gradient (i : Fin m) (u : Row m → ℂ) :=
  ∑ x, ‖u x - u (exch i x)‖^2

private theorem gradient_compare (i : Fin m) (u v : Row m → ℂ) :
    gradient i u ≤ 5/4 * gradient i v + 20 * energy (u-v) := by
  have point (x : Row m) : ‖u x - u (exch i x)‖^2 ≤
      5/4 * ‖v x - v (exch i x)‖^2 + 10 * ‖(u-v) x‖^2 + 10 * ‖(u-v) (exch i x)‖^2 := by
    have h := weighted_square (v x - v (exch i x))
      ((u-v) x + -((u-v) (exch i x))) (show (0:ℝ) ≤ 4 by norm_num)
    have h' := weighted_square ((u-v) x) (-((u-v) (exch i x))) (show (0:ℝ) ≤ 1 by norm_num)
    rw [show v x - v (exch i x) + ((u-v) x + -((u-v) (exch i x))) =
      u x - u (exch i x) by simp only [Pi.sub_apply]; ring] at h
    rw [norm_neg] at h'
    linarith only [h, h']
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => point x
  have he : ∑ x, ‖(u-v) (exch i x)‖^2 = energy (u-v) :=
    (flip i).sum_comp fun x => ‖(u-v) x‖^2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, he] at hs
  unfold gradient
  unfold energy at *
  linarith only [hs]

private theorem gradient_total (l : List (Fin m)) (hl : l.Nodup)
    (hs : l.length ≤ 1024) (u : Row m → ℂ) :
    ∑ i ∈ l.toFinset, gradient i u ≤
      (12600 + 3 * (l.length:ℝ)) * (energy u - energy (sweep l *ᵥ u)) := by
  induction l with
  | nil => simp [sweep]
  | cons i l ih =>
    obtain ⟨hne, ht⟩ := List.nodup_cons.mp hl
    have hk : l.length ≤ 1024 := (Nat.le_succ _).trans hs
    let v := sweep l *ᵥ u
    have h₀ : 0 ≤ energy u - energy v := sub_nonneg.mpr (sweep_decr l u)
    have h₁ : 20 * energy (u-v) ≤ 3 * (energy u - energy v) := by
      have hd : 9999 * energy (u-v) ≤ 1024 * (energy u - energy v) :=
        (sweep_drift l u).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h₀)
      linarith only [hd, h₀]
    have h₂ : 5/4 * gradient i v ≤ 12600 * (energy v - energy (layer i *ᵥ v)) := by
      have hd := loss_layer i v
      change energy v - energy (layer i *ᵥ v) = 9999 / 100000000 * gradient i v at hd
      linarith only [hd, layer_decr i v]
    have h₃ := mul_nonneg (show 0 ≤ (l.length:ℝ)+1 by positivity)
      (sub_nonneg.mpr (layer_decr i v))
    rw [List.toFinset_cons, Finset.sum_insert (by simpa), List.length_cons,
      Nat.cast_add, Nat.cast_one, sweep_cons, ← Matrix.mulVec_mulVec]
    have hc := gradient_compare i u v
    dsimp only [v] at h₁ h₂ h₃ hc
    linarith only [ih ht hk, hc, h₁, h₂, h₃]

private theorem one_pass (l : List (Fin m)) (hl : l.Nodup) (hs : l.length ≤ 1024)
    (hf : l.toFinset = Finset.univ) (u : Row m → ℂ)
    (h : energy u ≤ 1/2 * ∑ i : Fin m, ∑ x, ‖u x-u (exch i x)‖^2) :
    energy (sweep l *ᵥ u) ≤ (1-1/7875) * energy u := by
  have ht := gradient_total l hl hs u
  rw [hf] at ht
  have hc : 12600 + 3 * (l.length:ℝ) ≤ 15750 := by
    have : (l.length:ℝ) ≤ 1024 := by exact_mod_cast hs
    linarith
  have he := ht.trans (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (sweep_decr l u)))
  unfold gradient at he
  linarith only [h, he]

/-- Both the forward and the reverse pass contract each vector of zero
orbit means. The intermediate vector has the same orbit sums. -/
theorem sweep_gap {m : ℕ} (hm : m ≤ 1024)
    (hp : ∀ u : Row m → ℂ, (∀ x, ∑ y ∈ orbit x, u y = 0) →
      energy u ≤ 1/2 * ∑ i : Fin m, ∑ x, ‖u x-u (exch i x)‖^2)
    (u : Row m → ℂ) (h : ∀ x, ∑ y ∈ orbit x, u y = 0) :
    energy (((mixer m)ᴴ * mixer m) *ᵥ u) ≤ (1-1/4000) * energy u := by
  have hf := one_pass (List.finRange m) (List.nodup_finRange m)
    (by simpa using hm) (List.toFinset_finRange m) u (hp u h)
  have hr := one_pass (List.finRange m).reverse (by simpa using (List.nodup_finRange m))
    (by simpa using hm) (by simp) (sweep (List.finRange m) *ᵥ u)
    (hp _ fun x => by rw [sweep_sum, h])
  rw [sweep_reverse] at hr
  rw [← Matrix.mulVec_mulVec]
  change energy ((sweep (List.finRange m))ᴴ *ᵥ sweep (List.finRange m) *ᵥ u) ≤ _
  have hu : 0 ≤ energy u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hf, hr, hu]

end E17.Refine
