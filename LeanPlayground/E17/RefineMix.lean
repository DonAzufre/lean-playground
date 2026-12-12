module

public import LeanPlayground.E17.RefineOrbit

/-!
# Convergence of the exchange process

Each lazy exchange loses squared norm proportional to the squared difference
of the two exchanged values. For repeated sweeps the total loss per sweep
tends to zero. All differences within an orbit therefore vanish, while each
orbit sum is exactly preserved.
-/

@[expose] public noncomputable section
namespace E17.Refine
open Matrix Filter Topology

variable {m : ℕ}

private def sweep (is : List (Fin m)) : Op (Row m) := (is.map layer).prod

private theorem exch_twice (i : Fin m) (x : Row m) : exch i (exch i x) = x := by
  funext a
  simp [exch]

private def flip (i : Fin m) : Row m ≃ Row m :=
  ⟨exch i, exch i, exch_twice i, exch_twice i⟩

private theorem layer_self (i : Fin m) : (layer i)ᴴ = layer i := by
  ext x y
  have h : exch i y = x ↔ exch i x = y := by
    constructor <;> intro he <;> rw [← he, exch_twice]
  simp [layer, h, eq_comm (a := y) (b := x), apply_ite (star : ℂ → ℂ)]

private theorem sweep_cons (i : Fin m) (is : List (Fin m)) :
    sweep (i :: is) = layer i * sweep is := by simp [sweep]

private theorem sweep_reverse (is : List (Fin m)) : sweep is.reverse = (sweep is)ᴴ := by
  induction is with
  | nil => simp [sweep]
  | cons i is ih =>
    rw [sweep_cons, conjTranspose_mul, layer_self, ← ih]
    simp [sweep]

private theorem sweep_mixer (m : ℕ) :
    (mixer m)ᴴ * mixer m = sweep ((List.finRange m).reverse ++ List.finRange m) := by
  have e (l k : List (Fin m)) : sweep (l ++ k) = sweep l * sweep k := by
    simp [sweep]
  rw [e, sweep_reverse]
  rfl

private theorem layer_apply (i : Fin m) (u : Row m → ℂ) (x : Row m) :
    (layer i *ᵥ u) x = 9999 / 10000 * u x + 1 / 10000 * u (exch i x) := by
  simp [layer, mulVec, dotProduct, add_mul, ite_mul, Finset.sum_add_distrib]

private def energy (u : Row m → ℂ) := ∑ x, ‖u x‖ ^ 2

private theorem loss_pair (a b : ℂ) :
    ‖9999 / 10000 * a + 1 / 10000 * b‖ ^ 2 =
      9999 / 10000 * ‖a‖ ^ 2 + 1 / 10000 * ‖b‖ ^ 2 -
        9999 / 100000000 * ‖a - b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  ring

private theorem loss_layer (i : Fin m) (u : Row m → ℂ) :
    energy u - energy (layer i *ᵥ u) =
      9999 / 100000000 * ∑ x, ‖u x - u (exch i x)‖ ^ 2 := by
  have e : ∑ x, ‖u (exch i x)‖ ^ 2 = energy u :=
    Equiv.sum_comp (flip i) fun x => ‖u x‖ ^ 2
  unfold energy at *
  simp only [layer_apply, loss_pair, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, e]
  ring

private theorem layer_decr (i : Fin m) (u : Row m → ℂ) :
    energy (layer i *ᵥ u) ≤ energy u := by
  rw [← sub_nonneg, loss_layer]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem sweep_decr (is : List (Fin m)) (u : Row m → ℂ) :
    energy (sweep is *ᵥ u) ≤ energy u := by
  induction is with
  | nil => simp [sweep]
  | cons i is ih =>
    rw [sweep_cons, ← mulVec_mulVec]
    exact (layer_decr i _).trans ih

private theorem layer_vanish (i : Fin m) (u : ℕ → Row m → ℂ)
    (hl : Tendsto (fun n => energy (u n) - energy (layer i *ᵥ u n)) atTop (𝓝 0))
    (x : Row m) :
    Tendsto (fun n => u n x - u n (exch i x)) atTop (𝓝 0) := by
  have hu := hl.const_mul (100000000 / 9999 : ℝ)
  simp only [loss_layer, ← mul_assoc,
    show (100000000 / 9999 : ℝ) * (9999 / 100000000) = 1 by norm_num,
    one_mul, mul_zero] at hu
  have hs : Tendsto (fun n => ‖u n x - u n (exch i x)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => sq_nonneg _) (fun n => Finset.single_le_sum
        (f := fun y => ‖u n y - u n (exch i y)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

private theorem sweep_vanish (is : List (Fin m)) (u : ℕ → Row m → ℂ)
    (hl : Tendsto (fun n => energy (u n) - energy (sweep is *ᵥ u n)) atTop (𝓝 0)) :
    (∀ x, Tendsto (fun n => u n x - (sweep is *ᵥ u n) x) atTop (𝓝 0)) ∧
    ∀ i ∈ is, ∀ x, Tendsto (fun n => u n x - u n (exch i x)) atTop (𝓝 0) := by
  induction is with
  | nil => simp [sweep]
  | cons i is ih =>
    let w (n : ℕ) := sweep is *ᵥ u n
    simp only [sweep_cons, ← mulVec_mulVec] at hl ⊢
    have hs : Tendsto (fun n => energy (u n) - energy (w n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
        (fun n => sub_nonneg.mpr (sweep_decr is (u n)))
        (fun n => sub_le_sub_left (layer_decr i (w n)) _)
    have hi : Tendsto (fun n => energy (w n) - energy (layer i *ᵥ w n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
        (fun n => sub_nonneg.mpr (layer_decr i (w n)))
        (fun n => sub_le_sub_right (sweep_decr is (u n)) _)
    obtain ⟨hs', htail⟩ := ih hs
    have hi' := layer_vanish i w hi
    constructor
    · intro x
      have he (n : ℕ) : u n x - (layer i *ᵥ w n) x =
          u n x - w n x + 1 / 10000 * (w n x - w n (exch i x)) := by
        rw [layer_apply]
        ring
      change Tendsto (fun n => u n x - (layer i *ᵥ w n) x) atTop (𝓝 0)
      simp only [he]
      simpa using (hs' x).add ((hi' x).const_mul (1 / 10000 : ℂ))
    · intro j hj x
      rcases List.mem_cons.mp hj with rfl | hj
      · have h := ((hs' x).add (hi' x)).sub (hs' (exch j x))
        simp only [zero_add, sub_zero] at h
        refine h.congr' (Eventually.of_forall fun n => ?_)
        unfold w
        ring
      · exact htail j hj x

private theorem powers_vanish (is : List (Fin m)) (u : Row m → ℂ) :
    ∀ i ∈ is, ∀ x, Tendsto (fun n : ℕ =>
      (sweep is ^ n *ᵥ u) x - (sweep is ^ n *ᵥ u) (exch i x)) atTop (𝓝 0) := by
  let v (n : ℕ) := sweep is ^ n *ᵥ u
  let E (n : ℕ) := energy (v n)
  have succ (n : ℕ) : v (n + 1) = sweep is *ᵥ v n := by
    simp only [v, pow_succ', mulVec_mulVec]
  have dec : Antitone E := by
    apply antitone_nat_of_succ_le
    intro n
    unfold E
    rw [succ]
    exact sweep_decr is (v n)
  have low : BddBelow (Set.range E) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have lim := tendsto_atTop_ciInf dec low
  have h := lim.sub (lim.comp (tendsto_add_atTop_nat 1))
  simp only [Function.comp_apply, E, succ, sub_self] at h
  exact (sweep_vanish is v h).2

private theorem layer_sum
    (i : Fin m) (u : Row m → ℂ) (x : Row m) :
    ∑ y ∈ orbit x, (layer i *ᵥ u) y = ∑ y ∈ orbit x, u y := by
  have he : ∑ y ∈ orbit x, u (exch i y) = ∑ y ∈ orbit x, u y := by
    have h := Equiv.sum_comp (flip i) fun y => if count y = count x then u y else 0
    simp only [flip, Equiv.coe_fn_mk, count_exch] at h
    simpa only [orbit, Finset.sum_filter] using h
  simp only [layer_apply, Finset.sum_add_distrib, ← Finset.mul_sum, he]
  ring

private theorem sweep_sum
    (is : List (Fin m)) (u : Row m → ℂ) (x : Row m) :
    ∑ y ∈ orbit x, (sweep is *ᵥ u) y = ∑ y ∈ orbit x, u y := by
  induction is with
  | nil => simp [sweep]
  | cons i is ih =>
    rw [sweep_cons, ← mulVec_mulVec, layer_sum, ih]

private theorem powers_sum
    (is : List (Fin m)) (n : ℕ) (u : Row m → ℂ) (x : Row m) :
    ∑ y ∈ orbit x, (sweep is ^ n *ᵥ u) y = ∑ y ∈ orbit x, u y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, sweep_sum, ih]

private theorem sweep_limit
    (is : List (Fin m)) (hfull : ∀ i, i ∈ is) (u : Row m → ℂ) (x : Row m) :
    Tendsto (fun n : ℕ => (sweep is ^ n *ᵥ u) x) atTop
      (𝓝 (((orbit x).card : ℂ)⁻¹ * ∑ y ∈ orbit x, u y)) := by
  let v (n : ℕ) := sweep is ^ n *ᵥ u
  have ho : ∀ y ∈ orbit x, Tendsto (fun n => v n x - v n y) atTop (𝓝 0) := by
    intro y hy
    apply orbit_induction x (P := fun z => Tendsto (fun n => v n x - v n z) atTop (𝓝 0))
        _ _ (Finset.mem_filter.mp hy).2
    · simp
    · intro z i h
      have ht := h.add (powers_vanish is u i (hfull i) z)
      simpa only [v, sub_add_sub_cancel, add_zero] using ht
  have hm := tendsto_finsetSum (f := fun y n => v n x - v n y) (a := fun _ => (0 : ℂ))
    (orbit x) ho
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_zero,
    v, powers_sum] at hm
  have pos : 0 < (orbit x).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
  have ne : ((orbit x).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  simpa only [sub_add_cancel, zero_add, inv_mul_cancel_left₀ ne] using
    (hm.add_const (∑ y ∈ orbit x, u y)).const_mul ((orbit x).card : ℂ)⁻¹

theorem mix_limit (m : ℕ) (x y : Row m) :
    Tendsto (fun k : ℕ => (((mixer m)ᴴ * mixer m) ^ (2 ^ k : ℕ)) x y)
      atTop (𝓝 (symProj m x y)) := by
  let is := (List.finRange m).reverse ++ List.finRange m
  have hfull (i : Fin m) : i ∈ is := List.mem_append.mpr (.inr (List.mem_finRange i))
  have h := sweep_limit is hfull (Pi.single y 1) x
  rw [sweep_mixer]
  have hs : ∑ z ∈ orbit x, (Pi.single y 1 : Row m → ℂ) z =
      if count y = count x then 1 else 0 := by
    simp [Pi.single_apply, orbit]
  rw [hs] at h
  simpa only [is, mulVec_single_one, col_apply, symProj, of_apply, mul_ite, mul_one,
    mul_zero, Function.comp_def] using
    h.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))

end E17.Refine
