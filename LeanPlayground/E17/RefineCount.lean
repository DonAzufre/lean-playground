module

public import LeanPlayground.E17.RefineBasic

/-!
# A lower bound on the mass of an empirical type

Counting bijections on each symbol fiber gives the orbit size identity.
For independent samples from the empirical law of a row, that row's
histogram is a mode. There are at most `(m+2)^3` histograms.
-/

@[expose] public noncomputable section
namespace E17.Refine

variable {m : ℕ}

theorem count_le (x : Row m) (a : Qut) : count x a ≤ m+1 := by
  unfold count
  exact (Finset.card_filter_le _ _).trans (by simp [Rep])

theorem count_sum (x : Row m) : ∑ a, count x a = m+1 := by
  unfold count
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [Rep]

theorem count_prod (x : Row m) {M : Type} [CommMonoid M] (f : Qut → M) :
    (∏ i, f (x i)) = ∏ a, (f a) ^ count x a := by
  rw [← Finset.prod_fiberwise' Finset.univ x f]
  simp only [Finset.prod_const, count]


private theorem fiber_card (x : Row m) (a : Qut) :
    Fintype.card {i // x i = a} = count x a := Fintype.card_subtype _

private def shuffle (x : Row m) (σ : Equiv.Perm (Rep m)) : ↥(orbit x) :=
  ⟨x ∘ σ, by
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
    funext a
    rw [← fiber_card, ← fiber_card]
    exact Fintype.card_congr (Equiv.subtypeEquivOfSubtype (p := fun i => x i = a) σ)⟩

private def shufflesEquiv (x : Row m) (y : ↥(orbit x)) :
    {σ : Equiv.Perm (Rep m) // shuffle x σ = y} ≃
      ((a : Qut) → {i // y.val i = a} ≃ {i // x i = a}) where
  toFun σ a := Equiv.subtypeEquiv σ.val (by
    have h : x ∘ σ.val = y.val := congrArg Subtype.val σ.property
    intro i
    rw [← h]
    rfl)
  invFun e := ⟨Equiv.ofFiberEquiv e, Subtype.ext (funext (Equiv.ofFiberEquiv_map e))⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv e := by
    funext a
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

/-- Counting a shuffle by its output row and its bijections on the symbol fibers. -/
theorem orbit_factorial (x : Row m) :
    (orbit x).card * (∏ a, (count x a).factorial) = (m+1).factorial := by
  classical
  have h (y : ↥(orbit x)) : Fintype.card {σ // shuffle x σ = y} =
      ∏ a, (count x a).factorial := by
    have hy : count y.val = count x := (Finset.mem_filter.mp y.property).2
    rw [Fintype.card_congr (shufflesEquiv x y), Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro a _
    have hc : Fintype.card {i // y.val i = a} = Fintype.card {i // x i = a} := by
      rw [fiber_card, fiber_card, hy]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), fiber_card, hy]
  have hs := Fintype.sum_fiberwise (shuffle x) (fun _ => (1 : ℕ))
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, h, Fintype.card_coe,
    Fintype.card_perm, Rep, Fintype.card_option, Fintype.card_fin] using hs

private theorem factorial_up (a b : ℕ) (h : a ≤ b) :
    a^b * a.factorial ≤ a^a * b.factorial := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc
      _ = (a^b * a.factorial) * a := by ring
      _ ≤ (a^a * b.factorial) * (b+1) := Nat.mul_le_mul ih (by omega)
      _ = _ := by ring

private theorem factorial_down (a b c : ℕ) (h : b ≤ a) (hc : a ≤ c) :
    c^b * a.factorial ≤ c^a * b.factorial := by
  induction a, h using Nat.le_induction with
  | base => exact le_rfl
  | succ a hab ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc
      _ = (c^b * a.factorial) * (a+1) := by ring
      _ ≤ (c^a * b.factorial) * c := Nat.mul_le_mul (ih (by omega)) hc
      _ = _ := by ring

private theorem factorial_bound (a b : ℕ) :
    a^b * a.factorial ≤ a^a * b.factorial := by
  rcases le_total a b with h | h
  · exact factorial_up a b h
  · exact factorial_down a b a h le_rfl

/-- Unnormalized mass of one row sampled using the counts of another. -/
private def weight (x y : Row m) := ∏ i, count x (y i)

private theorem heaviest (x y : Row m) :
    (orbit y).card * weight x y ≤ (orbit x).card * weight x x := by
  have h : weight x y * (∏ a, (count x a).factorial) ≤
      weight x x * (∏ a, (count y a).factorial) := by
    unfold weight
    rw [count_prod y (count x), count_prod x (count x), ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun _ _ => factorial_bound _ _
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (m+1))
  calc
    _ = ((orbit y).card * (orbit x).card) * (weight x y * ∏ a, (count x a).factorial) := by
      rw [← orbit_factorial x]
      ring
    _ ≤ ((orbit y).card * (orbit x).card) * (weight x x * ∏ a, (count y a).factorial) :=
      Nat.mul_le_mul_left _ h
    _ = _ := by rw [← orbit_factorial y]; ring

private def tag (x : Row m) (a : Qut) : Fin (m+2) :=
  ⟨count x a, Nat.lt_succ_of_le (count_le x a)⟩

private theorem tag_eq (x y : Row m) : tag x = tag y ↔ count x = count y := by
  constructor
  · exact fun h => funext fun a => congrArg Fin.val (congrFun h a)
  · exact fun h => funext fun a => Fin.ext (congrFun h a)

private theorem tag_bound (x : Row m) (t : Qut → Fin (m+2)) :
    (∑ y : Row m with tag y = t, weight x y) ≤ (orbit x).card * weight x x := by
  by_cases ht : ∃ y, tag y = t
  · obtain ⟨y, rfl⟩ := ht
    simp only [tag_eq]
    calc
      _ = ∑ _ ∈ orbit y, weight x y := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have h := (Finset.mem_filter.mp hz).2
        unfold weight
        rw [count_prod z (count x), count_prod y (count x), h]
      _ = (orbit y).card * weight x y := by simp
      _ ≤ _ := heaviest x y
  · push Not at ht
    simp [ht]

private theorem type_nat (x : Row m) : (m+1)^(m+1) ≤ (m+2)^3 * (orbit x).card * weight x x := by
  calc
    _ = ∏ _ : Rep m, ∑ a, count x a := by simp [count_sum, Rep]
    _ = ∑ y : Row m, weight x y := Fintype.prod_sum (κ := fun _ : Rep m => Qut) (fun _ => count x)
    _ = ∑ t, ∑ y : Row m with tag y = t, weight x y :=
      (Finset.sum_fiberwise Finset.univ tag _).symm
    _ ≤ ∑ _ : Qut → Fin (m+2), (orbit x).card * weight x x :=
      Finset.sum_le_sum (fun t _ => tag_bound x t)
    _ = _ := by simp [Qut, mul_assoc]

theorem type_mass (x : Row m) :
    1 ≤ ((m : ℝ)+2)^3 * (orbit x).card * (∏ i, ((count x (x i) : ℝ) / ((m : ℝ)+1))) := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    show Fintype.card (Rep m) = m+1 by simp [Rep],
    ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  have h := type_nat x
  unfold weight at h
  exact_mod_cast h

end E17.Refine
