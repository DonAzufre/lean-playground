module

public import LeanPlayground.E17.Sparse

/-!
# Sampling a single antisymmetric pair

Take a uniformly distributed ordered pair of distinct coordinates. With
probability 2/d, orient it independently for each output index using a
fair bit. Otherwise keep the initial orientation throughout. Each sign is
the parity of the corresponding orientation change.
-/

@[expose] public noncomputable section
namespace E17

namespace SparseSample

private abbrev Edge (d : ℕ) := {z : Fin d × Fin d // z.1 ≠ z.2}
private abbrev Ω (d : ℕ) (O : Type) := Bool × (O → Bool) × Edge d

variable {d : ℕ} {O : Type}

private def left (e : Edge d) (b : Bool) := if b then e.val.2 else e.val.1
private def right (e : Edge d) (b : Bool) := if b then e.val.1 else e.val.2
private def sign (b : Bool) : ℂ := if b then -1 else 1

private theorem signed_entry (e : Edge d) (b c : Bool) :
    sign b * rho d (left e b, right e b) (left e c, right e c) * star (sign c) =
      (((d:ℝ) * (d-1))⁻¹ : ℝ) := by
  have h := e.property
  cases b <;> cases c <;>
    simp [sign, left, right, rho, wedge, h, Ne.symm h]

private theorem sum_edges (f : Fin d → Fin d → ℝ) :
    (∑ e : Edge d, f e.val.1 e.val.2) =
      ∑ x : Fin d, ∑ y : Fin d, if x = y then 0 else f x y := by
  rw [← Fintype.sum_prod_type (fun z : Fin d × Fin d => if z.1 = z.2 then 0 else f z.1 z.2)]
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro z hz
    have h : z.1 = z.2 := by
      by_contra hn
      exact hz ⟨⟨z,hn⟩,rfl⟩
    exact ite_eq_left h
  · intro e
    exact (ite_eq_right e.property).symm

private theorem total_edges (d : ℕ) :
    (∑ _ : Edge d, (1 : ℝ)) = (d:ℝ) * (d-1) := by
  rw [sum_edges (fun _ _ : Fin d => (1 : ℝ))]
  have h (x : Fin d) : (∑ y : Fin d, if x = y then (0:ℝ) else 1) = (d:ℝ) - 1 := by
    have h' (y : Fin d) : (if x = y then (0:ℝ) else 1) = 1 - (if x = y then 1 else 0) := by
      split <;> simp
    simp [h', Finset.sum_sub_distrib]
  simp [h]
  ring

private def hit (u v : Fin d) (p q : Bool) : ℝ :=
  ∑ e : Edge d, if left e p = u ∧ right e q = v then 1 else 0

private theorem hit_same (u v : Fin d) (p : Bool) :
    hit u v p p = if u = v then 0 else 1 := by
  cases p
  · simp only [hit, left, right, Bool.false_eq_true, ite_false]
    rw [sum_edges (fun x y => if x = u ∧ y = v then 1 else 0)]
    have h (x y : Fin d) :
        (if x = y then 0 else if x = u ∧ y = v then (1:ℝ) else 0) =
        if x = u then if y = v then (if x = y then 0 else 1) else 0 else 0 := by
      grind
    simp [h, Finset.sum_ite_irrel]
  · simp only [hit, left, right, ite_true]
    rw [sum_edges (fun x y => if y = u ∧ x = v then 1 else 0)]
    have h (x y : Fin d) :
        (if x = y then 0 else if y = u ∧ x = v then (1:ℝ) else 0) =
        if x = v then if y = u then (if x = y then 0 else 1) else 0 else 0 := by
      grind
    simp [h, Finset.sum_ite_irrel]
    simp [eq_comm]

private theorem hit_cross (u v : Fin d) (p : Bool) :
    hit u v p (!p) = if u = v then (d:ℝ) - 1 else 0 := by
  have h : (∑ x : Fin d, ∑ y : Fin d, if x = y then 0 else
      if x = u ∧ x = v then (1:ℝ) else 0) = if u = v then (d:ℝ) - 1 else 0 := by
    have h' (x y : Fin d) :
        (if x = y then 0 else if x = u ∧ x = v then (1:ℝ) else 0) =
        if x = u then if x = v then 1 - (if x = y then 1 else 0) else 0 else 0 := by
      grind
    simp [h', Finset.sum_ite_irrel, Finset.sum_sub_distrib]
  cases p
  · simp only [hit, left, right, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    rw [sum_edges (fun x _ => if x = u ∧ x = v then 1 else 0)]
    exact h
  · simp only [hit, left, right, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [sum_edges (fun _ y => if y = u ∧ y = v then 1 else 0), Finset.sum_comm]
    simpa only [eq_comm] using h

variable [Fintype O] [DecidableEq O]

private theorem balanced {i j : O} (hij : i ≠ j) (u v : Fin d) :
    2 * (∑ b : O → Bool, hit u v (b i) (b j)) =
      (Fintype.card (O → Bool) : ℝ) * ((if u = v then 0 else 1) +
          (if u = v then (d:ℝ)-1 else 0)) := by
  let flip : (O → Bool) → (O → Bool) := fun b t => if t = j then !b t else b t
  have hf : Function.Involutive flip := by
    intro b
    funext t
    by_cases h : t = j <;> simp [flip, h]
  have he := Equiv.sum_comp (hf.toPerm flip) (fun b => hit u v (b i) (b j))
  change ∑ b : O → Bool, hit u v (flip b i) (flip b j) = _ at he
  rw [two_mul]
  have hp (b : O → Bool) : hit u v (b i) (b j) + hit u v (flip b i) (flip b j) =
      (if u = v then 0 else 1) + (if u = v then (d:ℝ)-1 else 0) := by
    simp only [flip, hij, ite_false, ite_true]
    cases h : b j <;> cases k : b i
    · exact congrArg₂ (· + ·) (hit_same u v false) (hit_cross u v false)
    · exact (congrArg₂ (· + ·) (hit_cross u v true) (hit_same u v true)).trans (add_comm _ _)
    · exact (congrArg₂ (· + ·) (hit_cross u v false) (hit_same u v false)).trans (add_comm _ _)
    · exact congrArg₂ (· + ·) (hit_same u v true) (hit_cross u v true)
  have he' := congrArg (fun t : ℝ => (∑ b : O → Bool, hit u v (b i) (b j)) + t) he
  rw [← he', ← Finset.sum_add_distrib]
  simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private def normalizer (d : ℕ) (O : Type) [Fintype O] [DecidableEq O] : ℝ :=
  ((d:ℝ)*d*(d-1)*Fintype.card (O → Bool))⁻¹

private def weight (l : Ω d O) : ℝ :=
  (if l.1 then 2 else (d:ℝ)-2) * normalizer d O

private def orient (l : Ω d O) (i : O) := l.1 && l.2.1 i

private theorem prob_mass (d : ℕ) (hd : 2 ≤ d) (O : Type) [Fintype O] [DecidableEq O] :
    (∑ l : Ω d O, weight l) = 1 := by
  have h (r : Bool) (b : O → Bool) :
      (∑ e : Edge d, weight (r,b,e)) =
        (if r then 2 else (d:ℝ)-2) * normalizer d O * ((d:ℝ) * (d-1)) := by
    rw [← total_edges, Finset.mul_sum]
    simp only [weight, mul_one]
  have hd' : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hN : (Fintype.card (O → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [Fintype.sum_prod_type, h, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold normalizer
  field_simp
  ring

private theorem prob_eval (i j : O) (u v : Fin d) :
    (∑ l : Ω d O, if left l.2.2 (orient l i) = u ∧ right l.2.2 (orient l j) = v then weight l else 0)
      = normalizer d O * (2 * (∑ b : O → Bool, hit u v (b i) (b j)) +
        ((d:ℝ)-2) * (Fintype.card (O → Bool) : ℝ) * hit u v false false) := by
  have h (r : Bool) (b : O → Bool) :
      (∑ e : Edge d, if left e (orient (r,b,e) i) = u ∧ right e (orient (r,b,e) j) = v then
        weight (r,b,e) else 0) =
      (if r then 2 else (d:ℝ)-2) * normalizer d O * hit u v (r && b i) (r && b j) := by
    simp only [hit, Finset.mul_sum, mul_ite, mul_one, mul_zero, weight, orient]
    rfl
  simp only [Fintype.sum_prod_type, h, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    Bool.true_and, Bool.false_and, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private theorem prob_nonneg (hd : 2 ≤ d) (l : Ω d O) : 0 ≤ weight l := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 : 0 ≤ (d:ℝ)-1 := by linarith
  have h2 : 0 ≤ (d:ℝ)-2 := by linarith
  unfold weight normalizer
  split <;> positivity

private theorem prob_same (hd : 2 ≤ d) (i : O) (u v : Fin d) :
    (∑ l : Ω d O, if left l.2.2 (orient l i) = u ∧ right l.2.2 (orient l i) = v then weight l else 0)
      ≤ ((d:ℝ) * (d-1))⁻¹ := by
  have hd' : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hN : (Fintype.card (O → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [prob_eval]
  simp only [hit_same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : u = v
  · rw [ite_eq_left h]
    simp only [mul_zero, add_zero]
    positivity
  rw [ite_eq_right h]
  apply le_of_eq
  unfold normalizer
  field_simp
  ring

private theorem prob_diff (hd : 2 ≤ d) {i j : O} (hij : i ≠ j) (u v : Fin d) :
    (∑ l : Ω d O, if left l.2.2 (orient l i) = u ∧ right l.2.2 (orient l j) = v then weight l else 0)
      = ((d:ℝ)^2)⁻¹ := by
  have hd' : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hN : (Fintype.card (O → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [prob_eval, balanced hij, hit_same]
  unfold normalizer
  by_cases h : u = v <;> simp only [h, ite_true, ite_false] <;> field_simp <;> ring

end SparseSample

open SparseSample in
theorem sample_one (d : ℕ) (hd : 2 ≤ d) (O : Type) [Fintype O] [DecidableEq O] :
    Nonempty (Sampler O (rho d) ((d:ℝ) * (d-1))⁻¹ ((d:ℝ)^2)⁻¹) := by
  refine ⟨{
    I := Ω d O
    w := weight
    x := fun l i => left l.2.2 (orient l i)
    y := fun l i => right l.2.2 (orient l i)
    a := fun l i => sign (orient l i)
    nonneg := prob_nonneg hd
    mass := prob_mass d hd O
    unit := ?_
    entry := fun l i j => signed_entry _ _ _
    same := prob_same hd
    diff := fun _ _ h u v => (prob_diff hd h u v).le
  }⟩
  intro l i
  cases orient l i <;> simp [sign]

end E17
