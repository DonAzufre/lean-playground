module

public import LeanPlayground.E17.Sparse
public import LeanPlayground.E17.Protocol

/-!
# A final round of disjoint qubit selections

Each selected column has a single coefficient of modulus one. Unused
columns are measured separately into a fixed output row. All outcomes
of this extra measurement receive score zero.
-/

@[expose] public noncomputable section
namespace E17.Two

open Matrix

variable {H I L : Type} [Fintype H] [DecidableEq H] [Fintype I] [Fintype L]

omit [Fintype H] in
private theorem pick_effect (x : Fin 2 → H) (a : Fin 2 → ℂ)
    (ha : ∀ t, star (a t) * a t = 1) :
    (pick x a)ᴴ * pick x a = ∑ t, Matrix.single (x t) (x t) 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Matrix.conjTranspose_apply, pick, Matrix.of_apply, Matrix.single_apply]
  simp only [ite_and, apply_ite (star : ℂ → ℂ), ite_mul, mul_ite, star_zero, zero_mul, mul_zero, ha]
  simp only [← ite_and, and_comm]

private theorem complete_pick (x : I → Fin 2 → H) (a : I → Fin 2 → ℂ)
    (ha : ∀ i t, star (a i t) * a i t = 1)
    (hx : Function.Injective (fun z : I × Fin 2 => x z.1 z.2)) :
    ∃ G : H → Matrix (Fin 2) H ℂ, Complete (Sum.elim (fun i => pick (x i) (a i)) G) := by
  classical
  let f (z : I × Fin 2) := x z.1 z.2
  let G (p : H) : Matrix (Fin 2) H ℂ :=
    if p ∈ Set.range f then 0 else Matrix.single 0 p 1
  have he : (∑ i, (pick (x i) (a i))ᴴ * pick (x i) (a i)) =
      ∑ p, if p ∈ Set.range f then Matrix.single p p (1:ℂ) else 0 := by
    simp only [fun i => pick_effect (x i) (a i) (ha i)]
    rw [← Fintype.sum_prod_type (fun z : I × Fin 2 => Matrix.single (f z) (f z) (1:ℂ))]
    refine Fintype.sum_of_injective f hx _ _ (fun p hp => ite_eq_right hp) ?_
    intro z
    exact (ite_eq_left (Set.mem_range_self z)).symm
  refine ⟨G, ?_⟩
  rw [Complete, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, he]
  rw [← Finset.sum_add_distrib, ← Matrix.sum_single_one]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p ∈ Set.range f <;>
    simp only [G, h, ↓reduceIte, Matrix.conjTranspose_single, Matrix.single_mul_single_same,
      Matrix.conjTranspose_zero, Matrix.zero_mul, star_one, one_mul, add_zero, zero_add]

private theorem complete_failure (L H : Type) [Fintype L] [Fintype H] [DecidableEq H] :
    Complete (Sum.elim (fun _ : L => (0 : Matrix (Fin 2) H ℂ))
      (fun p : H => Matrix.single 0 p 1)) := by
  simp [Complete, Fintype.sum_sum_type, Matrix.conjTranspose_single, Matrix.single_mul_single_same,
    Matrix.sum_single_one]

/-- Alice selects a disjoint pair of columns. After learning her outcome,
Bob can perform a corresponding selection. All retained outcomes contribute
their full overlap, even if the selections do not cover the whole input. -/
theorem pick_round (R : Bi H) (x : I → Fin 2 → H) (y : I → L → Fin 2 → H)
    (a : I → Fin 2 → ℂ) (ha : ∀ i t, star (a i t) * a i t = 1)
    (hx : Function.Injective (fun z : I × Fin 2 => x z.1 z.2))
    (hy : ∀ i, Function.Injective (fun z : L × Fin 2 => y i z.1 z.2)) :
    Score 1 R (∑ i, ∑ l, overlap (act (pick (x i) (a i)) (pick (y i l) (fun _ => 1)) R)) := by
  obtain ⟨F, hf⟩ := complete_pick x a ha hx
  choose G hg using fun i => complete_pick (y i) (fun _ _ => 1) (by simp) (hy i)
  let B : I ⊕ H → L ⊕ H → Matrix (Fin 2) H ℂ :=
    Sum.elim (fun i => Sum.elim (fun l => pick (y i l) (fun _ => 1)) (G i))
      (fun _ => Sum.elim (fun _ => 0) (fun p => Matrix.single 0 p 1))
  have hb : ∀ i, Complete (B i) := by
    rintro (i|p)
    · exact hg i
    · exact complete_failure L H
  let s : I ⊕ H → L ⊕ H → ℝ :=
    Sum.elim (fun i => Sum.elim
      (fun l => overlap (act (pick (x i) (a i)) (pick (y i l) (fun _ => 1)) R))
      (fun _ => 0)) (fun _ _ => 0)
  have h : Score 1 R (∑ i, ∑ j, s i j) := by
    refine Score.round (s := s) hf hb ?_
    rintro (i|p) (l|q)
    · exact Score.done _ (by simp)
    · exact Score.giveUp _
    · exact Score.giveUp _
    · exact Score.giveUp _
  simpa [s, Fintype.sum_sum_type] using h

end E17.Two
