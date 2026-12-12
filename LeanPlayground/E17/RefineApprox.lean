module

public import LeanPlayground.E17.RefineMix
public import LeanPlayground.E17.RefineDesign

/-!
# A finite exchange power with a product expansion

For each number of replicas, choose a power whose entrywise absolute
error from the orbit projector sums to at most one. Adding one product
of basis vectors per entry corrects the projector expansion exactly.
-/

@[expose] public noncomputable section
namespace E17.Refine
open Matrix Filter Topology

variable {m : ℕ}

def err (m k : ℕ) (p : Row m × Row m) : ℂ :=
  (((mixer m)ᴴ * mixer m) ^ (2 ^ k : ℕ)) p.1 p.2 - symProj m p.1 p.2

theorem err_small (m : ℕ) : ∃ k, ∑ p, ‖err m k p‖ ≤ 1 := by
  have h (p : Row m × Row m) : Tendsto (fun k => ‖err m k p‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (mix_limit m p.1 p.2)
  have hs := tendsto_finsetSum (f := fun p k => ‖err m k p‖) (a := fun _ => (0 : ℝ))
    Finset.univ (fun p _ => h p)
  rw [Finset.sum_const_zero] at hs
  obtain ⟨k, hk⟩ := (hs.eventually (gt_mem_nhds zero_lt_one)).exists
  exact ⟨k, hk.le⟩

private def basisRow (x : Row m) (j : Rep m) : Qut → ℂ := Pi.single (x j) 1

private theorem basisRow_unit (x : Row m) (j : Rep m) : sqLen (basisRow x j) = 1 := by
  simp [basisRow, sqLen, dotProduct_single]

private theorem basisRow_entry (x y : Row m) :
    ∏ j, basisRow y j (x j) = if x = y then 1 else 0 := by
  simp only [basisRow, Pi.single_apply, Finset.prod_ite_zero, Finset.mem_univ,
    forall_const, ← funext_iff, Finset.prod_const_one]

private theorem err_entry (k : ℕ) (x y : Row m) :
    (∑ p : Row m × Row m, err m k p * (∏ j, basisRow p.1 j (x j)) *
      (∏ j, basisRow p.2 j (y j))) = err m k (x, y) := by
  simp only [Fintype.sum_prod_type, basisRow_entry]
  simp [mul_ite]

theorem approx_at (m k : ℕ) (hk : ∑ p, ‖err m k p‖ ≤ 1) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℂ) (u v : I → Rep m → Qut → ℂ),
      (∀ i j, sqLen (u i j) = 1) ∧ (∀ i j, sqLen (v i j) = 1) ∧
      (∑ i, ‖w i‖) ≤ ((m : ℝ) + 2) ^ 6 + 1 ∧
      ∀ x y : Row m, (((mixer m)ᴴ * mixer m) ^ (2 ^ k : ℕ)) x y =
        ∑ i, w i * (∏ j, u i j (x j)) * (∏ j, v i j (y j)) := by
  obtain ⟨I, _, w, u, v, hu, hv, hw, he⟩ := design m
  refine ⟨I ⊕ (Row m × Row m), inferInstance, Sum.elim w (err m k),
    Sum.elim u (fun p => basisRow p.1), Sum.elim v (fun p => basisRow p.2), ?_, ?_, ?_, ?_⟩
  · rintro (i | p)
    · exact hu i
    · exact basisRow_unit _
  · rintro (i | p)
    · exact hv i
    · exact basisRow_unit _
  · rw [Fintype.sum_sum_type]
    exact add_le_add hw hk
  · intro x y
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← he, err_entry]
    unfold err
    ring

theorem approx (m : ℕ) :
    ∃ (k : ℕ) (I : Type) (_ : Fintype I) (w : I → ℂ) (u v : I → Rep m → Qut → ℂ),
      (∀ i j, sqLen (u i j) = 1) ∧ (∀ i j, sqLen (v i j) = 1) ∧
      (∑ i, ‖w i‖) ≤ ((m : ℝ) + 2) ^ 6 + 1 ∧
      ∀ x y : Row m, (((mixer m)ᴴ * mixer m) ^ (2 ^ k : ℕ)) x y =
        ∑ i, w i * (∏ j, u i j (x j)) * (∏ j, v i j (y j)) := by
  obtain ⟨k, hk⟩ := err_small m
  exact ⟨k, approx_at m k hk⟩

end E17.Refine
