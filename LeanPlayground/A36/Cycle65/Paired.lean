module

public import LeanPlayground.A36.Cycle65.Reduction
public import LeanPlayground.A36.Cycle65.Extremes
public import LeanPlayground.A36.ThreePrime.PairSlices
public import LeanPlayground.A36.ThreePrime.TwoEnds

/-! # From a reduced support classification to algebraicity on 65 vertices -/

@[expose] public section

namespace A36.Cycle65

open ThreePrime Finset

/-- The first reduction controls the largest valuation in every row
and column. Its quadratic support implies the bounds on the smallest
valuation needed to run the same argument in the opposite direction. -/
theorem paired_algebraic (shape : ReducedShape) (t : ℝ)
    (hu : Uniform (phase (n := 65) t)) (i : ZMod 65) :
    IsAlgebraic ℚ (phase t i) := by
  classical
  by_contra hi
  have hc : Nat.Coprime 5 13 := by decide
  obtain ⟨V, h0, hi⟩ := Balance.specializeZero hi
  obtain ⟨s, a, b, hmix, ha, hb, hlt, hp⟩ := orient V t hu i hi (by decide)
  obtain ⟨f, g, hsf, hwf, hf, hsg, hwg, hg, hdis⟩ := two_ends V s hmix a b ha hb hlt
  let F := fun r j => f (grid hc (r,j))
  let G := fun r j => g (grid hc (r,j))
  obtain ⟨w, u, T, U, hw, hu, ht, hsize, hfreq, hs', hsize', hfreq', hdis'⟩ :=
    grid_slices_pair hc V f g hsf hwf hsg hwg hdis
  have hr (r) : weight (F r) ≤ 6 := by
    have h := thin V _ a b ha hlt hp (phase_ne_zero s a) f hf _
      (grid_prod_row hc (by decide) s r)
    rw [ZMod.card] at h
    change 2 * weight (F r) ≤ 13 at h
    omega
  have hcol (j) : weight (fun r => F r j) ≤ 2 := by
    have h := thin V _ a b ha hlt hp (phase_ne_zero s a) f hf _
      (grid_prod_col hc (by decide) s j)
    rw [ZMod.card] at h
    change 2 * weight (fun r => F r j) ≤ 5 at h
    omega
  have hfpos : ∃ r j, F r j ≠ 0 := by
    obtain ⟨⟨r,j⟩, he⟩ := (grid hc).surjective b
    exact ⟨r, j, (hf _).mpr (by rw [he])⟩
  have hfs (r j) : F (-r) (-j) = F r j := by
    change f (grid hc (-(r,j))) = _
    rw [grid_neg, hsf]
  obtain ⟨hF, ε, he, h1, h2⟩ :=
    classify shape w u hw hu F hfpos hfs hr hcol T ht hsize hfreq
  let v := fun r j => V.valuation (phase s (grid hc (r, j)))
  have hvr (r) : ∏ j, v r j = 1 := by
    unfold v
    rw [← map_prod, grid_prod_row hc (by decide), map_one]
  have hvc (j) : ∏ r, v r j = 1 := by
    unfold v
    rw [← map_prod, grid_prod_col hc (by decide), map_one]
  have hvs (r j) : v (-r) (-j) = v r j := by
    change V.valuation (phase s (grid hc (-(r,j)))) = _
    rw [grid_neg, phase_neg]
  simp only [F, hf] at h1 h2
  obtain ⟨hr', hc'⟩ := opposite_sparse (V.valuation.pos_iff.mpr (phase_ne_zero s a))
    hlt hp v (fun _ _ => ha _) (fun _ _ => hb _) hvr hvc hvs ε he h1 h2
  have hgpos : ∃ r j, G r j ≠ 0 := by
    obtain ⟨⟨r,j⟩, he⟩ := (grid hc).surjective a
    exact ⟨r, j, (hg _).mpr (by rw [he])⟩
  have hgs (r j) : G (-r) (-j) = G r j := by
    change g (grid hc (-(r,j))) = _
    rw [grid_neg, hsg]
  have hG := (classify shape w u hw hu G hgpos hgs
    (fun r => by simpa only [weight, G, hg, v] using hr' r)
    (fun j => by simpa only [weight, G, hg, v] using hc' j)
    U hs' hsize' hfreq').1
  exact joint w u F G hF hG hdis'

end A36.Cycle65
