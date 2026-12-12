module

public import LeanPlayground.A36.SevenThree.Classify
public import LeanPlayground.A36.SevenThree.Extremes
public import LeanPlayground.A36.ThreePrime.TwoEnds

/-! # The upper and lower frequency slices cannot both fit in seven rows -/

@[expose] public section

namespace A36.SevenThree

open ThreePrime Finset IsLocalRing

/-- The three nonzero pairs modulo sign are permuted cyclically by 3.
Whichever pair carries the second maximum, some slice overflows. -/
theorem collision {d : ℕ} (T U : ZMod 7 → ℕ)
    (hu : ∀ l, U (-l) = U l)
    (hT : ∃ a, a ≠ 0 ∧ 2*d < T a ∧ d < T (3*a))
    (hU : ∃ b, b ≠ 0 ∧ 2*d < U b ∧ d < U (3*b))
    (h : ∀ l, T l + U l ≤ d * 3) : False := by
  obtain ⟨a, ha, hat, hat'⟩ := hT
  obtain ⟨b, hb, hbu, hbu'⟩ := hU
  have hc := (by decide +kernel : ∀ a b : ZMod 7, a ≠ 0 → b ≠ 0 →
    b = a ∨ b = -a ∨ b = 3*a ∨ b = -(3*a) ∨ 3*b = a ∨ 3*b = -a) a b ha hb
  have h₁ := h a
  have h₂ := h (3*a)
  rcases hc with e|e|e|e|e|e
  · rw [e] at hbu; omega
  · rw [e, hu] at hbu; omega
  · rw [e] at hbu; omega
  · rw [e, hu] at hbu; omega
  · rw [e] at hbu'; omega
  · rw [e, hu] at hbu'; omega

variable {d : ℕ} [NeZero (d * 3)]

/-- Two applications of the same classification, at opposite ends of one
valuation. The two nonempty blocks chosen after reduction may be different. -/
theorem paired_algebraic (hd : ∃ k : ℕ, d = 3 ^ k) (t : ℝ)
    (hu : Uniform (phase (n := 7 * (d * 3)) t)) (i : ZMod (7 * (d * 3))) :
    IsAlgebraic ℚ (phase t i) := by
  classical
  by_contra hi
  have hc : Nat.Coprime 7 (d * 3) := by
    obtain ⟨k, rfl⟩ := hd
    rw [← pow_succ]
    exact (by decide : Nat.Coprime 7 3).pow_right _
  have hpos : 1 < 7 * (d * 3) :=
    one_lt_mul_of_lt_of_le (by decide) (NeZero.pos (d * 3))
  obtain ⟨V, h0, hi⟩ := Balance.specializeZero hi
  obtain ⟨s, a, b, hmix, ha, hb, hlt, hp⟩ := orient V t hu i hi hpos
  obtain ⟨f, g, hsf, hwf, hf, hsg, hwg, hg, hdis⟩ := two_ends V s hmix a b ha hb hlt
  let F := fun r j => f (grid hc (r,j))
  let G := fun r j => g (grid hc (r,j))
  let T := fun l => weight (fun j => reducedDFT V f (grid hc (l,j)))
  let U := fun l => weight (fun j => reducedDFT V g (grid hc (l,j)))
  obtain ⟨w, u, hw, hu, ht, hsize, hfreq⟩ := grid_slices_fixed hc V f hsf hwf
  have hrow (r) (k) (hk : k < d) :
      weight (fun j : ZMod 3 => F r ↑(k + d * j.val)) ≤ 1 := by
    have h := thin V _ a b ha hlt hp (phase_ne_zero s a) f hf _
      (grid_prod_block hc (by decide) s r k hk)
    rw [ZMod.card] at h
    change 2 * weight (fun j : ZMod 3 => F r ↑(k + d * j.val)) ≤ 3 at h
    omega
  have hcol (j) : weight (fun r => F r j) ≤ 3 := by
    have h := thin V _ a b ha hlt hp (phase_ne_zero s a) f hf _
      (grid_prod_col hc (by decide) s j)
    rw [ZMod.card] at h
    change 2 * weight (fun r => F r j) ≤ 7 at h
    omega
  have hfpos : ∃ r j, F r j ≠ 0 := by
    obtain ⟨⟨r,j⟩, he⟩ := (grid hc).surjective b
    exact ⟨r, j, (hf _).mpr (by rw [he])⟩
  obtain ⟨hT, k, hk, p, q, hpq, hp', hq'⟩ :=
    classify hd w u hw hu F hfpos hrow hcol T ht hsize hfreq
  let v := fun r (j : ZMod 3) => V.valuation (phase s (grid hc (r, ↑(k + d*j.val))))
  have hr (r) : ∏ j, v r j = 1 := by
    unfold v
    rw [← map_prod, grid_prod_block hc (by decide) s r k hk, map_one]
  have hc' (j) : ∏ r, v r j = 1 := by
    unfold v
    rw [← map_prod, grid_prod_col hc (by decide), map_one]
  simp only [weight, F, hf] at hp' hq'
  obtain ⟨hr₀, hc₀⟩ := extreme_bounds (V.valuation.pos_iff.mpr (phase_ne_zero s a))
    hlt hp v (fun _ _ => ha _) (fun _ _ => hb _) hr hc' hpq hp' hq'
  have hrow' (r) (l) (hl : l < d) :
      weight (fun j : ZMod 3 => G r ↑(l + d * j.val)) ≤ 1 := by
    let y := fun j : ZMod 3 => V.valuation (phase s (grid hc (r, ↑(l + d*j.val))))
    have hy : ∏ j, y j = 1 := by
      unfold y
      rw [← map_prod, grid_prod_block hc (by decide) s r l hl, map_one]
    have h := few_minima (L := V.valuation (phase s a)) (k := 2) y hy (fun _ => hb _)
      (by rw [show 3 - 2 = 1 by decide, pow_one]; exact hr₀)
    simpa only [weight, G, hg, y] using (show #{j | y j = V.valuation (phase s a)} ≤ 1 from Nat.le_of_lt_succ h)
  have hcol' (j) : weight (fun r => G r j) ≤ 3 := by
    let y := fun r => V.valuation (phase s (grid hc (r,j)))
    have hy : ∏ r, y r = 1 := by
      unfold y
      rw [← map_prod, grid_prod_col hc (by decide), map_one]
    have h := few_minima (k := 4) y hy (fun _ => hb _) hc₀
    simpa only [weight, G, hg, y] using (show #{r | y r = V.valuation (phase s a)} ≤ 3 from Nat.le_of_lt_succ h)
  have hgpos : ∃ r j, G r j ≠ 0 := by
    obtain ⟨⟨r,j⟩, he⟩ := (grid hc).surjective a
    exact ⟨r, j, (hg _).mpr (by rw [he])⟩
  obtain ⟨w', u', hw', hu', hs', hsize', hfreq'⟩ := grid_slices_fixed hc V g hsg hwg
  have hU := (classify hd w' u' hw' hu' G hgpos hrow' hcol' U hs' hsize' hfreq').1
  refine collision T U hs' hT hU fun l => ?_
  rw [← ZMod.card (d * 3)]
  exact slice_capacity _ _ hdis (fun j => grid hc (l,j))

end A36.SevenThree
