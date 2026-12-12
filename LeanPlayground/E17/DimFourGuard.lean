module

public import LeanPlayground.E17.DimFourKernel
public import LeanPlayground.E17.DimFourMiddle

/-!
# Conservation of vertex counts in the edge kernel

Every nonzero trace term is a closed walk, so each vertex is incident
equally often to odd and even edges. Taking powers of four as weights
gives the signature used by the block certificates.
-/

@[expose] public noncomputable section
namespace E17.DimFour

private theorem edgeStep_support (a : Edge) (i : Site) (f : Site → ℤ)
    (h : edgeStep a i f ≠ 0) (p : Site → ℕ) :
    ∃ j, f j ≠ 0 ∧ p (lo a) + p (hi a) = p i + p j := by
  by_cases h₀ : i = lo a
  · exact ⟨hi a, by simpa [edgeStep, h₀] using h, by rw [h₀]⟩
  by_cases h₁ : i = hi a
  · exact ⟨lo a, by simpa [edgeStep, h₀, h₁, show hi a ≠ lo a from h₁ ▸ h₀] using h,
      by rw [h₁, add_comm]⟩
  simp [edgeStep, h₀, h₁] at h

private theorem path_conservation (p : Site → ℕ) (a b c d e : Edge) (i j : Site)
    (h : edgePath a b c d e i j ≠ 0) :
    p i + p j + (p (lo b) + p (hi b)) + (p (lo d) + p (hi d)) =
      p (lo e) + p (hi e) + (p (lo c) + p (hi c)) + (p (lo a) + p (hi a)) := by
  unfold edgePath at h
  obtain ⟨u, hu, ha⟩ := edgeStep_support _ _ _ h p
  obtain ⟨v, hv, hb⟩ := edgeStep_support _ _ _ hu p
  obtain ⟨w, hw, hc⟩ := edgeStep_support _ _ _ hv p
  obtain ⟨t, ht, hd⟩ := edgeStep_support _ _ _ hw p
  obtain ⟨z, hz, he⟩ := edgeStep_support _ _ _ ht p
  have hz' : z = j := by simpa using hz
  rw [hz'] at he
  rw [ha, hb, hc, hd, he]
  ac_rfl

/-- A closed alternating path uses the same vertex weights on its odd
and even edges, for every choice of vertex weights. -/
theorem kernel_conservation (p : Site → ℕ) (x y : Tri Edge) (h : iKernel x y ≠ 0) :
    let w (a : Edge) := p (lo a) + p (hi a)
    w x.1 + w x.2.1 + w x.2.2 = w y.1 + w y.2.1 + w y.2.2 := by
  unfold iKernel at h
  by_cases h₀ : edgePath y.2.2 x.2.1 y.2.1 x.2.2 y.1 (lo x.1) (hi x.1) = 0
  · have h' := path_conservation p y.2.2 x.2.1 y.2.1 x.2.2 y.1 (hi x.1) (lo x.1)
      (by simpa [h₀] using h)
    rwa [add_comm (p (hi x.1)) (p (lo x.1))] at h'
  exact path_conservation p _ _ _ _ _ _ _ h₀

private def vertexWeight (i : Site) : ℕ := 4^i.val

private theorem signature (x : Tri Edge) :
    let w (a : Edge) := vertexWeight (lo a) + vertexWeight (hi a)
    sig x = w x.1 + w x.2.1 + w x.2.2 := by
  have h (a : Edge) : sig (a,a,a) = 3 * (vertexWeight (lo a) + vertexWeight (hi a)) := by
    fin_cases a <;> decide
  have h₁ := h x.1
  have h₂ := h x.2.1
  have h₃ := h x.2.2
  simp only [sig] at h₁ h₂ h₃ ⊢
  omega

theorem guard_kernel : guard iKernel = iKernel := by
  funext x y
  by_cases h : iKernel x y = 0
  · simp [guard, h]
  have hs : sig x = sig y := by
    rw [signature, signature]
    exact kernel_conservation vertexWeight x y h
  simp [guard, hs]

end E17.DimFour
