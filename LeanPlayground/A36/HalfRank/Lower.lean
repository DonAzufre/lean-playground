module

public import LeanPlayground.A36.HalfRank.SmallValues
public import LeanPlayground.A36.HalfRank.Digits
public import LeanPlayground.A36.HalfRank.Growth
public import LeanPlayground.A36.HalfRank.Counting
public import LeanPlayground.A36.HalfRank.Spectrum

/-!
# A lower bound on the number of algebraically independent exponentials

The lattice estimate does not require a mixing hypothesis. It applies at
every nonzero real time, even when the time itself is transcendental.
-/

@[expose] public section

namespace A36.HalfRank

/-- A real lattice with integral multiplication table forces at least
`⌊d/2⌋` transcendence parameters for its exponentials. -/
theorem lattice_lower {d r : ℕ} (hd : 4 ≤ d) {α : Fin d → ℝ}
    {T : Fin d → Fin d → Fin d → ℤ} (hα : LinearIndependent ℚ α)
    (hT : ∀ i j, α i * α j = ∑ k, (T i j k : ℝ) * α k) {t : ℝ} (ht : t ≠ 0)
    (θ : Fin r → ℂ)
    (ha : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range θ))
      (Complex.exp ((t : ℂ) * Complex.I * (α i : ℂ)))) : d < 2 * (r + 1) := by
  have hx (p : Fin d × Bool) :
      IsAlgebraic (IntermediateField.adjoin ℚ (Set.range θ)) (signedExp α t p) := by
    unfold signedExp
    split
    · exact ha _
    · exact (ha _).inv
  obtain ⟨B,C,s,e,D,_,_,_,hmono,hzero,hx1,h1,hneg,hmul,hsum,hrep⟩ :=
    growth θ (signedExp α t) hx
  obtain ⟨hfin,hcard⟩ := counting θ B C s e D hrep
  have h0 : 0 ∈ B 1 := hmono (Nat.zero_le _) (by rw [hzero]; exact Set.mem_singleton _)
  have hm {i j : ℕ} {x y : ℂ} (u : x ∈ B i) (v : y ∈ B j) : x*y ∈ B (i+j) :=
    hmul _ _ _ u _ v
  have hs {ι : Type} [Fintype ι] {i j : ℕ} {f : ι → ℂ} (hc : Fintype.card ι ≤ 2^j)
      (hf : ∀ k, f k ∈ B i) : (∑ k, f k) ∈ B (i+j) :=
    hsum _ _ _ Finset.univ f (by simpa using hc) fun k _ => hf k
  exact digits B hmono h0 h1 hm hs hfin hcard
    (small_values hd hα hT ht B hmono h1 hneg hm hs hx1)

/-- Every field of definition up to algebraicity of the phases at a nonzero
time needs at least `⌊φ(n)/4⌋` parameters when `φ(n) ≥ 8`. -/
theorem phase_lower {n r : ℕ} [NeZero n] (hn : 2 < n) (hφ : 8 ≤ n.totient)
    {t : ℝ} (ht : t ≠ 0) (θ : Fin r → ℂ)
    (ha : ∀ z ∈ IntermediateField.adjoin ℚ (Set.range (phase (n := n) t)),
      IsAlgebraic (IntermediateField.adjoin ℚ (Set.range θ)) z) :
    n.totient / 4 ≤ r := by
  obtain ⟨d,α,T,hd,hα,hT,hx⟩ := A36.HalfRank.spectrum hn t
  have := lattice_lower (by omega : 4 ≤ d) hα hT ht θ (fun i => ha _ (hx i))
  omega

end A36.HalfRank
