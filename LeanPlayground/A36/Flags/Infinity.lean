module

public import LeanPlayground.A36.Flags.Cone
public import LeanPlayground.A36.Flags.Fiber
public import LeanPlayground.A36.Flags.Residue
public import LeanPlayground.A36.Flags.Refinement

/-!
# A large extremal layer

Homogenize the tuple using one auxiliary parameter. A component of the
special fiber retains at least as many independent residue coordinates
as the original affine tuple. A refinement distinguishes all the
corresponding values while preserving the common extremal layer.
-/

@[expose] public section

namespace A36.Flags

open IsLocalRing Finset

/-- A finite tuple with `r` algebraically independent entries admits a
valuation with at least `r` distinguishable coordinates at its top level. -/
theorem infinity {ι : Type} [Fintype ι] {r : ℕ} (x : ι → ℂ) (s : Fin r → ι)
    (h : AlgebraicIndependent ℚ (fun i => x (s i))) :
    ∃ V W : ValuationSubring ℂ, W ≤ V ∧ CharZero (ResidueField V) ∧
      CharZero (ResidueField W) ∧ ∃ M : V.ValueGroup, 1 < M ∧
      (∀ i, V.valuation (x i) ≤ M) ∧ ∃ u : Fin r → ι,
        (∀ i, V.valuation (x (u i)) = M) ∧
        Function.Injective (fun i => W.valuation (x (u i))) := by
  obtain ⟨t,ht,hcone⟩ := cone x s h
  let y (j : Option ι) := t * Option.elim j 1 x
  let A := Algebra.adjoin ℚ (Set.range y)
  have : Algebra.FiniteType ℚ A :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range y)
  obtain ⟨hr,a,ha,hna⟩ := hcone
  obtain ⟨P,hP,haP,htr⟩ := fiber hr a hna
  obtain ⟨V,hV,hy,g,hp,hg⟩ := residue_rank y A rfl P hP htr
  have ht' : V.valuation t < 1 := ha ▸ hp a haP
  let v (i : Fin r) := Option.elim (g i) 1 x
  obtain ⟨hv,W,hw,hW,hsep⟩ := refine_independent V ht' ht v (fun i => hy (g i)) hg
  have hu (i : Fin r) : ∃ j, v i = x j := by
    have hi := hv i
    unfold v at hi ⊢
    cases e : g i with
    | none => exact (ht'.ne (by simpa [e] using hi)).elim
    | some j => exact ⟨j,rfl⟩
  choose u hu using hu
  have htpos := V.valuation.pos_iff.mpr ht
  refine ⟨V,W,hw,hV,hW,(V.valuation t)⁻¹,(one_lt_inv₀ htpos).mpr ht',?_,u,?_,?_⟩
  · intro i
    have hle := (V.valuation_le_one_iff _).mpr (hy (some i))
    change V.valuation (t * x i) ≤ 1 at hle
    rw [map_mul, mul_comm] at hle
    rwa [← one_div, le_div_iff₀ htpos]
  · intro i
    rw [← hu i, ← one_div, eq_div_iff htpos.ne', mul_comm, ← map_mul, hv]
  · intro i j hij
    have he : W.valuation (v i) = W.valuation (v j) := by simpa only [hu] using hij
    let a (i j : Fin r) : ℕ := if i = j then 1 else 0
    have hh := hsep (a i) (a j) (by simpa [a, apply_ite] using he)
    by_contra hne
    have := congrFun hh j
    simp [a,hne] at this

end A36.Flags
