module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Complex.Basic

/-!
# Splitting a family between two observations

Take a basis of the range of the first observation and lift its elements.
On the kernel of that observation the second one is injective, so a basis
of the kernel provides the remaining independent observations.
-/

@[expose] public section

namespace A36.Flags

open Module

/-- Split an independent family into two families of linear combinations.
The first is independent after applying `L`. The second vanishes under
`L` and is independent after applying `R`. -/
theorem rank_split {ι E F G : Type} [Fintype ι]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G] (f : ι → E) (hli : LinearIndependent ℂ f)
    (L : E →ₗ[ℂ] F) (R : E →ₗ[ℂ] G) (P : E → Prop)
    (hP : ∀ c : ι → ℂ, P (∑ i, c i • f i))
    (hzero : ∀ x, P x → L x = 0 → R x = 0 → x = 0) :
    ∃ a b : ℕ, a+b = Fintype.card ι ∧ ∃ (g : Fin a → E) (h : Fin b → E),
      (∀ i, P (g i)) ∧ (∀ i, P (h i)) ∧ (∀ i, L (h i) = 0) ∧
      LinearIndependent ℂ (L ∘ g) ∧ LinearIndependent ℂ (R ∘ h) := by
  let φ : (ι → ℂ) →ₗ[ℂ] E :=
    { toFun := fun c => ∑ i, c i • f i
      map_add' := fun c d => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun z c => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.smul_sum, smul_smul] }
  let ψ := L.comp φ
  let B := finBasis ℂ (LinearMap.range ψ)
  let D := finBasis ℂ (LinearMap.ker ψ)
  choose c hc using fun i => LinearMap.mem_range.mp (B i).property
  have hk : LinearMap.ker (R.comp (φ.comp (LinearMap.ker ψ).subtype)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun u hu => Subtype.ext ?_
    have hz := hzero (φ u) (hP _) (LinearMap.mem_ker.mp u.property) hu
    exact funext (Fintype.linearIndependent_iff.mp hli u hz)
  refine ⟨_, _, ψ.finrank_range_add_finrank_ker.trans (finrank_pi ℂ), φ ∘ c,
    fun i => φ (D i), fun _ => hP _, fun _ => hP _, fun i => LinearMap.mem_ker.mp (D i).property,
    ?_, D.linearIndependent.map' _ hk⟩
  have he : L ∘ φ ∘ c = (LinearMap.range ψ).subtype ∘ B := funext hc
  rw [he]
  exact B.linearIndependent.map' _ (Submodule.ker_subtype _)

end A36.Flags
