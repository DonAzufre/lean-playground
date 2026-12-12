module

public import LeanPlayground.A36.Flags.RankSplit
public import Mathlib.Basic.Real.Basic

/-!
# Adding dimension bounds for successive observations

Each observation splits the current family into a part detected independently
and a part that vanishes under this observation. The latter can be passed to
the next step because it consists of linear combinations of the original
vectors. The predicate on these combinations need not itself define a subspace.
-/

@[expose] public section

namespace A36.Rows

open Submodule

/-- Add the costs of an ordered list of observations that jointly determine
the vectors satisfying `P`. The cost of one observation may depend on how
many preceding observations have already vanished. -/
theorem peel {ι κ E F : Type} [Fintype κ] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (P : E → Prop) (L : ι → E →ₗ[ℂ] F)
    (I : List ι) (cost : ℕ → ι → ℝ) (f : κ → E) (hli : LinearIndependent ℂ f)
    (hP : ∀ c : κ → ℂ, P (∑ i, c i • f i))
    (hz : ∀ x, P x → (∀ i ∈ I, L i x = 0) → x = 0)
    (hstep : ∀ (j : ℕ) (hj : j < I.length) (a : ℕ) (g : Fin a → E),
      (∀ k, P (g k)) → (∀ k, ∀ i ∈ I.take j, L i (g k) = 0) →
      LinearIndependent ℂ (L I[j] ∘ g) → (a : ℝ) ≤ cost j I[j]) :
    (Fintype.card κ : ℝ) ≤ (I.mapIdx cost).sum := by
  induction I generalizing κ P cost with
  | nil =>
    have he : IsEmpty κ := by
      refine ⟨fun k => hli.ne_zero k (hz _ ?_ (by simp))⟩
      obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℂ).mp
        (subset_span (Set.mem_range_self (f := f) k))
      exact hc ▸ hP c
    simp
  | cons i I ih =>
    let V := span ℂ (Set.range f)
    have hp (x : E) (hx : x ∈ V) : P x := by
      obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun ℂ).mp hx
      exact hP c
    obtain ⟨a,b,hab,g,h,hg,hh,hL,hg',hh'⟩ :=
      Flags.rank_split f hli (L i) LinearMap.id (fun x => x ∈ V)
        (fun c => (mem_span_range_iff_exists_fun ℂ).mpr ⟨c,rfl⟩) (fun _ _ _ h => h)
    have ha : (a : ℝ) ≤ cost 0 i :=
      hstep 0 (by simp) a g (fun k => hp _ (hg k)) (by simp) hg'
    have hb : (Fintype.card (Fin b) : ℝ) ≤ (I.mapIdx (fun j => cost (j+1))).sum := by
      refine ih (fun x => P x ∧ L i x = 0) _ h hh' ?_ ?_ ?_
      · intro c
        refine ⟨hp _ (V.sum_mem fun k _ => V.smul_mem _ (hh k)), ?_⟩
        simp [map_sum, hL]
      · rintro x ⟨hx,hi⟩ hrest
        exact hz _ hx (by simpa only [List.forall_mem_cons] using And.intro hi hrest)
      · intro j hj a' g' hP' hprev hli'
        refine hstep (j+1) (by simpa using hj) a' g' (fun k => (hP' k).1) ?_ hli'
        intro k
        simpa only [List.take_succ_cons, List.forall_mem_cons] using And.intro (hP' k).2 (hprev k)
    rw [List.mapIdx_cons, List.sum_cons, ← hab, Nat.cast_add]
    rw [Fintype.card_fin] at hb
    exact add_le_add ha hb

end A36.Rows
