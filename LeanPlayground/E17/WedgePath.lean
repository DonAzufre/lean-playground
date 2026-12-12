module

public import LeanPlayground.E17.Instrument

/-!
# A common kernel on every nonzero one-copy slice

An exact two-dimensional Bell leaf cannot turn a wedge into a nonzero
product vector. This forces equality of the two kernels, which are
nontrivial by dimension. In a local refinement the untouched operator
keeps its kernel, while completeness recovers the parent's kernel as
the intersection of all child kernels.
-/

@[expose] public noncomputable section
namespace E17.Wedge
open Matrix

variable {H K I J : Type} {C : Matrix H (Fin 3) ℂ} {D : Matrix K (Fin 3) ℂ}

def Viable (C : Matrix H (Fin 3) ℂ) (D : Matrix K (Fin 3) ℂ) : Prop :=
  C = 0 ∨ D = 0 ∨ ((∀ u, C *ᵥ u = 0 ↔ D *ᵥ u = 0) ∧ ∃ u, u ≠ 0 ∧ C *ᵥ u = 0)

theorem Viable.swap (h : Viable C D) : Viable D C := by
  rcases h with h|h|⟨he,u,hu,h⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr ⟨fun v => (he v).symm,u,hu,(he u).mp h⟩)

theorem Viable.left [Fintype I] [Fintype H] [DecidableEq H] [Fintype J]
    {A : I → Matrix J H ℂ} (ha : Complete A) (hs : ∀ i, Viable (A i * C) D) :
    Viable C D := by
  by_cases hc : C = 0
  · exact .inl hc
  by_cases hd : D = 0
  · exact .inr (.inl hd)
  unfold Complete at ha
  have hl : ∃ i, A i * C ≠ 0 := by
    by_contra! hz
    apply hc
    rw [← Matrix.one_mul C, ← ha, Matrix.sum_mul]
    simp [Matrix.mul_assoc, hz]
  obtain ⟨i,hi⟩ := hl
  obtain ⟨he,w,hw,hiw⟩ := ((hs i).resolve_left hi).resolve_left hd
  have back (u : Fin 3 → ℂ) (hu : D *ᵥ u = 0) : C *ᵥ u = 0 := by
    rw [← Matrix.one_mulVec (C *ᵥ u), ← ha, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec u]
    rcases hs j with hz|hz|⟨hj,_⟩
    · rw [hz, Matrix.zero_mulVec, Matrix.mulVec_zero]
    · exact (hd hz).elim
    · rw [(hj u).mpr hu, Matrix.mulVec_zero]
  refine .inr (.inr ⟨fun u => ⟨?_,back u⟩, w, hw, back w ((he w).mp hiw)⟩)
  intro hu
  apply (he u).mp
  rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]

theorem Viable.right [Fintype I] [Fintype K] [DecidableEq K] [Fintype J]
    {B : I → Matrix J K ℂ} (hb : Complete B) (hs : ∀ i, Viable C (B i * D)) :
    Viable C D :=
  (Viable.left hb fun i => (hs i).swap).swap

private theorem rank_one {x y : Fin 2 → ℂ} {t : ℂ}
    (h : ∀ i j, x i * y j = if i = j then t else 0) : x = 0 ∨ y = 0 := by
  have ht : t * t = 0 := calc
    t * t = x 0 * y 0 * (x 1 * y 1) := by simp [h]
    _ = x 0 * y 1 * (x 1 * y 0) := by ring
    _ = 0 := by simp [h]
  have hz := mul_self_eq_zero.mp ht
  by_cases hx : x = 0
  · exact .inl hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  right
  funext j
  exact (mul_eq_zero.mp (by simpa only [hz,ite_self] using h i j : x i * y j = 0)).resolve_left hi

private theorem has_vector (h : C ≠ 0) : ∃ v, C *ᵥ v ≠ 0 := by
  by_contra! hz
  exact h (Matrix.ext_of_mulVec_single fun i => by rw [hz, Matrix.zero_mulVec])

private theorem has_kernel (C : Matrix (Fin 2) (Fin 3) ℂ) : ∃ u, u ≠ 0 ∧ C *ᵥ u = 0 := by
  by_contra! hn
  have hinj : Function.Injective C.mulVecLin := by
    intro u v h
    by_contra huv
    exact hn (u - v) (sub_ne_zero.mpr huv) (by
      rw [← Matrix.mulVecLin_apply, map_sub, h, sub_self])
  have hl := LinearMap.finrank_le_finrank_of_injective hinj
  simp at hl

theorem Viable.done {C D : Matrix (Fin 2) (Fin 3) ℂ}
    (h : ∀ u v : Fin 3 → ℂ, ∃ t : ℂ, ∀ i j,
      (C *ᵥ u) i * (D *ᵥ v) j - (C *ᵥ v) i * (D *ᵥ u) j = if i = j then t else 0) :
    Viable C D := by
  by_cases hc : C = 0
  · exact .inl hc
  by_cases hd : D = 0
  · exact .inr (.inl hd)
  refine .inr (.inr ⟨fun u => ⟨?_,?_⟩,has_kernel C⟩)
  · intro hu
    obtain ⟨v,hv⟩ := has_vector hc
    obtain ⟨t,ht⟩ := h v u
    simp only [hu, Pi.zero_apply, zero_mul, sub_zero] at ht
    exact (rank_one ht).resolve_left hv
  · intro hu
    obtain ⟨v,hv⟩ := has_vector hd
    obtain ⟨t,ht⟩ := h u v
    simp only [hu, Pi.zero_apply, mul_zero, sub_zero] at ht
    exact (rank_one ht).resolve_right hv

end E17.Wedge
