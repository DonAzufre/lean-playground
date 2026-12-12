module

public import LeanPlayground.A36.Cuts

/-!
# Independent vectors from cumulative valuation levels

Each value above a given threshold defines another cut, just below that
value. In the resulting family a coordinate at each level survives its
own cut and vanishes at all higher cuts. This triangular pattern gives
linear independence within the original pair of Fourier support sets.
-/

@[expose] public section

namespace A36.Flags

open Finset IsLocalRing ThreePrime

/-- A distinct witness coordinate, annihilated by all later vectors,
makes a finite ordered family linearly independent. -/
theorem triangular {ι κ : Type*} [Fintype ι] [LinearOrder ι] (f : ι → κ → ℂ)
    (h : ∀ i, ∃ j, f i j ≠ 0 ∧ ∀ k > i, f k j = 0) :
    LinearIndependent ℂ f := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let S := univ.filter fun l => c l ≠ 0
  have hS : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  let l := S.min' hS
  have hl : c l ≠ 0 := (mem_filter.mp (S.min'_mem hS)).2
  obtain ⟨j, hj, hzero⟩ := h l
  have he := congrFun hc j
  rw [Finset.sum_apply (M := fun _ : κ => ℂ), sum_eq_single l] at he
  · exact mul_ne_zero hl hj he
  · intro k _ hk
    by_cases hck : c k = 0
    · simp [hck]
    have hlk : l < k := lt_of_le_of_ne
      (S.min'_le k (mem_filter.mpr ⟨mem_univ k, hck⟩)) hk.symm
    simp [hzero k hlk]
  · exact fun hn => (hn (mem_univ l)).elim

/-- A cumulative support pair has equal cardinalities and admits at least
one independent even vector per distinct valuation level above the cut. -/
theorem cumulative {n : ℕ} [NeZero n] (V : ValuationSubring ℂ)
    [CharZero (ResidueField V)] (z : ZMod n → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    (hs : ∀ j, z (-j) = z j) (hu : Uniform z) (x : ℂ) :
    let s := univ.filter fun i => V.valuation x < V.valuation (z i)
    let t := univ.filter fun i => V.valuation x < V.valuation (transform z i)
    let L := s.image fun i => V.valuation (z i)
    #s = #t ∧ ∃ f : L → ZMod n → ℂ, LinearIndependent ℂ f ∧
      (∀ l j, f l (-j) = f l j) ∧ (∀ l j, f l j ≠ 0 → j ∈ s) ∧
      (∀ l j, transform (f l) j ≠ 0 → j ∈ t) := by
  classical
  intro s t L
  constructor
  · obtain ⟨g, _, he, hg, hG⟩ := fourier_cut V z hz hs hu x
    simpa only [weight, hg, hG, s, t] using he
  have levels (l : L) : ∃ j ∈ s, V.valuation (z j) = l.val := mem_image.mp l.property
  have cut (l : L) : ∃ g : ZMod n → ℂ, (∀ j, g (-j) = g j) ∧
      (∀ j, g j ≠ 0 ↔ l.val ≤ V.valuation (z j)) ∧
      (∀ j, transform g j ≠ 0 → j ∈ t) := by
    obtain ⟨i, hi, hi'⟩ := levels l
    let S := (insert x (univ.image z)).filter fun y => V.valuation y < l.val
    have hxl : V.valuation x < l.val := hi' ▸ (mem_filter.mp hi).2
    have hx : x ∈ S := mem_filter.mpr ⟨mem_insert_self _ _, hxl⟩
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image V.valuation ⟨x, hx⟩
    obtain ⟨g, he, _, hg, hG⟩ := fourier_cut V z hz hs hu a
    refine ⟨g, he, fun j => ?_, fun j hj => mem_filter.mpr
      ⟨mem_univ j, (hmax x hx).trans_lt ((hG j).mp hj)⟩⟩
    rw [hg]
    refine ⟨fun h => le_of_not_gt fun h' => h.not_ge (hmax _ ?_),
      fun h => ((mem_filter.mp ha).2).trans_le h⟩
    exact mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)), h'⟩
  choose f he hf hF using cut
  refine ⟨f, triangular f ?_, he, ?_, hF⟩
  · intro l
    obtain ⟨i, _, hi⟩ := levels l
    refine ⟨i, (hf l i).mpr hi.ge, fun k hk => ?_⟩
    by_contra hki
    exact (show l.val < k.val from hk).not_ge ((hf k i).mp hki |>.trans hi.le)
  · intro l j hj
    obtain ⟨i, hi, hi'⟩ := levels l
    exact mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hi).2.trans_le
      (hi'.le.trans ((hf l j).mp hj))⟩

end A36.Flags
