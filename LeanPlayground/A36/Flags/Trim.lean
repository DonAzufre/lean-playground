module

public import LeanPlayground.A36.ThreePrime.Grid

/-!
# Trimming reflected frequency rows

A selected frequency removes its entire reflection orbit. For noncentral
rows, selecting the excess in just one row of each pair suffices. On the
central row a single extra unit in the doubled count is needed at most,
and only when that row exceeds the threshold.
-/

@[expose] public section

namespace A36.Flags

open Finset ThreePrime

variable {m k : ℕ} [NeZero m] [NeZero k]

omit [NeZero m] in
private theorem no_fixed_point (hm : Odd m) {j : ZMod m} (hj : j ≠ 0) : -j ≠ j := by
  have ho := Nat.odd_iff.mp hm
  rw [Ne, ZMod.neg_eq_self_iff]
  exact fun h => (by omega : 2*j.val ≠ m) (h.resolve_left hj)

omit [NeZero k] in
private theorem center (hk : Odd k) (B : ℕ) (S : Finset (ZMod k))
    (hs : ∀ j, -j ∈ S ↔ j ∈ S) :
    ∃ R : Finset (ZMod k), #{j ∈ S | j ∉ R ∧ -j ∉ R} ≤ B ∧
      2 * #R ≤ (#S - B) + (if B < #S then 1 else 0) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : #S ≤ B
    · exact ⟨∅, by simpa using h, by simp⟩
    rw [ite_eq_left (by omega : B < #S)]
    by_cases h1 : #S = B+1
    · obtain ⟨j, hj⟩ := card_pos.mp (show 0 < #S by omega)
      refine ⟨{j}, le_trans (b := #(S.erase j)) (card_le_card ?_) ?_, ?_⟩
      · intro i hi
        obtain ⟨hi, hi', _⟩ := mem_filter.mp hi
        exact mem_erase.mpr ⟨by simpa using hi', hi⟩
      · rw [card_erase_of_mem hj]
        omega
      · rw [card_singleton]
        omega
    obtain ⟨j, hj, hj0⟩ := exists_mem_ne (show 1 < #S by omega) 0
    have hj' : -j ∈ S.erase j := mem_erase.mpr ⟨no_fixed_point hk hj0, (hs j).mpr hj⟩
    let U := (S.erase j).erase (-j)
    have hu : U ⊂ S := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hj)
    have hc : #U = #S - 2 := by
      unfold U
      rw [card_erase_of_mem hj', card_erase_of_mem hj]
      omega
    have he (i : ZMod k) : -i ∈ U ↔ i ∈ U := by
      have he' : -i = j ↔ i = -j := neg_eq_iff_eq_neg
      simp only [U, mem_erase, ne_eq, neg_inj, he', hs]
      tauto
    obtain ⟨R, hR, hsize⟩ := ih U hu he
    refine ⟨insert j R, le_trans (card_le_card ?_) hR, ?_⟩
    · intro i hi
      obtain ⟨hi, h₁, h₂⟩ := mem_filter.mp hi
      simp only [mem_insert, not_or] at h₁ h₂
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => h₂.1 (neg_eq_iff_eq_neg.mpr h),
        mem_erase.mpr ⟨h₁.1, hi⟩⟩, h₁.2, h₂.2⟩
    · have := card_insert_le j R
      split at hsize <;> omega

omit [NeZero k] in
private theorem paired_rows (hm : Odd m) (hk : Odd k) (B : ℕ)
    (S : ZMod m → Finset (ZMod k)) (hs : ∀ l j, -j ∈ S (-l) ↔ j ∈ S l) :
    ∃ R : ZMod m → Finset (ZMod k),
      (∀ l, #{j ∈ S l | j ∉ R l ∧ -j ∉ R (-l)} ≤ B) ∧
      2 * (∑ l, #(R l)) ≤ (∑ l, (#(S l) - B)) + (if B < #(S 0) then 1 else 0) := by
  obtain ⟨C, hC, hc⟩ := center hk B (S 0) (by simpa using hs 0)
  have hsub (l) : ∃ A ⊆ S l, #A = #(S l) - B := exists_subset_card_eq (Nat.sub_le _ _)
  choose A hA ha using hsub
  let R := fun l : ZMod m => if l = 0 then C else if l.val < (-l).val then A l else ∅
  let U := fun l => (S l).filter fun j => j ∉ R l ∧ -j ∉ R (-l)
  have hu (l) : #(U (-l)) = #(U l) := by
    symm
    refine card_bij (fun j _ => -j) ?_ (fun _ _ _ _ he => neg_injective he) ?_
    · intro j hj
      simpa [U, hs, and_comm] using hj
    · intro j hj
      refine ⟨-j, ?_, neg_neg j⟩
      obtain ⟨hj, hj₁, hj₂⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨(hs l (-j)).mp (by simpa using hj),
        by simpa using hj₂, by simpa using hj₁⟩
  have hcard (l) : #(S (-l)) = #(S l) := by
    symm
    refine card_bij (fun j _ => -j) (fun j hj => (hs l j).mpr hj)
      (fun _ _ _ _ he => neg_injective he) ?_
    intro j hj
    exact ⟨-j, (hs l (-j)).mp (by simpa using hj), neg_neg j⟩
  have hsmall (l : ZMod m) (hlt : l.val < (-l).val) : #(U l) ≤ B := by
    have hl : l ≠ 0 := fun h => by simp [h] at hlt
    have hr : R l = A l := by simp [R, hl, hlt]
    refine le_trans (b := #(S l \ A l)) (card_le_card ?_) ?_
    · intro j hj
      obtain ⟨hj, hj', _⟩ := mem_filter.mp hj
      exact mem_sdiff.mpr ⟨hj, hr ▸ hj'⟩
    · rw [card_sdiff_of_subset (hA l), ha]
      omega
  refine ⟨R, ?_, ?_⟩
  · intro l
    change #(U l) ≤ B
    by_cases hl : l = 0
    · simpa [hl, U, R] using hC
    have hn : (-l).val ≠ l.val := fun h => no_fixed_point hm hl (ZMod.val_injective m h)
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · rw [← hu]
      exact hsmall _ (by rwa [neg_neg])
    · exact hsmall _ hlt
  · have hpair (l : ZMod m) : #(R l) + #(R (-l)) ≤ (#(S l) - B) +
        (if l = 0 then (if B < #(S 0) then 1 else 0) else 0) := by
      by_cases hl : l = 0
      · subst l
        simpa [R, two_mul] using hc
      have hn : (-l).val ≠ l.val := fun h => no_fixed_point hm hl (ZMod.val_injective m h)
      rcases lt_or_gt_of_ne hn with hlt | hlt
      · simp [R, hl, hlt, hlt.not_gt, ha, hcard]
      · simp [R, hl, hlt, hlt.not_gt, ha]
    have h := sum_le_sum (s := univ) (fun l _ => hpair l)
    have hx : (∑ l, #(R (-l))) = ∑ l, #(R l) := Equiv.sum_comp (Equiv.neg _) (fun l => #(R l))
    simpa only [sum_add_distrib, hx, ← two_mul, sum_ite_eq', mem_univ, ite_true] using h

/-- Delete rows down to a prescribed cap, counting only one chosen point
per reflected pair. The rounding term vanishes when the zero row fits. -/
theorem trim (hm : Odd m) (hk : Odd k) (hc : Nat.Coprime m k)
    (T : Finset (ZMod (m*k))) (hT : ∀ i, -i ∈ T ↔ i ∈ T) (B : ℕ) :
    ∃ R : Finset (ZMod (m*k)),
      (∀ l : ZMod m, #{j : ZMod k | grid hc (l,j) ∈ T ∧ grid hc (l,j) ∉ R ∧
          -grid hc (l,j) ∉ R} ≤ B) ∧
      2 * #R ≤ (∑ l : ZMod m, (#{j : ZMod k | grid hc (l,j) ∈ T} - B)) +
        (if B < #{j : ZMod k | grid hc (0,j) ∈ T} then 1 else 0) := by
  let S := fun l : ZMod m => univ.filter fun j : ZMod k => grid hc (l,j) ∈ T
  have hs (l j) : -j ∈ S (-l) ↔ j ∈ S l := by
    simp only [S, mem_filter, mem_univ, true_and, ← Prod.neg_mk, grid_neg, hT]
  obtain ⟨A, hA, hsize⟩ := paired_rows hm hk B S hs
  let R := univ.biUnion fun l => (A l).image fun j => grid hc (l,j)
  have hR (l j) (hj : j ∈ A l) : grid hc (l,j) ∈ R :=
    mem_biUnion.mpr ⟨l, mem_univ _, mem_image.mpr ⟨j, hj, rfl⟩⟩
  refine ⟨R, fun l => le_trans (card_le_card ?_) (hA l), le_trans ?_ hsize⟩
  · intro j hj
    obtain ⟨_, hj, hj₁, hj₂⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hj⟩, mt (hR l j) hj₁, ?_⟩
    intro h
    apply hj₂
    rw [← grid_neg]
    exact hR _ _ h
  · exact Nat.mul_le_mul_left _ (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

end A36.Flags
