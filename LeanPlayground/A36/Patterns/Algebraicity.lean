module

public import LeanPlayground.A36.Patterns.Growth
public import LeanPlayground.A36.PrimePower.Levels

/-! # From the finite test to algebraicity of the phases -/

@[expose] public section

namespace A36.Patterns

open Finset Mark

/-- Surviving patterns must support two nonempty, even vectors with zero
cyclic convolution. Ruling this out over the residue field is sufficient. -/
def Eliminates (n : ℕ) [NeZero n] (D : List ℕ) (K : Type*) [Field K] : Prop :=
  ∀ s : Labels n, survives D s → ∀ f g : ZMod n → K,
    (∀ j, f (-j) = f j) → (∀ j, g (-j) = g j) →
    (∀ j, f j ≠ 0 ↔ s (fold n j.val) = high) →
    (∀ j, g j ≠ 0 ↔ s (fold n j.val) = low) →
    (∀ r, ∑ j, f (j + r) * g j = 0) → False

/-- Choose the residue characteristic to suit the elimination argument. -/
theorem algebraic (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n]
    (D : List ℕ) (hne : D ≠ []) (facts : ∀ d ∈ D, 0 < d ∧ (n / d) * d = n)
    (helim : ∀ V : ValuationSubring K, CharP (IsLocalRing.ResidueField V) p →
      Eliminates n D (IsLocalRing.ResidueField V))
    (z : ZMod n → K) (hz : ∀ j, z j ≠ 0) (hs : ∀ j, z (-j) = z j)
    (hprod : ∀ d ∈ D, ∀ r < d, ∏ j ∈ range (n / d), z (↑(r + j * d)) = 1)
    (hc : ∀ r, r ≠ 0 → ∑ j, z (j + r) / z j = 0) (i : ZMod n) :
    IsAlgebraic ℚ (z i) := by
  classical
  by_contra h
  obtain ⟨V, hchar, hi⟩ := PrimePower.specialize (p := p) (x := z i) h
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
  have hm : n / d ≠ 0 := by
    intro he
    have he' := (facts d hd).2
    rw [he, zero_mul] at he'
    exact NeZero.ne n he'.symm
  obtain ⟨a, b, ha, hb, hlt⟩ :=
    PrimePower.distinct_levels V z hi hm (fun j => ↑(0 + j * d)) (hprod d hd 0 (facts d hd).1)
  obtain ⟨f, g, hf, hg, sf, sg, hconv⟩ := PrimePower.normalize V z hz hs hc a b ha hb hlt
  have hc' (r) : ∑ j, f (j + r) * g j = 0 := by simpa only [sg] using hconv r
  let v := fun j => V.valuation (z j)
  let s : Labels n := fun j =>
    if v (j.val : ZMod n) = v a then low else if v (j.val : ZMod n) = v b then high else mid
  have hfold (j : ZMod n) : v (↑(fold n j.val).val) = v j := by
    change v (↑(min (j.val % n) (n - j.val % n))) = v j
    rw [Nat.mod_eq_of_lt j.val_lt]
    rcases le_total j.val (n - j.val) with hle | hle
    · rw [min_eq_left hle, ZMod.natCast_zmod_val]
    · rw [min_eq_right hle, Nat.cast_sub j.val_lt.le, ZMod.natCast_self, zero_sub,
        ZMod.natCast_zmod_val]
      exact congrArg V.valuation (hs j)
  have hlow (j : ZMod n) : s (fold n j.val) = low ↔ v j = v a := by
    unfold s
    rw [hfold]
    by_cases hj : v j = v a
    · simp [hj]
    · rw [ite_eq_right hj]
      split <;> simp [hj]
  have hhigh (j : ZMod n) : s (fold n j.val) = high ↔ v j = v b := by
    unfold s
    rw [hfold]
    by_cases hj : v j = v a
    · simp only [hj, ite_true, reduceCtorEq, false_iff]
      exact hlt.ne
    · simp [hj]
  have hv : ∀ d ∈ D, ∀ r < d, ∏ j ∈ range (n / d), v (↑(r + j * d)) = 1 := by
    intro d hd r hr
    unfold v
    rw [← map_prod, hprod d hd r hr, map_one]
  have ht := survives_of_extrema hne facts v (v a) (v b) (V.valuation.pos_iff.mpr (hz a)).ne'
    hlt ha hb hv s hlow hhigh f g hf hg ⟨b, (hf b).mpr rfl⟩ ⟨a, (hg a).mpr rfl⟩ hc'
  exact helim V hchar s ht f g sf sg (fun j => (hf j).trans (hhigh j).symm)
    (fun j => (hg j).trans (hlow j).symm) hc'

end A36.Patterns
