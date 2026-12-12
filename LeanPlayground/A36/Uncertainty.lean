module

public import LeanPlayground.A36.ThreePrime.Leading
public import LeanPlayground.A36.ThreePrime.Grid
public import LeanPlayground.A36.Transcendence
public import Diaz.Mirror.gelfond_schneider

/-! # A necessary Fourier support condition for exact mixing

A putative counterexample to non-mixing yields a nonzero even vector of
complex numbers. Its Fourier transform has exactly the same number of
nonzero entries. On every nontrivial coset, at most half the positions
of the vector are nonzero. This implication is one-way.
-/

@[expose] public section

namespace A36

open ThreePrime IsLocalRing Finset

variable {n : ℕ} [NeZero n]

/-- A finite Fourier problem with no time variable and no valuation rings. -/
def SparseFourierWitness (f : ZMod n → ℂ) : Prop :=
  (∃ j, f j ≠ 0) ∧ (∀ j, f (-j) = f j) ∧ weight f = weight (transform f) ∧
    (∀ d : ZMod n → ℤ, (∀ j, f j = 0 → d j = 0) →
      ∑ j, (d j : ℝ) * eigenvalue j = 0 → ∑ j, d j = 0) ∧
    ∀ (k d : ℕ) [NeZero k], 1 < k → d * k = n → ∀ a : ZMod n,
      2 * weight (fun j : ZMod k => f (a + d * (j.val : ZMod n))) ≤ k

private theorem same_weight {ι K L : Type*} [Zero K] [Zero L] [Fintype ι]
    (f : ι → K) (g : ι → L) (h : ∀ j, f j ≠ 0 ↔ g j ≠ 0) :
    weight f = weight g := by
  classical
  exact congrArg Finset.card (Finset.filter_congr (fun j _ => h j))

/-- Lift both a residue vector and its transform to complex numbers
without losing any positions in either support. -/
theorem lift_supports (V : ValuationSubring ℂ) [CharZero (ResidueField V)]
    (f : ZMod n → ResidueField V) (hs : ∀ j, f (-j) = f j) :
    ∃ g : ZMod n → ℂ, (∀ j, g (-j) = g j) ∧
      (∀ j, g j ≠ 0 ↔ f j ≠ 0) ∧
      ∀ j, transform g j ≠ 0 ↔ reducedDFT V f j ≠ 0 := by
  obtain ⟨c, L, hc, hL, hM⟩ := Balance.equivariant_lift V n (NeZero.pos n)
  have hl (x) : V.subtype (L x) ≠ 0 ↔ x ≠ 0 := by
    rw [map_ne_zero_iff V.subtype V.subtype_injective]
    constructor
    · exact fun h hx => h (hx ▸ map_zero L)
    · intro hx he
      have ht := hL x
      rw [he, map_zero] at ht
      exact mul_ne_zero hc hx ht.symm
  refine ⟨fun j => V.subtype (L (f j)), fun j => by simp only [hs j], fun j => hl _, fun i => ?_⟩
  rw [← hl (reducedDFT V f i)]
  have hm (j : ZMod n) : charLift V j ^ n = 1 := by
    apply V.subtype_injective
    rw [map_pow, map_one]
    exact char_power _
  unfold transform reducedDFT
  rw [map_sum, map_sum]
  apply iff_of_eq
  apply congrArg (fun y : ℂ => y ≠ 0)
  refine sum_congr rfl fun j _ => ?_
  rw [hM _ (hm _), map_mul V.subtype, mul_comm]
  rfl

/-- A uniform time would produce a sparse vector whose Fourier weight
is unchanged. No assumption about the existence of such vectors is made. -/
theorem witness_of_uniform (hn : n = 5 ∨ 7 ≤ n) (t : ℝ) (hu : Uniform (phase (n := n) t)) :
    ∃ f : ZMod n → ℂ, SparseFourierWitness f := by
  have ht : t ≠ 0 := fun he => not_uniform_zero (by omega) (he ▸ hu)
  have hx : ∃ i : ZMod n, Transcendental ℚ (phase t i) := by
    by_contra! h
    apply ht
    apply time_eq_zero_of_algebraic GelfondSchneider.gelfond_schneider hn
    · exact not_not.mp (h 0)
    · exact not_not.mp (h 1)
  obtain ⟨i, hi⟩ := hx
  obtain ⟨V, _, f, s, ⟨j, hj⟩, hs, heq, hface, hthin⟩ := leading (by omega) t hu i hi
  obtain ⟨g, hg, hf, hF⟩ := lift_supports V f hs
  refine ⟨g, ⟨j, (hf j).mpr hj⟩, hg, ?_, ?_, ?_⟩
  · rw [same_weight _ _ hf, same_weight _ _ hF, heq]
  · intro d hd
    exact hface d (fun r hr => hd r (by_contra fun h => (hf r).mp h hr))
  · intro k d _ hk he a
    let e := fun j : ZMod k => a + d * (j.val : ZMod n)
    have hb := hthin _ e (prod_stride he hk s a)
    rw [ZMod.card] at hb
    rw [same_weight (fun j => g (e j)) (fun j => f (e j)) (fun j => hf (e j))]
    exact hb

end A36
