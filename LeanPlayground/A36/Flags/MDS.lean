module

public import LeanPlayground.A36.Flags.Intersection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Successive Fourier columns for two prime factors

Fourier transform first along the prime axis of length `p`. Expose its
frequencies in any prescribed order, revealing opposite columns together
by reflection symmetry. In the kernel of all previous observations each
surviving row must have strictly more supported entries than the number
of revealed frequencies. The uncertainty principle along the second
prime axis bounds the rank of the next observation.
-/

@[expose] public noncomputable section

namespace A36.Flags

open Finset Module ThreePrime

private theorem successive {E F : Type} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    [AddCommGroup F] [Module ℂ F] {h : ℕ}
    (V : Submodule ℂ E) (obs : Fin h → E →ₗ[ℂ] F) (a : Fin h → ℕ)
    (hjoint : ∀ v ∈ V, (∀ j, obs j v = 0) → v = 0)
    (hstep : ∀ (j : Fin h) (T : Submodule ℂ E), T ≤ V →
      (∀ v ∈ T, ∀ i < j, obs i v = 0) →
      finrank ℂ (LinearMap.range ((obs j).domRestrict T)) ≤ a j) :
    finrank ℂ V ≤ ∑ j, a j := by
  suffices ∀ (s : Finset (Fin h)) (T : Submodule ℂ E), T ≤ V →
      (∀ v ∈ T, ∀ i ∉ s, obs i v = 0) → finrank ℂ T ≤ ∑ j ∈ s, a j from
    this univ V le_rfl (fun _ _ i hi => (hi (mem_univ i)).elim)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro T hT hzero
    by_cases hs : s.Nonempty
    · let j := s.min' hs
      have hj := s.min'_mem hs
      have hbound := hstep j T hT (fun v hv i hi =>
        hzero v hv i fun hi' => hi.not_ge (s.min'_le _ hi'))
      let φ := (obs j).domRestrict T
      let U := (LinearMap.ker φ).map T.subtype
      have hu (v : E) (hv : v ∈ U) : v ∈ T ∧ obs j v = 0 := by
        obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
        exact ⟨w.property, LinearMap.mem_ker.mp hw⟩
      have hrest : finrank ℂ U ≤ ∑ i ∈ s.erase j, a i := by
        refine ih _ (erase_ssubset hj) U (fun v hv => hT (hu v hv).1) ?_
        intro v hv i hi
        by_cases hij : i = j
        · exact hij.symm ▸ (hu v hv).2
        · exact hzero v (hu v hv).1 i fun hi' => hi (mem_erase.mpr ⟨hij, hi'⟩)
      rw [← add_sum_erase s a hj, ← φ.finrank_range_add_finrank_ker]
      exact Nat.add_le_add hbound (by simpa only [U, Submodule.finrank_map_subtype_eq] using hrest)
    · have ht : T = ⊥ := by
        apply (Submodule.eq_bot_iff _).mpr
        exact fun v hv => hjoint v (hT hv) fun i => hzero v hv i fun hi => hs ⟨i, hi⟩
      rw [ht, finrank_bot]
      exact Nat.zero_le _

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- Sum of the successive dimension bounds. An observation of frequency
zero is itself even, so its contribution is rounded up after halving.
The prefix is counted as a set, allowing any covering list of frequencies. -/
def cost (s : ZMod q → Finset (ZMod p)) (t : ZMod p → Finset (ZMod q)) {h : ℕ}
    (idx : Fin h → ZMod p) : ℕ :=
  ∑ j : Fin h,
    let w := #{k : ZMod p | ∃ i < j, k = idx i ∨ k = -idx i}
    let A := #{y : ZMod q | w < (s y).card}
    let b := (t (idx j)).card
    if idx j = 0 then (A + b + 1 - q) / 2 else A + b - q

private abbrev GridSpace (p q : ℕ) := ZMod p → ZMod q → ℂ

private def column (k : ZMod p) : GridSpace p q →ₗ[ℂ] (ZMod q → ℂ) where
  toFun f y := transform (fun x => f x y) k
  map_add' f g := by
    ext y
    simp only [transform, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c f := by
    ext y
    simp only [transform, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum,
      RingHom.id_apply]

private def admissible (s : ZMod q → Finset (ZMod p)) (t : ZMod p → Finset (ZMod q)) :
    Submodule ℂ (GridSpace p q) where
  carrier := {f | (∀ x y, f (-x) (-y) = f x y) ∧ (∀ x y, x ∉ s y → f x y = 0) ∧
    ∀ k j, j ∉ t k → transform (column k f) j = 0}
  zero_mem' := by simp [transform]
  add_mem' := by
    rintro f g ⟨hf, hs, ht⟩ ⟨hg, hs', ht'⟩
    refine ⟨fun x y => by simp [hf, hg], fun x y h => by simp [hs x y h, hs' x y h], ?_⟩
    intro k j hj
    simp only [map_add, transform, Pi.add_apply, add_mul, sum_add_distrib]
    exact (congrArg₂ (· + ·) (ht k j hj) (ht' k j hj)).trans (add_zero _)
  smul_mem' := by
    rintro c f ⟨hf, hs, ht⟩
    refine ⟨fun x y => by simp [hf], fun x y h => by simp [hs x y h], ?_⟩
    intro k j hj
    simp only [map_smul, transform, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    exact (congrArg (c * ·) (ht k j hj)).trans (mul_zero _)

omit [NeZero q] in
private theorem column_neg {f : GridSpace p q} (he : ∀ x y, f (-x) (-y) = f x y)
    (k : ZMod p) (y : ZMod q) : column (-k) f (-y) = column k f y := by
  change transform (fun x => f x (-y)) (-k) = transform (fun x => f x y) k
  unfold transform
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
  simp only [Equiv.neg_apply, neg_mul, mul_neg, show f x (-y) = f (-x) y by simpa using he (-x) y]

private theorem revealed (hp : Nat.Prime p) (k : ZMod p) (s S : Finset (ZMod p))
    (f : ZMod p → ℂ) (hs : ∀ i, i ∉ s → f i = 0) (hS : ∀ i ∈ S, transform f i = 0)
    (hk : transform f k ≠ 0) : S.card < s.card := by
  classical
  have hf : f ≠ 0 := fun h => hk (by simp [h, transform])
  have h := prime_uncertainty hp _ hf
  have h1 : weight f ≤ s.card :=
    card_le_card fun x hx => by_contra fun hn => (mem_filter.mp hx).2 (hs _ hn)
  have h2 : weight (transform f) ≤ Sᶜ.card :=
    card_le_card fun x hx => mem_compl.mpr fun hn => (mem_filter.mp hx).2 (hS _ hn)
  rw [card_compl, ZMod.card] at h2
  have h3 : S.card ≤ p := by simpa only [ZMod.card] using card_le_univ S
  omega

omit [NeZero q] in
private theorem vanish_pair {f : GridSpace p q} (he : ∀ x y, f (-x) (-y) = f x y)
    {i : ZMod p} (hi : column i f = 0) {k : ZMod p} (hk : k = i ∨ k = -i) (y : ZMod q) :
    transform (fun x => f x y) k = 0 := by
  change column k f y = 0
  rcases hk with rfl | rfl
  · rw [hi, Pi.zero_apply]
  · simpa only [neg_neg, hi, Pi.zero_apply] using column_neg he i (-y)

/-- Dimension bound for a family on a grid of two prime orders, with
spatial support `s` given row by row and Fourier support `t` column by
column. The indices in `idx` need only cover frequencies up to sign. -/
theorem mds_bound (hp : Nat.Prime p) (hq : Nat.Prime q) (hqo : Odd q)
    (s : ZMod q → Finset (ZMod p)) (t : ZMod p → Finset (ZMod q))
    {ι : Type} [Fintype ι] (f : ι → ZMod p → ZMod q → ℂ) (hli : LinearIndependent ℂ f)
    (he : ∀ i x y, f i (-x) (-y) = f i x y)
    (hs : ∀ i x y, x ∉ s y → f i x y = 0)
    (ht : ∀ i k j, j ∉ t k → transform (fun y => transform (fun x => f i x y) k) j = 0)
    (h : ℕ) (idx : Fin h → ZMod p) (hcov : ∀ k, ∃ j, k = idx j ∨ k = -idx j) :
    Fintype.card ι ≤ cost s t idx := by
  let V := admissible s t
  let u : ι → V := fun i => ⟨f i, he i, hs i, ht i⟩
  have hu : LinearIndependent ℂ u := LinearIndependent.of_comp V.subtype hli
  refine hu.fintype_card_le_finrank.trans ?_
  unfold cost
  refine successive V (fun j => column (idx j)) _ ?_ ?_
  · intro v hv hv0
    funext x y
    change v x y = 0
    by_contra hx
    have hz (k : ZMod p) (_ : k ∈ univ) : transform (fun x => v x y) k = 0 := by
      obtain ⟨j, hj⟩ := hcov k
      exact vanish_pair hv.1 (hv0 j) hj y
    have hn : (fun x => v x y) ≠ 0 := fun h => hx (congrFun h x)
    have hw := prime_uncertainty hp _ hn
    have hw0 : weight (transform (fun x => v x y)) = 0 := by
      unfold weight
      simp [hz]
    have hw1 : weight (fun x => v x y) ≤ p := by
      unfold weight
      exact (card_le_univ _).trans_eq (ZMod.card p)
    omega
  · intro j T hT hprev
    let P := univ.filter fun k : ZMod p => ∃ i < j, k = idx i ∨ k = -idx i
    let A := univ.filter fun y : ZMod q => P.card < (s y).card
    let U := LinearMap.range ((column (idx j)).domRestrict T)
    have hsp : ∀ w ∈ U, ∀ y, w y ≠ 0 → y ∈ A := by
      intro w hw y hy
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
      have hv := hT v.property
      refine mem_filter.mpr ⟨mem_univ _, revealed hp (idx j) (s y) P
        (fun x => v.val x y) (fun x => hv.2.1 x y) ?_ hy⟩
      intro k hk
      obtain ⟨i, hi, hk'⟩ := (mem_filter.mp hk).2
      exact vanish_pair hv.1 (hprev _ v.property i hi) hk' y
    have hfr : ∀ w ∈ U, ∀ k, transform w k ≠ 0 → k ∈ t (idx j) := by
      intro w hw k hk
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
      exact by_contra fun hn => hk ((hT v.property).2.2 (idx j) k hn)
    by_cases hj : idx j = 0
    · have hev : ∀ w ∈ U, ∀ y, w (-y) = w y := by
        intro w hw y
        obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
        have hneg : -idx j = idx j := by rw [hj, neg_zero]
        simpa only [LinearMap.domRestrict_apply, hneg] using column_neg (hT v.property).1 (idx j) y
      simp only [ite_eq_left hj]
      exact intersection_even hq A (t (idx j)) U hsp hfr hev hqo
    · simp only [ite_eq_right hj]
      exact intersection hq A (t (idx j)) U hsp hfr

end A36.Flags
