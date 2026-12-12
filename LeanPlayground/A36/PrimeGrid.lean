module

public import LeanPlayground.A36.ThreePrime.Slices
public import LeanPlayground.A36.ThreePrime.Transfer

/-! # A uniform reduction for a prime factor and its coprime cofactor

For a mixed order q p, a transcendental phase at a mixing time forces a
nonzero sparse q by p array in characteristic p. The row Fourier modes admit
a joint bound on the sum of their widths. Reflection survives both reductions.
The cofactor q need not be prime.
-/

@[expose] public section

namespace A36.PrimeGrid

open Finset ThreePrime PrimePower IsLocalRing Polynomial

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- The entries surviving reduction need only form a subset of the original
support. We keep upper bounds on each row, each column and the total width. -/
def Admissible {K : Type} [Field K] (w : K) (B : ZMod q → ZMod p → K) : Prop :=
  IsPrimitiveRoot w q ∧ (∃ r j, B r j ≠ 0) ∧
  (∀ r j, B (-r) (-j) = B r j) ∧
  (∀ r, weight (B r) ≤ p / 2) ∧
  (∀ j, weight (fun r => B r j) ≤ q / 2) ∧
  ∃ A : ZMod q → ℕ, (∀ l, A (-l) = A l) ∧
    ∑ l, A l ≤ min (p * (q / 2)) (q * (p / 2)) ∧
    ∀ l : ZMod q, (X - 1) ^ (p - A l) ∣
      poly (fun j => ∑ r : ZMod q, B r j * w ^ (l.val * r.val))

private theorem bound {K : Type*} [Zero K] (B : ZMod q → ZMod p → K)
    (hr : ∀ r, weight (B r) ≤ p / 2)
    (hc : ∀ j, weight (fun r => B r j) ≤ q / 2) :
    weight (Function.uncurry B) ≤ min (p * (q / 2)) (q * (p / 2)) := by
  classical
  have hw : weight (Function.uncurry B) = ∑ r, weight (B r) := by
    simp only [weight, card_filter, Fintype.sum_prod_type]
    rfl
  have hw' : weight (Function.uncurry B) = ∑ j, weight (fun r => B r j) := by
    rw [hw]
    simp only [weight, card_filter]
    rw [sum_comm]
  apply le_min
  · rw [hw']
    simpa only [sum_const, card_univ, ZMod.card, smul_eq_mul] using
      sum_le_sum (s := univ) (fun j _ => hc j)
  · rw [hw]
    simpa only [sum_const, card_univ, ZMod.card, smul_eq_mul] using
      sum_le_sum (s := univ) (fun r _ => hr r)

variable [Fact p.Prime]

omit [NeZero p] in
private theorem mode {K : Type} [Field K]
    (V : ValuationSubring K) [CharP (ResidueField V) p]
    (w : V) {m : ℕ} [NeZero m] (hm : m = 1 * p) (u : K) (hu : IsPrimitiveRoot u m)
    (F : ZMod q → ZMod m → K) (f : ZMod q → ZMod m → V)
    (c : K) (hc : c ≠ 0) (hf : ∀ r j, (f r j : K) = c * F r j)
    (l : ZMod q) (a : ℕ)
    (hfreq : weight (fun i : ZMod m => ∑ j : ZMod m,
      (∑ r : ZMod q, F r j * (w : K) ^ (l.val * r.val)) * u ^ (i.val * j.val)) = a) :
    (X - 1) ^ (m - a) ∣ poly (fun j => ∑ r : ZMod q,
      residue V (f r j) * residue V w ^ (l.val * r.val)) := by
  subst m
  exact transfer_mode (p := p) (d := 1) ⟨0, rfl⟩ V w u hu F f c hc hf l a hfreq

/-- A necessary condition over a field of characteristic p. The width bounds
are measured in characteristic zero, before any entries are lost. -/
theorem necessary (hq : 1 < q) (hcop : Nat.Coprime q p) (t : ℝ)
    (hu : Uniform (phase (n := q * p) t)) (i : ZMod (q * p))
    (hi : Transcendental ℚ (phase t i)) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (w : K) (B : ZMod q → ZMod p → K),
      Admissible w B := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨V, _, f, s, ⟨b, hb⟩, hs, hw, _, hthin⟩ :=
    leading (one_lt_mul_of_lt_of_le hq hp.le) t hu i hi
  obtain ⟨w, u, A, h₁, h₂, hsym, hsize, hfreq⟩ := grid_slices hcop V f hs hw
  let F := fun r j => f (grid hcop (r,j))
  have hpos : ∃ r j, F r j ≠ 0 := by
    obtain ⟨⟨r,j⟩, rfl⟩ := (grid hcop).surjective b
    exact ⟨r,j,hb⟩
  have hr (r) : weight (F r) ≤ p / 2 := by
    have h := hthin _ _ (grid_prod_row hcop hp s r)
    rw [ZMod.card] at h
    change 2 * weight (F r) ≤ p at h
    omega
  have hc (j) : weight (fun r => F r j) ≤ q / 2 := by
    have h := hthin _ _ (grid_prod_col hcop hq s j)
    rw [ZMod.card] at h
    change 2 * weight (fun r => F r j) ≤ q at h
    omega
  obtain ⟨U, c, g, hchar, hne, hg, hpos', hsub⟩ := rescale_grid p F hpos
  let W : U := ⟨w, root_mem U (NeZero.pos q) h₁.pow_eq_one⟩
  have hd : ¬ p ∣ q := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hcop.symm
  let B := fun r j => residue U (g r j)
  refine ⟨ResidueField U, inferInstance, hchar, residue U W, B,
    primitive_reduce (p := p) U hd W h₁, hpos', ?_, ?_, ?_, A, hsym, ?_, ?_⟩
  · intro r j
    have hneg : F (-r) (-j) = F r j := by
      change f (grid hcop (-(r,j))) = f _
      rw [grid_neg, hs]
    exact congrArg (residue U) (Subtype.ext (by rw [hg, hg, hneg]))
  · exact fun r => (weight_le_of_support (hsub r)).trans (hr r)
  · exact fun j => (weight_le_of_support (fun r => hsub r j)).trans (hc j)
  · rw [hsize]
    exact bound F hr hc
  · intro l
    exact mode U W (one_mul p).symm u h₂ F g c hne hg l _ (hfreq l)

end A36.PrimeGrid
