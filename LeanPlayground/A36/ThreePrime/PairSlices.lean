module

public import LeanPlayground.A36.ThreePrime.Slices

/-!
# Disjoint Fourier slices with common roots

The same rectangular coordinates and roots of unity apply simultaneously
to both inputs. A disjoint pair of transforms therefore remains disjoint
at every individual frequency of the rectangular grid.
-/

@[expose] public section

namespace A36.ThreePrime

open IsLocalRing

/-- Simultaneous form of `grid_slices`, retaining the pointwise
disjointness of the reduced Fourier transforms. -/
theorem grid_slices_pair {m : ℕ} [NeZero m] {q : ℕ} [NeZero q]
    (hc : Nat.Coprime q m) (V : ValuationSubring ℂ) [CharZero (ResidueField V)]
    (f g : ZMod (q*m) → ResidueField V)
    (hsf : ∀ i, f (-i) = f i) (hwf : weight f = weight (reducedDFT V f))
    (hsg : ∀ i, g (-i) = g i) (hwg : weight g = weight (reducedDFT V g))
    (hdis : ∀ j, reducedDFT V f j ≠ 0 → reducedDFT V g j ≠ 0 → False) :
    ∃ (w u : ResidueField V) (T U : ZMod q → ℕ),
      IsPrimitiveRoot w q ∧ IsPrimitiveRoot u m ∧
      (∀ l, T (-l) = T l) ∧ (∑ l, T l) = weight (fun i => f (grid hc i)) ∧
      (∀ l : ZMod q, weight (fun i : ZMod m => ∑ j : ZMod m,
        (∑ r : ZMod q, f (grid hc (r,j)) * w ^ (l.val * r.val)) * u ^ (i.val * j.val)) =
        T l) ∧
      (∀ l, U (-l) = U l) ∧ (∑ l, U l) = weight (fun i => g (grid hc i)) ∧
      (∀ l : ZMod q, weight (fun i : ZMod m => ∑ j : ZMod m,
        (∑ r : ZMod q, g (grid hc (r,j)) * w ^ (l.val * r.val)) * u ^ (i.val * j.val)) =
        U l) ∧
      ∀ (l : ZMod q) (i : ZMod m),
        (∑ j : ZMod m, (∑ r : ZMod q, f (grid hc (r,j)) * w ^ (l.val * r.val)) *
          u ^ (i.val * j.val)) ≠ 0 →
        (∑ j : ZMod m, (∑ r : ZMod q, g (grid hc (r,j)) * w ^ (l.val * r.val)) *
          u ^ (i.val * j.val)) ≠ 0 → False := by
  obtain ⟨w, u, hw, hu, h⟩ := grid_reducedDFT hc V
  obtain ⟨hf, hsf'⟩ := grid_weights hc V f hsf hwf
  obtain ⟨hg, hsg'⟩ := grid_weights hc V g hsg hwg
  refine ⟨w, u, _, _, hw, hu, hf, hsf', ?_, hg, hsg', ?_, ?_⟩
  · intro l
    simp_rw [h f l]
  · intro l
    simp_rw [h g l]
  · intro l i
    rw [← h f l i, ← h g l i]
    exact hdis _

end A36.ThreePrime
