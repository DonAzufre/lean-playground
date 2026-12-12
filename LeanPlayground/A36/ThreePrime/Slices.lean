module

public import LeanPlayground.A36.ThreePrime.Leading
public import LeanPlayground.A36.ThreePrime.Count
public import LeanPlayground.A36.ThreePrime.Grid

/-! # Counting frequency slices in rectangular coordinates

On a cycle of length `3m` with `3 ∤ m`, a top support contains at most
one point in each triple. The Fourier support therefore has size at most
`m`. Reflection pairs its two nontrivial slices.
-/

@[expose] public section

namespace A36.ThreePrime
open Finset IsLocalRing

variable {m : ℕ} [NeZero m]

theorem slices (hc : Nat.Coprime 3 m) (V : ValuationSubring ℂ)
    [CharZero (ResidueField V)] (f : ZMod (3*m) → ResidueField V)
    (hs : ∀ i, f (-i) = f i) (heq : weight f = weight (reducedDFT V f))
    (hcol : ∀ r s j, f (grid hc (r,j)) ≠ 0 → f (grid hc (s,j)) ≠ 0 → r = s) :
    ∃ (w u : ResidueField V) (a b : ℕ), IsPrimitiveRoot w 3 ∧ IsPrimitiveRoot u m ∧
      a + 2*b ≤ m ∧ ∀ l : ZMod 3, weight (fun i : ZMod m => ∑ j : ZMod m,
        (∑ r : ZMod 3, f (grid hc (r,j)) * w ^ (l.val * r.val)) * u ^ (i.val * j.val)) =
        if l = 0 then a else b := by
  let F (r : ZMod 3) (j : ZMod m) := f (grid hc (r,j))
  let H (l : ZMod 3) (i : ZMod m) := reducedDFT V f (grid hc (l,i))
  have hHF : weight (Function.uncurry H) ≤ m := by
    rw [weight_equiv (Function.uncurry H) (reducedDFT V f) (grid hc) (fun _ => rfl), ← heq,
      ← weight_equiv (Function.uncurry F) f (grid hc) (fun _ => rfl)]
    exact weight_le_of_col F hcol
  have h12 : weight (H 1) = weight (H 2) := by
    refine weight_equiv _ _ (Equiv.neg _) fun i => ?_
    have hi : ((2 : ZMod 3), -i) = -((1 : ZMod 3), i) := Prod.ext (by decide : (2 : ZMod 3) = -1) rfl
    simp only [H, Equiv.neg_apply, hi, grid_neg, reducedDFT_even V f hs]
  obtain ⟨x, y, hx, hy, hxy⟩ := grid_character hc
  obtain ⟨w, hw, hwr⟩ := root_lift V hx
  obtain ⟨u, hu, hur⟩ := root_lift V hy
  refine ⟨residue V w, residue V u, weight (H 0), weight (H 1), hwr, hur, ?_, ?_⟩
  · rw [weight_grid, ← h12] at hHF
    omega
  intro l
  have hK (i j : ZMod m) (r : ZMod 3) :
      charLift V (grid hc (l,i) * grid hc (r,j)) =
        w ^ (l.val * r.val) * u ^ (i.val * j.val) := by
    apply V.subtype_injective
    rw [map_mul, map_pow, map_pow]
    change character (grid hc (l,i) * grid hc (r,j)) =
      (w : ℂ) ^ (l.val * r.val) * (u : ℂ) ^ (i.val * j.val)
    rw [hw, hu]
    exact hxy _ _
  have hH (i : ZMod m) : H l i = ∑ j : ZMod m,
      (∑ r : ZMod 3, f (grid hc (r,j)) * residue V w ^ (l.val * r.val)) *
        residue V u ^ (i.val * j.val) := by
    unfold H reducedDFT
    rw [← Equiv.sum_comp (grid hc), Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [hK, map_mul, map_pow, map_pow, mul_comm _ (f _), mul_assoc]
  simp_rw [← hH]
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := (by decide : ∀ l : ZMod 3, l = 0 ∨ l = 1 ∨ l = 2) l
  rcases hl with rfl | rfl | rfl <;> simp [h12, show (2 : ZMod 3) ≠ 0 by decide]

end A36.ThreePrime
