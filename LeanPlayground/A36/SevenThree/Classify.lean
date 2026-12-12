module

public import LeanPlayground.A36.SevenThree.Constraint
public import LeanPlayground.A36.Ternary.Transfer

/-!
# Necessary frequency and column sizes on a seven-row grid

The two moments force two large frequency slices and two full columns
in the same block of three. The individual label bounds from reduction
transfer the column sizes back to characteristic zero.
-/

@[expose] public section

namespace A36.SevenThree

/-- A sparse grid preserving its Fourier weight must have a nonzero
frequency `a` with more than `2 * d` entries, more than `d` entries
at frequency `3 * a`, and two columns of size three in one block. -/
theorem classify {d : ℕ} [NeZero (d * 3)] {K : Type} [Field K] [CharZero K]
    (hd : ∃ k : ℕ, d = 3 ^ k)
    (w u : K) (hw : IsPrimitiveRoot w 7) (hu : IsPrimitiveRoot u (d * 3))
    (F : ZMod 7 → ZMod (d * 3) → K) (hpos : ∃ r j, F r j ≠ 0)
    (hrow : ∀ r, ∀ s < d, weight (fun i : ZMod 3 => F r ↑(s + d * i.val)) ≤ 1)
    (hcol : ∀ j, weight (fun r => F r j) ≤ 3)
    (T : ZMod 7 → ℕ) (hsym : ∀ l, T (-l) = T l)
    (hsize : ∑ l, T l = weight (Function.uncurry F))
    (hfreq : ∀ l : ZMod 7, weight (fun i : ZMod (d * 3) => ∑ j : ZMod (d * 3),
      (∑ r : ZMod 7, F r j * w ^ (l.val * r.val)) * u ^ (i.val * j.val)) = T l) :
    (∃ a : ZMod 7, a ≠ 0 ∧ 2 * d < T a ∧ d < T (3 * a)) ∧
      ∃ s < d, ∃ i j : ZMod 3, i ≠ j ∧
        3 ≤ weight (fun r => F r ↑(s + d * i.val)) ∧
        3 ≤ weight (fun r => F r ↑(s + d * j.val)) := by
  obtain ⟨hsum, s, hs, L, _, _, v, x, σ, hv, hx, hσ, h0, h1⟩ :=
    Ternary.reduction (by decide : ¬ 3 ∣ 7) hd w u hw hu F hpos hrow T hsize hfreq
  obtain ⟨ha, i, j, hij, hi, hj⟩ :=
    constraint hv T hsym hsum x σ hx (fun j => (hσ j).trans (hcol _)) h0 h1
  exact ⟨ha, s, hs, i, j, hij, hi.trans (hσ i), hj.trans (hσ j)⟩

end A36.SevenThree
