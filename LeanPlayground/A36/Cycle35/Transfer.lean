module

public import LeanPlayground.A36.ThreePrime.Transfer
public import LeanPlayground.A36.Cycle35.Rows
public import LeanPlayground.A36.Cycle35.Count

/-!
# Transfer the five-row support obstruction to characteristic zero

For seven columns the five Fourier slice sizes bound five multiplicities
after reduction modulo seven. The counting obstruction uses exactly these
bounds and the inclusion of the reduced support in the original support.
-/

@[expose] public section

namespace A36.Cycle35

open Finset IsLocalRing Polynomial PrimePower

/-- A nonempty sparse array on the 5 × 7 grid cannot have a Fourier transform
of the same weight with symmetric slice sizes. -/
theorem transfer {K : Type*} [Field K] [CharZero K]
    (w u : K) (hw : IsPrimitiveRoot w 5) (hu : IsPrimitiveRoot u 7)
    (F : ZMod 5 → ZMod 7 → K) (hpos : ∃ r j, F r j ≠ 0)
    (hrow : ∀ r, weight (F r) ≤ 3)
    (hcol : ∀ j, weight (fun r => F r j) ≤ 2)
    (A : ZMod 5 → ℕ) (heven : ∀ l, A (-l) = A l)
    (hsize : ∑ l, A l = weight (Function.uncurry F))
    (hfreq : ∀ l : ZMod 5, weight (fun i : ZMod 7 => ∑ j : ZMod 7,
      (∑ r : ZMod 5, F r j * w ^ (l.val * r.val)) * u ^ (i.val * j.val)) = A l) :
    False := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨V, c, f, hchar, hc, hf, hpos', hsupp⟩ := ThreePrime.rescale_grid 7 F hpos
  let W : V := ⟨w, ThreePrime.root_mem V (by decide : 0 < 5) hw.pow_eq_one⟩
  have hW : IsPrimitiveRoot (residue V W) 5 :=
    ThreePrime.primitive_reduce (p := 7) V (by decide : ¬ 7 ∣ 5) W hw
  let B := fun r j => residue V (f r j)
  have hm (l : ZMod 5) : (X - 1) ^ (7 - A l) ∣
      poly (fun j => ∑ r : ZMod 5, B r j * residue V W ^ (l.val * r.val)) :=
    ThreePrime.transfer_mode (p := 7) (d := 1) ⟨0, rfl⟩ V W u hu F f c hc hf l _ (hfreq l)
  exact count F B A hpos' hsupp hrow hcol heven hsize (rows _ hW B A hm)

end A36.Cycle35
