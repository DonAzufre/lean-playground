module

public import LeanPlayground.A36.Cycle65.Odd
public import LeanPlayground.A36.Cycle65.Joint
public import LeanPlayground.A36.Cycle65.Paley

/-! # From the surviving support in one extreme to two narrow slices -/

@[expose] public section

namespace A36.Cycle65
open scoped Classical
open Finset

variable {K : Type} [Field K]

theorem double_mode (w : K) (hw : IsPrimitiveRoot w 5)
    (F : ZMod 5 → ZMod 13 → K) (l : ZMod 5) :
    mode (w ^ 2) F l = mode w F (2*l) := by
  have hh (r : ZMod 5) : (w ^ 2) ^ (l.val * r.val) = w ^ ((2 * l).val * r.val) := by
    rw [← pow_mul, ← Nat.mul_assoc, pow_mul w (2 * l.val), pow_mul w (2 * l).val]
    have h2 : w ^ (2 * l).val = w ^ (2 * l.val) := FiveThree.chi_mul hw 2 l
    rw [h2]
  funext j
  simp only [mode, hh]

theorem double_freq (w u : K) (hw : IsPrimitiveRoot w 5)
    (F : ZMod 5 → ZMod 13 → K) (l : ZMod 5) :
    freq (w ^ 2) u F l = freq w u F (2*l) := by
  funext i
  change (∑ j : ZMod 13, mode (w ^ 2) F l j * u ^ (i.val*j.val)) = _
  rw [double_mode w hw]
  rfl

/-- The frequency pair with at least eight entries determines the choice
of primitive fifth root in the proof that the column sums vanish. -/
theorem narrow [CharZero K] (w u : K) (hw : IsPrimitiveRoot w 5) (hu : IsPrimitiveRoot u 13)
    (F : ZMod 5 → ZMod 13 → K) (hsym : ∀ r j, F (-r) (-j) = F r j)
    (hcol : ∀ j, weight (fun r => F r j) ≤ 2)
    (ε : ZMod 13) (he : ε = 1 ∨ ε = -1)
    (h1 : ∀ j, F 1 j ≠ 0 ↔ j^6 = ε) (h2 : ∀ j, F 2 j ≠ 0 ↔ j^6 = -ε)
    (hcount : weight (Function.uncurry F) = if F 0 0 = 0 then 24 else 25)
    (T : ZMod 5 → ℕ) (ht : ∀ l, T (-l) = T l)
    (hsize : ∑ l, T l = weight (Function.uncurry F))
    (hfreq : ∀ l, weight (freq w u F l) = T l)
    (hlarge : 8 ≤ T 1 ∧ 2 ≤ T 2 ∨ 8 ≤ T 2 ∧ 2 ≤ T 1) :
    Narrow w u F := by
  classical
  rw [show (univ : Finset (ZMod 5)) = {0, 1, -1, 2, -2} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_pair (by decide), ht, ht, hcount] at hsize
  have hle : T 0 + 2 * T 1 + 2 * T 2 ≤ 25 := by split at hsize <;> omega
  have ho : ∀ r j, F (-r) j = -F r j := by
    rcases hlarge with h|h
    · exact odd w u hw hu F hsym hcol ε he h1 h2 (T 0) (T 2)
        (by omega) (by omega) (by omega) (hfreq 0) (hfreq 2)
    · refine odd (w^2) u (hw.pow_of_coprime 2 (by decide)) hu F hsym hcol ε he h1 h2
        (T 0) (T 1) (by omega) (by omega) (by omega) ?_ ?_
      · rw [double_freq w u hw, mul_zero, hfreq]
      · rw [double_freq w u hw, show (2*2 : ZMod 5) = -1 by decide, hfreq, ht]
  have hz (j) : ∑ r, F r j = 0 := by
    have h : (∑ r, F r j) = ∑ r : ZMod 5, F (-r) j := (Equiv.sum_comp (Equiv.neg _) _).symm
    simp only [ho, sum_neg_distrib, eq_neg_iff_add_eq_zero, ← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have h0 : T 0 = 0 := by
    rw [← hfreq]
    simp [weight, freq, hz]
  have h00 : F 0 0 = 0 := by
    have h := ho 0 0
    rw [neg_zero, eq_neg_iff_add_eq_zero, ← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  rw [ite_eq_left h00] at hsize
  refine ⟨?_, by rw [hfreq, hfreq]; omega⟩
  rcases hlarge with h|h
  · exact Or.inl ⟨paley w u hw hu F hsym ho ε he h1 h2 1 2 (.inl ⟨rfl, rfl⟩),
      by rw [hfreq]; omega⟩
  · exact Or.inr ⟨paley w u hw hu F hsym ho ε he h1 h2 2 1 (.inr ⟨rfl, rfl⟩),
      by rw [hfreq]; omega⟩

end A36.Cycle65
