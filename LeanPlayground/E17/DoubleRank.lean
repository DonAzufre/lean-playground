module

public import LeanPlayground.E17.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination

/-!
# A vanishing mixed exterior product forces rank at most two

Consider a sum of two rows, taken in each of the two matrices. If the
resulting pair is independent, all rows of the first matrix lie in
its span. Otherwise polarizing the proportionality condition and
using the mixed-minor identities gives a rank-one factorization.
-/
@[expose] public noncomputable section
namespace E17.Double
open Matrix

def Mixed {d : ℕ} (x z : Matrix (Fin d) (Fin d) ℂ) (i j a b : Fin d) : ℂ :=
  x i a * z j b - x i b * z j a - x j a * z i b + x j b * z i a

variable {d : ℕ} {x z : Matrix (Fin d) (Fin d) ℂ}

private theorem two_rows (u v : Fin d → ℂ)
    (h : ∀ i a b, u a * z i b - u b * z i a - x i a * v b + x i b * v a = 0)
    (a b : Fin d) (hne : u a * v b - u b * v a ≠ 0) : x.rank ≤ 2 := by
  let D := u a * v b - u b * v a
  let L : Matrix (Fin d) (Fin 2) ℂ := Matrix.of fun i k =>
    if k = 0 then (v b * x i a - v a * x i b) / D else (u a * x i b - u b * x i a) / D
  let R : Matrix (Fin 2) (Fin d) ℂ := Matrix.of fun k j => if k = 0 then u j else v j
  have he : x = L * R := by
    ext i c
    simp [Matrix.mul_apply, Fin.sum_univ_two, L, R, D]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
    linear_combination u a * h i b c - u b * h i a c + u c * h i a b
  rw [he]
  exact (rank_mul_le_left L R).trans (L.rank_le_card_width.trans (Fintype.card_fin 2).le)

private theorem proportional (hz : z ≠ 0)
    (h : ∀ i j a b, Mixed x z i j a b = 0)
    (hzero : ∀ i j a b, (x i a + x j a) * (z i b + z j b) -
      (x i b + x j b) * (z i a + z j a) = 0) : x.rank ≤ 2 := by
  obtain ⟨j,b,hjb⟩ : ∃ j b, z j b ≠ 0 := by
    by_contra! he
    exact hz (Matrix.ext he)
  let u := fun i => x i b / z j b
  let v := fun a => z j a
  have he : x = vecMulVec u v := by
    ext i a
    rw [vecMulVec_apply]
    change x i a = x i b / z j b * z j a
    rw [div_mul_eq_mul_div, eq_div_iff hjb]
    unfold Mixed at h
    linear_combination (hzero i j a b)/2 - (hzero i i a b)/8 - (hzero j j a b)/8 + (h i j a b)/2
  rw [he]
  exact (rank_vecMulVec_le u v).trans (by decide)

/-- Any nonzero witness annihilated by all mixed minors forces rank at most two. -/
theorem rank_two (hz : z ≠ 0) (h : ∀ i j a b, Mixed x z i j a b = 0) : x.rank ≤ 2 := by
  by_cases he : ∀ i j a b, (x i a + x j a) * (z i b + z j b) -
      (x i b + x j b) * (z i a + z j a) = 0
  · exact proportional hz h he
  push Not at he
  obtain ⟨s,t,a,b,hab⟩ := he
  refine two_rows (x := x) (z := z) (fun c => x s c + x t c) (fun c => z s c + z t c)
    ?_ a b hab
  intro i a b
  unfold Mixed at h
  linear_combination h s i a b + h t i a b

end E17.Double
