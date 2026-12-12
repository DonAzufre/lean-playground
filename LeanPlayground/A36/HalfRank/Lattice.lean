module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frequencies in a multiplicatively closed lattice

For a real basis over the rationals with integral structure constants,
multiplication by a nonzero lattice element is an injective integer matrix.
Its determinant has absolute value at least one. Bounding the cofactors
then gives a uniform separation estimate for the grid of frequencies.
-/

@[expose] public noncomputable section

namespace A36.HalfRank

open Finset Matrix

/-- The integer box with side length `N` in dimension `d`. -/
abbrev Grid (d N : ℕ) := Fin d → Fin N

theorem grid_card (d N : ℕ) : Fintype.card (Grid d N) = N ^ d := by
  simp [Grid]

variable {d N M : ℕ}

/-- The frequency indexed by a grid point. -/
def freq (α : Fin d → ℝ) (u : Grid d N) : ℝ := ∑ i, ((u i).val : ℝ) * α i

private def value (α : Fin d → ℝ) (x : Fin d → ℤ) : ℝ := ∑ i, (x i : ℝ) * α i

private def coords (u : Grid d N) (i : Fin d) : ℤ := (u i).val

private theorem value_coords (α : Fin d → ℝ) (u : Grid d N) :
    value α (coords u) = freq α u := by
  simp [value, coords, freq]

private theorem value_bound (α : Fin d → ℝ) (x : Fin d → ℤ) (B : ℕ)
    (hx : ∀ i, (x i).natAbs ≤ B) :
    |value α x| ≤ (1 + ∑ i, |α i|) * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ (∑ i, |α i|) * B := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h : |x i| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hx i
      exact_mod_cast h
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- All frequencies in the box grow at most linearly with its side length. -/
theorem freq_bound (α : Fin d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} (u : Grid d N), |freq α u| ≤ C * N := by
  refine ⟨1 + ∑ i, |α i|, by positivity, ?_⟩
  intro N u
  rw [← value_coords]
  exact value_bound α _ N fun i => by simp [coords]

private def mulMatrix (T : Fin d → Fin d → Fin d → ℤ) (x : Fin d → ℤ) :
    Matrix (Fin d) (Fin d) ℤ := Matrix.of fun k j => ∑ i, x i * T i j k

/-- Integral coordinates for the product of two grid frequencies. -/
def mulCoord (T : Fin d → Fin d → Fin d → ℤ) (u : Grid d N) (v : Grid d M) :
    Fin d → ℤ := fun k => ∑ j, (∑ i, ((u i).val : ℤ) * T i j k) * (v j).val

variable {α : Fin d → ℝ} {T : Fin d → Fin d → Fin d → ℤ}

private theorem value_mulVec (hT : ∀ i j, α i * α j = ∑ k, (T i j k : ℝ) * α k)
    (x y : Fin d → ℤ) :
    value α (mulMatrix T x *ᵥ y) = value α x * value α y := by
  simp only [value, mulMatrix, mulVec, dotProduct, of_apply, Int.cast_sum, Int.cast_mul, sum_mul]
  rw [sum_comm]
  conv_rhs =>
    rw [← sum_mul, mul_comm, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show (y j : ℝ) * α j * (x i * α i) = y j * x i * (α i * α j) by ring, hT, mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- The multiplication table computes products exactly. -/
theorem freq_mul (hT : ∀ i j, α i * α j = ∑ k, (T i j k : ℝ) * α k)
    (u : Grid d N) (v : Grid d M) :
    freq α u * freq α v = ∑ k, (mulCoord T u v k : ℝ) * α k := by
  rw [← value_coords, ← value_coords, ← value_mulVec hT]
  rfl

/-- Exponential evaluation converts grid products into Laurent monomials. -/
theorem exp_mul (hT : ∀ i j, α i * α j = ∑ k, (T i j k : ℝ) * α k)
    (t : ℝ) (u : Grid d N) (v : Grid d M) :
    Complex.exp ((freq α u : ℂ) * ((t : ℂ) * Complex.I * (freq α v : ℂ))) =
      ∏ k, Complex.exp ((t : ℂ) * Complex.I * (α k : ℂ)) ^ mulCoord T u v k := by
  rw [mul_left_comm, ← Complex.ofReal_mul, freq_mul hT, Complex.ofReal_sum, mul_sum,
    Complex.exp_sum]
  refine prod_congr rfl fun k _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, mul_left_comm, Complex.exp_int_mul]

private theorem table_bound (T : Fin d → Fin d → Fin d → ℤ) :
    ∃ B : ℕ, 0 < B ∧ ∀ i j k, (T i j k).natAbs ≤ B := by
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun x : Fin d × Fin d × Fin d => (T x.1 x.2.1 x.2.2).natAbs)).bddAbove
  exact ⟨B + 1, Nat.succ_pos _, fun i j k => (hB ⟨(i,j,k), rfl⟩).trans (Nat.le_succ _)⟩

private theorem matrix_bound {B : ℕ} (hB : ∀ i j k, (T i j k).natAbs ≤ B)
    {x : Fin d → ℤ} (hx : ∀ i, (x i).natAbs ≤ N) (k j : Fin d) :
    (mulMatrix T x k j).natAbs ≤ d * B * N := by
  simp only [mulMatrix, of_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, N * B := by
      exact sum_le_sum fun i _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hx i) (hB i j k)
    _ = _ := by simp [mul_comm, mul_left_comm]

/-- The coordinate radius of the product is at most a constant times `N * M`. -/
theorem mulCoord_bound (T : Fin d → Fin d → Fin d → ℤ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {N M : ℕ} (u : Grid d N) (v : Grid d M) k,
      (mulCoord T u v k).natAbs ≤ C * N * M := by
  obtain ⟨B, _, hB⟩ := table_bound T
  refine ⟨d * d * B + 1, Nat.succ_pos _, ?_⟩
  intro N M u v k
  unfold mulCoord
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin d, d * B * N * M := by
      refine sum_le_sum fun j _ => ?_
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (matrix_bound hB (x := coords u)
        (fun i => by simp [coords]) k j)
        (by simp)
    _ = d * d * B * N * M := by simp [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

private theorem value_ne_zero (hα : LinearIndependent ℚ α) {x : Fin d → ℤ} (hx : x ≠ 0) :
    value α x ≠ 0 := by
  intro h
  apply hx
  exact funext (Fintype.linearIndependent_iff.mp (hα.restrict_scalars' ℤ) x
    (by simpa only [value, zsmul_eq_mul] using h))

private theorem det_ne_zero (hα : LinearIndependent ℚ α)
    (hT : ∀ i j, α i * α j = ∑ k, (T i j k : ℝ) * α k)
    {x : Fin d → ℤ} (hx : x ≠ 0) :
    (mulMatrix T x).det ≠ 0 := by
  intro h
  obtain ⟨y, hy, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply mul_ne_zero (value_ne_zero hα hx) (value_ne_zero hα hy)
  rw [← value_mulVec hT, he]
  simp [value]

private theorem det_bound {A : Matrix (Fin d) (Fin d) ℤ} {B : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ B) : A.det.natAbs ≤ d.factorial * B ^ d := by
  rw [Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), B ^ d := by
      refine sum_le_sum fun σ _ => ?_
      rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul, Int.natAbs_prod]
      simpa using (prod_le_prod (s := univ) (g := fun _ : Fin d => B)
        (fun i _ => hA (σ i) i))
    _ = _ := by simp [Fintype.card_perm]

private theorem adj_bound {A : Matrix (Fin (d+1)) (Fin (d+1)) ℤ} {B : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ B) (i j : Fin (d+1)) :
    (A.adjugate i j).natAbs ≤ d.factorial * B ^ d := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Int.natAbs_mul, Int.natAbs_pow]
  simpa using (det_bound (A := A.submatrix j.succAbove i.succAbove)
    (fun k l => hA _ _))

private theorem value_adj (hT : ∀ i j, α i * α j = ∑ k, (T i j k : ℝ) * α k)
    (x : Fin d → ℤ) (j : Fin d) :
    value α x * value α ((mulMatrix T x).adjugate.col j) =
      ((mulMatrix T x).det : ℝ) * α j := by
  rw [← value_mulVec hT, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec,
    Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [value, Pi.single_apply]

private theorem lower_succ {α : Fin (d+1) → ℝ} {T : Fin (d+1) → Fin (d+1) → Fin (d+1) → ℤ}
    (hα : LinearIndependent ℚ α)
    (hT : ∀ i j, α i * α j = ∑ k, (T i j k : ℝ) * α k) :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ}, 0 < N → ∀ x : Fin (d+1) → ℤ, x ≠ 0 →
      (∀ i, (x i).natAbs ≤ N) → c / (N : ℝ) ^ d ≤ |value α x| := by
  obtain ⟨B, hB, hb⟩ := table_bound T
  let C := (1 + ∑ i, |α i|) * (d.factorial * (((d + 1) * B : ℕ) : ℝ) ^ d)
  have hC : 0 < C := by
    have := Nat.factorial_pos d
    unfold C
    positivity
  refine ⟨|α 0| / C, div_pos (abs_pos.mpr (hα.ne_zero _)) hC, ?_⟩
  intro N hN x hx hxN
  let A := mulMatrix T x
  have hdet : 1 ≤ |(A.det : ℝ)| := by
    exact_mod_cast Int.one_le_abs (det_ne_zero hα hT hx)
  have hcol : |value α (A.adjugate.col 0)| ≤ C * (N : ℝ) ^ d := by
    refine (value_bound α _ _ (fun i => adj_bound (matrix_bound hb hxN) i 0)).trans ?_
    unfold C
    push_cast
    rw [mul_pow (_ * _) (N : ℝ)]
    exact le_of_eq (by ring)
  rw [div_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ |(A.det : ℝ)| * |α 0| := le_mul_of_one_le_left (abs_nonneg _) hdet
    _ = |value α x| * |value α (A.adjugate.col 0)| := by
      rw [← abs_mul, ← abs_mul, value_adj hT]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcol (abs_nonneg _)

/-- Uniform separation of distinct frequencies in the same box. -/
theorem freq_sep (hα : LinearIndependent ℚ α)
    (hT : ∀ i j, α i * α j = ∑ k, (T i j k : ℝ) * α k) :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ} (u v : Grid d N), u ≠ v →
      c / (N : ℝ) ^ (d - 1) ≤ |freq α u - freq α v| := by
  cases d with
  | zero =>
    exact ⟨1, zero_lt_one, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  | succ d =>
    obtain ⟨c, hc, h⟩ := lower_succ hα hT
    refine ⟨c, hc, ?_⟩
    intro N u v huv
    let x := coords u - coords v
    have hx : x ≠ 0 := by
      intro e
      apply huv
      funext i
      apply Fin.ext
      exact_mod_cast (show ((u i).val : ℤ) = (v i).val from congrFun (sub_eq_zero.mp e) i)
    have hb (i : Fin (d+1)) : (x i).natAbs ≤ N := by
      simp only [x, Pi.sub_apply, coords]
      have := (u i).isLt
      have := (v i).isLt
      omega
    have he : value α x = freq α u - freq α v := by
      simp [value, x, coords, freq, sub_mul, sum_sub_distrib]
    rw [← he]
    exact h (Fin.pos (u 0)) x hx hb

end A36.HalfRank
