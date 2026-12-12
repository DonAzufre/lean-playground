module

public import LeanPlayground.A36.HalfRank.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity

/-!
# Common estimates for the three grids

The frequency grid and the two grids of interpolation nodes differ by
fixed dilations. Their radius and separation can therefore be controlled
by one pair of constants. Adding reciprocal generators expresses each
sampled exponential as a monomial with nonnegative exponents.
-/

@[expose] public noncomputable section

namespace A36.HalfRank

open Finset

variable {d : ℕ}

/-- The interpolation node at a real lattice frequency. -/
def node (α : Fin d → ℝ) (t : ℝ) {N : ℕ} (u : Grid d N) : ℂ :=
  (t : ℂ) * Complex.I * (freq α u : ℂ)

/-- The positive sign gives the original exponential, the negative sign its inverse. -/
def signedExp (α : Fin d → ℝ) (t : ℝ) (p : Fin d × Bool) : ℂ :=
  let z := Complex.exp ((t : ℂ) * Complex.I * (α p.1 : ℂ))
  if p.2 then z else z⁻¹

theorem signedExp_norm (α : Fin d → ℝ) (t : ℝ) (p : Fin d × Bool) :
    ‖signedExp α t p‖ = 1 := by
  unfold signedExp
  split <;> simp [Complex.norm_exp]

variable {α : Fin d → ℝ} {T : Fin d → Fin d → Fin d → ℤ}

private theorem split_sign (z : ℂ) (hz : z ≠ 0) (n : ℤ) :
    z^n = z^n.toNat * (z⁻¹)^(-n).toNat := by
  have h := zpow_sub₀ hz (n.toNat : ℤ) ((-n).toNat : ℤ)
  rwa [Int.toNat_sub_toNat_neg, zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow] at h

/-- Sampling a lattice exponential on a grid multiplies the two integer
coordinate radii, up to a factor determined by the multiplication table. -/
theorem monomials (hT : ∀ i j, α i * α j = ∑ k, (T i j k : ℝ) * α k) (t : ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ {N L : ℕ} (u : Grid d N) (v : Grid d L),
      ∃ b : Fin d × Bool → ℕ, (∀ p, b p ≤ M*N*L) ∧
        Complex.exp ((freq α u : ℂ) * node α t v) = ∏ p, signedExp α t p ^ b p := by
  obtain ⟨M,hM,h⟩ := mulCoord_bound T
  refine ⟨M,hM,?_⟩
  intro N L u v
  let m := mulCoord T u v
  refine ⟨fun p => if p.2 then (m p.1).toNat else (-m p.1).toNat, ?_, ?_⟩
  · intro p
    have hm : (m p.1).natAbs ≤ M*N*L := h u v p.1
    dsimp only
    split <;> omega
  rw [node, exp_mul hT, Fintype.prod_prod_type]
  refine prod_congr rfl fun k _ => ?_
  rw [Fintype.prod_bool]
  exact split_sign _ (Complex.exp_ne_zero _) _

private theorem scaled_grid (hα : LinearIndependent ℚ α)
    (hT : ∀ i j, α i * α j = ∑ k, (T i j k : ℝ) * α k)
    {A : ℕ} (hA : 1 ≤ A) {z : ℂ} (hz : z ≠ 0) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ N : ℕ,
      (∀ i : Grid d (A*N), ‖z * (freq α i : ℂ)‖ ≤ R * N) ∧
      (∀ i j : Grid d (A*N), i ≠ j → δ / (N:ℝ)^(d-1) ≤
        ‖z * (freq α i : ℂ) - z * (freq α j : ℂ)‖) := by
  obtain ⟨C,hC,hb⟩ := freq_bound α
  obtain ⟨c,hc,hs⟩ := freq_sep hα hT
  refine ⟨‖z‖ * C * A, ‖z‖ * c / (A : ℝ)^(d-1), by positivity, by positivity, ?_⟩
  intro N
  constructor
  · intro i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_mul] using hb i) (norm_nonneg _)
  · intro i j hij
    rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      div_div, ← mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_mul] using hs i j hij)
      (norm_nonneg _)

private theorem relax {ι : Type} {N d : ℕ} (z : ι → ℂ) {R δ R' δ' : ℝ}
    (hr : R ≤ R') (hs : δ' ≤ δ)
    (h : (∀ i, ‖z i‖ ≤ R * N) ∧
      (∀ i j, i ≠ j → δ / (N:ℝ)^(d-1) ≤ ‖z i - z j‖)) :
    (∀ i, ‖z i‖ ≤ R' * N) ∧
      (∀ i j, i ≠ j → δ' / (N:ℝ)^(d-1) ≤ ‖z i - z j‖) :=
  ⟨fun i => (h.1 i).trans (mul_le_mul_of_nonneg_right hr (by positivity)),
    fun i j hij => (div_le_div_of_nonneg_right hs (by positivity)).trans (h.2 i j hij)⟩

/-- Common radius and separation constants for the frequency grid and both
interpolation grids, valid at every scale. -/
theorem grids (hα : LinearIndependent ℚ α)
    (hT : ∀ i j, α i * α j = ∑ k, (T i j k : ℝ) * α k)
    {t : ℝ} (ht : t ≠ 0) {A S : ℕ} (hA : 1 ≤ A) (hS : 1 ≤ S) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ N : ℕ,
      (∀ i : Grid d (A*N), ‖(freq α i : ℂ)‖ ≤ R * N) ∧
      (∀ i j : Grid d (A*N), i ≠ j → δ / (N:ℝ)^(d-1) ≤ ‖(freq α i : ℂ) - (freq α j : ℂ)‖) ∧
      (∀ i : Grid d N, ‖node α t i‖ ≤ R * N) ∧
      (∀ i j : Grid d N, i ≠ j → δ / (N:ℝ)^(d-1) ≤ ‖node α t i - node α t j‖) ∧
      (∀ i : Grid d (S*N), ‖node α t i‖ ≤ R * N) ∧
      (∀ i j : Grid d (S*N), i ≠ j → δ / (N:ℝ)^(d-1) ≤ ‖node α t i - node α t j‖) := by
  have hz : (t : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  obtain ⟨R₁,δ₁,hr₁,hs₁,h₁⟩ := scaled_grid hα hT hA (one_ne_zero : (1 : ℂ) ≠ 0)
  obtain ⟨R₂,δ₂,hr₂,hs₂,h₂⟩ := scaled_grid hα hT (A := 1) le_rfl hz
  obtain ⟨R₃,δ₃,hr₃,hs₃,h₃⟩ := scaled_grid hα hT hS hz
  let R := max R₁ (max R₂ R₃)
  let δ := min δ₁ (min δ₂ δ₃)
  refine ⟨R,δ,hr₁.trans_le (le_max_left _ _), lt_min hs₁ (lt_min hs₂ hs₃), ?_⟩
  intro N
  simp only [one_mul] at h₁
  specialize h₂ N
  rw [Nat.one_mul] at h₂
  have f := relax (fun i : Grid d (A*N) => (freq α i : ℂ))
    (show R₁ ≤ R from le_max_left _ _) (show δ ≤ δ₁ from min_le_left _ _) (h₁ N)
  have g := relax (fun i : Grid d N => node α t i)
    (show R₂ ≤ R from le_max_of_le_right (le_max_left _ _))
    (show δ ≤ δ₂ from min_le_of_right_le (min_le_left _ _)) h₂
  have k := relax (fun i : Grid d (S*N) => node α t i)
    (show R₃ ≤ R from le_max_of_le_right (le_max_right _ _))
    (show δ ≤ δ₃ from min_le_of_right_le (min_le_right _ _)) (h₃ N)
  exact ⟨f.1,f.2,g.1,g.2,k⟩

end A36.HalfRank
