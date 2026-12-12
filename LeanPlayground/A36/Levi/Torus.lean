module

public import LeanPlayground.A36.Spectrum
public import LeanPlayground.A36.Levi.Invariance
public import LeanPlayground.A36.ThreePrime.Fourier
import LeanPlayground.A36.ThreePrime.Grid
import LeanPlayground.A36.ThreePrime.Leading

/-!
# The algebraic locus of a uniformly mixing phase vector

The product of all coordinates is one, so each inverse coordinate
is a polynomial in the remaining coordinates. The character values
are algebraic. Consequently the reciprocal Fourier identity extends
from the original phase vector to its whole algebraic locus.
-/

@[expose] public noncomputable section

namespace A36.Levi

open MvPolynomial Finset ThreePrime

/-- The common zero set of the relations is closed in the usual topology. -/
theorem locus_closed {ι : Type} [Fintype ι] (z : ι → ℂ) : IsClosed (locus z) := by
  unfold locus
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun P => isClosed_iInter fun _ =>
    isClosed_eq (smooth_eval P).continuous continuous_const

/-- A polynomial equality at the original point holds everywhere on
its algebraic locus. -/
theorem locus_eq {ι : Type} {z x : ι → ℂ} (hx : x ∈ locus z)
    (P Q : MvPolynomial ι Coeff) (h : aeval z P = aeval z Q) :
    aeval x P = aeval x Q := by
  have he := hx (P-Q) (mem_ideal.mpr (by rw [map_sub, h, sub_self]))
  rwa [map_sub, sub_eq_zero] at he

variable {n : ℕ} [NeZero n]

/-- The polynomial constraints on phase vectors, including the reciprocal
identity with the unnormalized Fourier transform. -/
structure Torus (x : ZMod n → ℂ) : Prop where
  nz : ∀ j, x j ≠ 0
  even : ∀ j, x (-j) = x j
  prod : ∀ (p d : ℕ) [NeZero p], 1 < p → d*p=n → ∀ i : ZMod n,
    ∏ j : ZMod p, x (i + ↑d * ↑j.val) = 1
  pair : ∀ j, transform x j * transform (fun i => (x i)⁻¹) (-j) = n

private def root (j : ZMod n) : Coeff :=
  ⟨character j, mem_algebraicClosure_iff'.mpr
    (IsIntegral.of_pow (NeZero.pos n) (by rw [char_power]; exact isIntegral_one))⟩

private def fourierPoly (i : ZMod n) (Y : ZMod n → MvPolynomial (ZMod n) Coeff) :=
  ∑ j, Y j * C (root (i*j))

private theorem fourierPoly_eval (x : ZMod n → ℂ) (i : ZMod n)
    (Y : ZMod n → MvPolynomial (ZMod n) Coeff) :
    aeval x (fourierPoly i Y) = transform (fun j => aeval x (Y j)) i := by
  simp only [fourierPoly, map_sum, map_mul, aeval_C, transform]
  rfl

private def inversePoly (i : ZMod n) : MvPolynomial (ZMod n) Coeff :=
  ∏ j ∈ univ.erase i, X j

private theorem inversePoly_eval {x : ZMod n → ℂ} (h : ∏ j, x j = 1) (i : ZMod n) :
    aeval x (inversePoly i) = (x i)⁻¹ := by
  simp only [inversePoly, map_prod, aeval_X]
  exact eq_inv_of_mul_eq_one_left ((prod_erase_mul univ x (mem_univ i)).trans h)

/-- All points of the algebraic locus satisfy the phase product rules,
reflection symmetry, and the reciprocal Fourier identity. -/
theorem torus (hn : 1 < n) (t : ℝ) (hu : Uniform (phase (n := n) t))
    {x : ZMod n → ℂ} (hx : x ∈ locus (phase t)) : Torus x := by
  have hprod (p d : ℕ) [NeZero p] (hp : 1 < p) (hd : d*p=n) (i : ZMod n) :
      ∏ j : ZMod p, x (i + ↑d * ↑j.val) = 1 := by
    have h := locus_eq hx (∏ j : ZMod p, X (i + ↑d * ↑j.val)) 1
      (by simpa only [map_prod, aeval_X, map_one] using prod_stride hd hp t i)
    simpa only [map_prod, aeval_X, map_one] using h
  have hall : ∏ j, x j = 1 := by simpa using hprod n 1 hn (one_mul n) 0
  have horig : ∏ j : ZMod n, phase t j = 1 := by
    simpa using prod_stride (one_mul n) hn t 0
  refine ⟨fun j => prod_ne_zero_iff.mp (hall ▸ one_ne_zero) j (mem_univ j), ?_, hprod, ?_⟩
  · intro j
    simpa only [aeval_X] using locus_eq hx (X (-j)) (X j) (by rw [aeval_X, aeval_X, phase_neg])
  · intro j
    let P : MvPolynomial (ZMod n) Coeff := fourierPoly j X * fourierPoly (-j) inversePoly
    have h : aeval (phase t) P = aeval (phase t) (n : MvPolynomial (ZMod n) Coeff) := by
      simp only [P, map_mul, fourierPoly_eval, aeval_X, inversePoly_eval horig, map_natCast]
      exact transform_mul_inverse (norm_phase t) hu j
    simpa only [P, map_mul, fourierPoly_eval, aeval_X, inversePoly_eval hall, map_natCast]
      using locus_eq hx P n h

end A36.Levi
