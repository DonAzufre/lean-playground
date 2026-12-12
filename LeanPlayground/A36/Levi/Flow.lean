module

public import LeanPlayground.A36.Levi.Fields
public import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic

/-!
# Integral curves of polynomial vector fields

We use real time with complex coefficients. Both a direction and its
multiple by the imaginary unit give real integral curves.
-/

@[expose] public noncomputable section

namespace A36.Levi

open MvPolynomial Finset Filter Topology

variable {ι : Type} [Fintype ι] {r : ℕ}

def vel (V : Fin r → ι → MvPolynomial ι Coeff) (c : Fin r → ℂ) (x : ι → ℂ) : ι → ℂ :=
  fun j => ∑ i, c i * aeval x (V i j)

theorem smooth_eval (P : MvPolynomial ι Coeff) :
    ContDiff ℝ 1 (fun x : ι → ℂ => aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact contDiff_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a i ha =>
    simp only [map_mul, aeval_X]
    exact ha.mul (contDiff_apply ℝ (fun _ : ι => ℂ) i)

theorem exists_flow (V : Fin r → ι → MvPolynomial ι Coeff) (c : Fin r → ℂ) (x : ι → ℂ) :
    ∃ γ : ℝ → ι → ℂ, γ 0 = x ∧ ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt γ (vel V c (γ t)) t := by
  have h : ContDiff ℝ 1 (vel V c) := by
    apply contDiff_pi.mpr
    intro j
    simp only [vel]
    exact ContDiff.sum fun i _ => contDiff_const.mul (smooth_eval (V i j))
  obtain ⟨γ,hγ,ε,hε,he⟩ :=
    (h.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  exact ⟨γ,hγ,mem_of_superset (Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)) he⟩

theorem along {γ : ℝ → ι → ℂ} {v : ι → ℂ} {t : ℝ} (h : HasDerivAt γ v t)
    (P : MvPolynomial ι Coeff) :
    HasDerivAt (fun u => aeval (γ u) P) (∑ j, v j * aeval (γ t) (pderiv j P)) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp only [pderiv_C, map_zero, mul_zero, sum_const_zero, aeval_C]; exact hasDerivAt_const _ _
  | add a b ha hb =>
    simp only [map_add, mul_add, sum_add_distrib]
    exact ha.add hb
  | mul_X a i ha =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X, mul_add, sum_add_distrib]
    have he : (∑ j, v j * (aeval (γ t) a * aeval (γ t) (pderiv j (X i : MvPolynomial ι Coeff)))) =
        aeval (γ t) a * v i := by
      rw [sum_eq_single i]
      · rw [pderiv_X_self, map_one, mul_one, mul_comm]
      · intro j _ hj
        rw [pderiv_X_of_ne hj.symm, map_zero, mul_zero, mul_zero]
      · exact fun h => (h (mem_univ i)).elim
    rw [he]
    simp only [← mul_assoc, ← sum_mul]
    exact ha.mul (hasDerivAt_pi.mp h i)

end A36.Levi
