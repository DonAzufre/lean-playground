module

public import LeanPlayground.E17.QuadInt
import LeanPlayground.E17.CubeLocal

/-! A sparse integer formula for the four-replica moment matrix.

Each contraction of a pair of alternating tensors gives a scalar identity
minus a matrix unit. In the trace of four contractions, every nonempty set
of matrix units gives the cyclic permutation of its positions. The empty
set contributes three times the identity, and the four singleton terms
subtract four times the identity.
-/

@[expose] public noncomputable section
namespace E17
open Matrix CubeLocal

def matches4 (x : Four Qut) (a b c d : Qut) : ℤ :=
  if x.1.val == a.val && x.2.1.val == b.val &&
      x.2.2.1.val == c.val && x.2.2.2.val == d.val then 1 else 0

/-- Twelve signed permutation terms, with the second and fourth column
indices exchanged as in the definition of the moment operator. -/
def iKernelRaw : IMat := fun x y =>
  let i := y.1
  let j := y.2.1
  let k := y.2.2.1
  let l := y.2.2.2
  matches4 x l i k j + matches4 x k l i j + matches4 x j l k i +
  matches4 x i k l j + matches4 x i j k l + matches4 x i l j k -
  matches4 x i l k j - matches4 x l k i j - matches4 x l j k i -
  matches4 x k l j i - matches4 x i k j l + matches4 x l k j i

/-- Base-five digits count each of the three values in a four-tuple. -/
def maskSig (x : Four Qut) : ℕ :=
  5 ^ x.1.val + 5 ^ x.2.1.val + 5 ^ x.2.2.1.val + 5 ^ x.2.2.2.val

/-- Skip entries connecting distinct multisets of indices. -/
def guard4 (M : IMat) : IMat := fun x y =>
  if maskSig x == maskSig y then M x y else 0

theorem guard4_eq {M : IMat} (h : ∀ x y, maskSig x ≠ maskSig y → M x y = 0) :
    guard4 M = M := by
  funext x y
  rw [guard4]
  split
  · rfl
  · rename_i hn
    exact (h x y (by simpa using hn)).symm

theorem matches4_zero {x y : Four Qut} (hne : maskSig x ≠ maskSig y)
    (i j k l : Qut) (hm : maskSig (i,j,k,l) = maskSig y) : matches4 x i j k l = 0 := by
  rw [matches4]
  split
  · rename_i he
    have he' : x = (i,j,k,l) := by
      simp only [Bool.and_eq_true, beq_iff_eq, ← Fin.ext_iff] at he
      exact Prod.ext he.1.1.1 (Prod.ext he.1.1.2 (Prod.ext he.1.2 he.2))
    exact False.elim (hne ((congrArg maskSig he').trans hm))
  · rfl

def iKernel : IMat := guard4 iKernelRaw

theorem iKernel_eq : iKernel = iKernelRaw := by
  apply guard4_eq
  intro x y hn
  simp (disch := (first | rfl | (unfold maskSig; dsimp only; ac_rfl))) only
    [iKernelRaw, matches4_zero hn]
  norm_num

private theorem matches_cast (x : Four Qut) (a b c e : Qut) :
    (matches4 x a b c e : ℂ) = d x.1 a * d x.2.1 b * d x.2.2.1 c * d x.2.2.2 e := by
  simp only [matches4, Bool.and_eq_true, beq_iff_eq, ← Fin.ext_iff, d, apply_ite (Int.cast : ℤ → ℂ),
    Int.cast_one, Int.cast_zero]
  by_cases h₁ : x.1 = a <;> by_cases h₂ : x.2.1 = b <;> by_cases h₃ : x.2.2.1 = c <;>
    simp [h₁,h₂,h₃]

theorem cast_kernel : castQ iKernel = quadK eps := by
  rw [iKernel_eq]
  ext ⟨a,b,c,e⟩ ⟨i,j,k,l⟩
  change (iKernelRaw (a,b,c,e) (i,j,k,l) : ℂ) =
    ((eps a)ᴴ * eps i * (eps b)ᴴ * eps l * (eps c)ᴴ * eps k * (eps e)ᴴ * eps j).trace
  rw [Matrix.mul_assoc _ (eps e)ᴴ, Matrix.mul_assoc _ (eps c)ᴴ, Matrix.mul_assoc _ (eps b)ᴴ,
    eps_mul, eps_mul, eps_mul, eps_mul]
  simp only [iKernelRaw, Int.cast_add, Int.cast_sub, matches_cast, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, unit_mul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin, unit_trace, Qut]
  push_cast
  ring

end E17
