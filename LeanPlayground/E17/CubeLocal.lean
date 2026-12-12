module

public import LeanPlayground.E17.Cube

/-!
# Local comparison for the third moment

Contracting two antisymmetric tensors gives a scalar identity minus a matrix
unit. Tracing three such contractions expresses the local operator as a sum
of transpositions minus the identity. The two comparisons then follow from
the Gram matrices of symmetrisers, antisymmetrisers and the alternating vector.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder

namespace CubeLocal

private abbrev T := Tri Qut

private def d {I : Type} [DecidableEq I] (i j : I) : ℂ := if i = j then 1 else 0

private def p (x : T) : T := (x.2.1,x.1,x.2.2)
private def q (x : T) : T := (x.2.2,x.2.1,x.1)
private def r (x : T) : T := (x.1,x.2.2,x.2.1)
private def u (x : T) : T := (x.2.2,x.1,x.2.1)
private def v (x : T) : T := (x.2.1,x.2.2,x.1)

private def sign (a i j : Qut) : ℤ :=
  if (a,i,j) = ((0,1,2) : T) ∨ (a,i,j) = ((1,2,0) : T) ∨
     (a,i,j) = ((2,0,1) : T) then 1
  else if a = i ∨ i = j ∨ j = a then 0 else -1

private theorem sign_cast (a i j : Qut) : (sign a i j : ℂ) = eps a i j := by
  simp [sign, eps, apply_ite (Int.cast : ℤ → ℂ)]

private theorem eps_star (a i j : Qut) : star (eps a i j) = eps a i j := by
  simp only [← sign_cast, star_intCast]

private def δ {I : Type} [DecidableEq I] (i j : I) : ℤ := if i = j then 1 else 0

private theorem δ_cast {I : Type} [DecidableEq I] (i j : I) : (δ i j : ℂ) = d i j := by
  simp [δ, d, apply_ite (Int.cast : ℤ → ℂ)]

private theorem contraction : ∀ a b i j : Qut,
    sign a 0 i * sign b 0 j + sign a 1 i * sign b 1 j + sign a 2 i * sign b 2 j =
      δ a b * δ i j - δ b i * δ a j := by
  decide +kernel

private theorem alternating : ∀ x y : T,
    sign x.1 x.2.1 x.2.2 * sign y.1 y.2.1 y.2.2 =
      δ x y - δ x (p y) - δ x (q y) - δ x (r y) + δ x (u y) + δ x (v y) := by
  decide +kernel

private theorem eps_mul (a b : Qut) :
    (eps a)ᴴ * eps b = d a b • (1 : Matrix Qut Qut ℂ) - Matrix.single b a 1 := by
  ext i j
  have h := congrArg (Int.cast : ℤ → ℂ) (contraction a b i j)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, sign_cast, δ_cast] at h
  have he : (Matrix.single b a 1 : Matrix Qut Qut ℂ) i j = d b i * d a j := by
    by_cases hbi : b = i <;> simp [d, Matrix.single_apply, hbi]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, eps_star,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, he]
  exact h

private theorem unit_mul (a b i j : Qut) :
    (Matrix.single a b 1 : Matrix Qut Qut ℂ) * Matrix.single i j 1 =
      d b i • Matrix.single a j 1 := by
  by_cases h : b = i
  · subst i
    simp [d, Matrix.single_mul_single_same]
  · simp [d, h, Matrix.single_mul_single_of_ne _ _ _ _ h]

private theorem unit_trace (a b : Qut) :
    (Matrix.single a b 1 : Matrix Qut Qut ℂ).trace = d b a := by
  by_cases h : a = b
  · subst b
    simp [d]
  · rw [Matrix.trace_single_eq_of_ne _ _ _ h]
    simp [d, Ne.symm h]

private theorem delta3 (a b c i j k : Qut) :
    d (a,b,c) (i,j,k) = d a i * d b j * d c k := by
  by_cases h : a = i <;> by_cases h' : b = j <;> simp [d, h, h']

private theorem K_eq (x y : T) :
    cubeK eps x y = d x (p y) + d x (q y) + d x (r y) - d x y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨i,j,k⟩
  change ((eps a)ᴴ * eps k * (eps b)ᴴ * eps i * (eps c)ᴴ * eps j).trace = _
  rw [Matrix.mul_assoc _ (eps c)ᴴ, Matrix.mul_assoc _ (eps b)ᴴ, eps_mul, eps_mul, eps_mul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, unit_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_one, Fintype.card_fin, unit_trace, p, q, r, delta3, Qut]
  push_cast
  ring

private theorem d_comm {L : Type} [DecidableEq L] (i j : L) : d i j = d j i := by
  simp [d, eq_comm]

private theorem d_star {L : Type} [DecidableEq L] (i j : L) : star (d i j) = d i j := by
  simp [d, apply_ite (star : ℂ → ℂ)]

private theorem sum_delta (f : T → ℂ) (i : T) :
    (∑ x, f x * d x i) = f i := by
  simp [d, mul_ite]

private theorem H_eq (x y : T) :
    cubeH x y = 2*d x y - (1/2)*(d x y - d x (r y)) +
      (1/2)*(eps x.1 x.2.1 x.2.2 * eps y.1 y.2.1 y.2.2) := by
  have hw : (if x.1 = y.1 then wedge 3 x.2 y.2 else 0) = d x y - d x (r y) := by
    rcases x with ⟨a,b,c⟩
    rcases y with ⟨i,j,k⟩
    by_cases e : a = i <;> simp [wedge, d, r, e]
  have hz : (if x = y then (2 : ℂ) else 0) = 2 * d x y := by simp [d]
  rw [cubeH, Matrix.of_apply, hw, hz, mul_assoc (1 / 2 : ℂ)]

private def symOp : COp Qut :=
  Matrix.of fun x y =>
    d x y + d x (p y) + d x (q y) + d x (r y) + d x (u y) + d x (v y)

private theorem sym_herm : symOpᴴ = symOp := by
  ext ⟨a,b,c⟩ ⟨i,j,k⟩
  rw [Matrix.conjTranspose_apply]
  simp only [symOp, Matrix.of_apply, star_add, star_mul, d_star, p, q, r, u, v, delta3]
  simp only [d_comm i a, d_comm i b, d_comm i c, d_comm j a, d_comm j b, d_comm j c,
    d_comm k a, d_comm k b, d_comm k c]
  ring

private theorem sym_psd : symOp.PosSemidef := by
  have he : (1/6 : ℝ) • (symOp * symOpᴴ) = symOp := by
    rw [sym_herm]
    ext x y
    have hs : ∀ z, symOp z y =
        d z y + d z (p y) + d z (q y) + d z (r y) + d z (u y) + d z (v y) := fun _ => rfl
    rw [Matrix.smul_apply, Matrix.mul_apply, Complex.real_smul]
    simp only [hs, mul_add, Finset.sum_add_distrib, sum_delta]
    simp only [symOp, Matrix.of_apply, p, q, r, u, v, Prod.mk.eta, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [← he]
  exact (Matrix.posSemidef_self_mul_conjTranspose symOp).smul (by norm_num : (0:ℝ) ≤ 1/6)

private def perm (f : T → T) : COp Qut := Matrix.of fun x y => d x (f y)

private theorem perm_orth (f : T → T) (hf : Function.Involutive f) :
    (perm f)ᴴ = perm f ∧ perm f * perm f = 1 := by
  constructor
  · ext x y
    have he : y = f x ↔ x = f y := by
      constructor <;> intro h <;> rw [h, hf]
    simp only [Matrix.conjTranspose_apply, perm, Matrix.of_apply, d_star]
    simp only [d, he]
  · ext x y
    rw [Matrix.mul_apply]
    change (∑ z, perm f x z * d z (f y)) = _
    rw [sum_delta]
    simp only [perm, Matrix.of_apply, hf y, d, Matrix.one_apply]

private theorem perm_sub (f : T → T) (hf : Function.Involutive f) :
    (1 - perm f).PosSemidef := by
  obtain ⟨hh,he⟩ := perm_orth f hf
  let B := 1 - perm f
  have eq : (1/2 : ℝ) • (B * Bᴴ) = 1 - perm f := by
    simp only [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hh, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, he]
    ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, Matrix.sub_apply, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [← eq]
  exact (Matrix.posSemidef_self_mul_conjTranspose B).smul (by norm_num : (0:ℝ) ≤ 1/2)

private theorem perm_add (f : T → T) (hf : Function.Involutive f) :
    (1 + perm f).PosSemidef := by
  obtain ⟨hh,he⟩ := perm_orth f hf
  let B := 1 + perm f
  have eq : (1/2 : ℝ) • (B * Bᴴ) = 1 + perm f := by
    simp only [B, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hh, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, he]
    ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, Matrix.add_apply, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [← eq]
  exact (Matrix.posSemidef_self_mul_conjTranspose B).smul (by norm_num : (0:ℝ) ≤ 1/2)

private theorem minus_psd : (cubeH - cubeK eps).PosSemidef := by
  let w := fun x : T => eps x.1 x.2.1 x.2.2
  have h : cubeH - cubeK eps = (1 - perm p) + (1 - perm q) +
      (1/2 : ℝ) • ((1 - perm r) + vecMulVec w (star w)) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, H_eq, K_eq,
      perm, Matrix.of_apply, ← show d x y = (1 : COp Qut) x y from rfl, vecMulVec, w,
      Pi.star_apply, eps_star, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  rw [h]
  exact ((perm_sub p (fun _ => rfl)).add (perm_sub q (fun _ => rfl))).add
    (((perm_sub r (fun _ => rfl)).add (Matrix.posSemidef_vecMulVec_self_star w)).smul
      (by norm_num : (0:ℝ) ≤ 1/2))

private theorem plus_psd : (cubeH + cubeK eps).PosSemidef := by
  have h : cubeH + cubeK eps = (1/2 : ℝ) • ((1 + perm r) + symOp) := by
    ext x y
    have he := congrArg (Int.cast : ℤ → ℂ) (alternating x y)
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, sign_cast, δ_cast] at he
    simp only [Matrix.add_apply, Matrix.smul_apply, H_eq, K_eq, he, perm, symOp, Matrix.of_apply,
      ← show d x y = (1 : COp Qut) x y from rfl,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [h]
  exact ((perm_add r (fun _ => rfl)).add sym_psd).smul (by norm_num : (0:ℝ) ≤ 1/2)

end CubeLocal

/-- Positive comparison in both directions for the local replica operator. -/
theorem cube_local : (cubeH - cubeK eps).PosSemidef ∧ (cubeH + cubeK eps).PosSemidef :=
  ⟨CubeLocal.minus_psd, CubeLocal.plus_psd⟩

end E17
