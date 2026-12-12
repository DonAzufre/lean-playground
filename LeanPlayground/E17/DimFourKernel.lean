module

public import LeanPlayground.E17.DimFourBasic

/-!
# Sparse integer evaluation of the edge kernel

A skew edge matrix takes a basis vector to a signed basis vector or zero.
A prescribed starting endpoint therefore determines the entire path in
the trace. Only the two endpoints of the first edge need to be tried.
-/

@[expose] public noncomputable section
namespace E17.DimFour

open Matrix

def edgeStep (a : Edge) (i : Site) (f : Site → ℤ) : ℤ :=
  if i == lo a then f (hi a) else if i == hi a then -f (lo a) else 0

def edgePath (a b c d e : Edge) (i j : Site) : ℤ :=
  edgeStep a i fun u => edgeStep b u fun v => edgeStep c v fun w =>
    edgeStep d w fun t => edgeStep e t fun z => if z == j then 1 else 0

/-- Evaluate the six-factor trace on two paths. The three adjoints
contribute an overall minus sign, reversing the final subtraction. -/
def iKernel : IntOp := fun x y =>
  edgePath y.2.2 x.2.1 y.2.1 x.2.2 y.1 (lo x.1) (hi x.1) -
  edgePath y.2.2 x.2.1 y.2.1 x.2.2 y.1 (hi x.1) (lo x.1)

private theorem distinct (a : Edge) : lo a ≠ hi a := by
  fin_cases a <;> decide

private theorem skew (a : Edge) : (edgeMat a)ᴴ = -edgeMat a := by
  ext i j
  have h := distinct a
  by_cases hi : i = lo a <;> by_cases hj : j = lo a <;>
    simp [edgeMat, hi, hj, h, neg_ite, apply_ite (star : ℂ → ℂ)]

private theorem edge_mul (a : Edge) (M : Matrix Site Site ℂ) (i j : Site) :
    (edgeMat a * M) i j =
      if i = lo a then M (hi a) j else if i = hi a then -M (lo a) j else 0 := by
  by_cases h : i = lo a
  · simp [Matrix.mul_apply, edgeMat, h, distinct a, ite_mul]
  by_cases h' : i = hi a <;> simp [Matrix.mul_apply, edgeMat, h, h', (distinct a).symm, ite_mul]

private theorem edge_trace (a : Edge) (M : Matrix Site Site ℂ) :
    (edgeMat a * M).trace = M (hi a) (lo a) - M (lo a) (hi a) := by
  have he (i : Site) : (edgeMat a * M) i i =
      (if i = lo a then M (hi a) i else 0) - (if i = hi a then M (lo a) i else 0) := by
    rw [edge_mul]
    by_cases h : i = lo a
    · simp [h, distinct a]
    by_cases h' : i = hi a <;> simp [h, h', (distinct a).symm]
  simp [Matrix.trace, he, Finset.sum_sub_distrib]

private theorem cast_step (a : Edge) (i j : Site) (M : Matrix Site Site ℂ)
    (f : Site → ℤ) (hf : ∀ k, (f k : ℂ) = M k j) :
    (edgeStep a i f : ℂ) = (edgeMat a * M) i j := by
  simp [edgeStep, edge_mul, hf]

private theorem cast_path (a b c d e : Edge) (i j : Site) :
    (edgePath a b c d e i j : ℂ) =
      (edgeMat a * (edgeMat b * (edgeMat c * (edgeMat d * edgeMat e)))) i j := by
  unfold edgePath
  apply cast_step
  intro u
  apply cast_step
  intro v
  apply cast_step
  intro w
  apply cast_step
  intro t
  rw [← Matrix.mul_one (edgeMat e)]
  apply cast_step
  intro z
  simp [Matrix.one_apply]

theorem cast_kernel : cast iKernel = kernel edgeMat := by
  ext x y
  simp only [cast, iKernel, kernel, Matrix.of_apply, Int.cast_sub, cast_path, skew,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, Matrix.trace_neg, edge_trace]
  ring

end E17.DimFour
