module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Combining the two row estimates at a multiple of three

A large subspace would require many complete triples. The projection
onto nonempty triples then has too few remaining frequencies.
-/

@[expose] public section

namespace A36.Flags

private theorem row_real {m x y u w a b : ℝ} (hm : 385 ≤ m)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hb : 0 ≤ b)
    (hs : x+2*y ≤ m) (hx' : 2*x ≤ m) (ht : u+2*w ≤ m)
    (hw' : 3*w ≤ m) (hl : 285*m ≤ 1000*w)
    (ha : 2*m*a ≤ x*w + Real.sqrt (m*x*w)) (hker : (2*m-u)*b ≤ y*u) :
    (m < 5005 ∧ 307*m ≤ 1000*w → 200*(a+b) < 31*m) ∧
    (5005 ≤ m → 1000*(a+b) < 143*m) := by
  have hm0 : 0 < m := by linarith
  have hu' : 1000*m ≤ 637*(2*m-u) := by linarith
  have hb' : 1000*m*b ≤ 637*y*u := by
    linarith only [mul_le_mul_of_nonneg_right hu' hb,hker]
  have hxw : 6*(m*x*w) ≤ m^3 := by
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul hx' hw' (by positivity) hm0.le) hm0.le]
  have hv : 637*u ≤ 1000*w := by linarith
  have hmain : 2000*x*w+2548*y*u ≤ m*(637*m-274*w) := by
    linarith only [mul_le_mul_of_nonneg_right hs hu,
      mul_le_mul_of_nonneg_right hx' (sub_nonneg.mpr hv),
      mul_le_mul_of_nonneg_left ht hm0.le]
  constructor
  · rintro ⟨_,hw₁⟩
    have hroot : Real.sqrt (m*x*w) ≤ 21/1000*m^2 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      linarith only [hxw,mul_le_mul_of_nonneg_left hm (show 0 ≤ m^3 by positivity),
        show 0 ≤ m^3 by positivity]
    apply lt_of_mul_lt_mul_left _ hm0.le
    linarith only [hmain,ha,hb',hroot,sq_pos_of_pos hm0,mul_le_mul_of_nonneg_left hw₁ hm0.le]
  · intro hm₁
    have hroot : Real.sqrt (m*x*w) ≤ 6/1000*m^2 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      linarith only [hxw,mul_le_mul_of_nonneg_left hm₁ (show 0 ≤ m^3 by positivity),
        show 0 ≤ m^3 by positivity]
    apply lt_of_mul_lt_mul_left _ hm0.le
    linarith only [hmain,ha,hb',hroot,sq_pos_of_pos hm0,mul_le_mul_of_nonneg_left hl hm0.le]

/-- The kernel of restriction to the row of residue one has dimension
`a` and the image dimension `b`. The two frequency projections have
cardinalities `u` (nonempty triples) and `w` (complete triples). -/
theorem row_arithmetic {m x y u v w a b : ℕ} (hm : 385 ≤ m)
    (hs : x+2*y ≤ m) (hx : 2*x ≤ m) (ht : u+v+w ≤ m)
    (hvu : v ≤ u) (hwv : w ≤ v) (hw : 2*(a+b) ≤ w+1)
    (ha : (2:ℝ)*m*a ≤ (x:ℝ)*w + Real.sqrt ((m:ℝ)*x*w))
    (hker : (2*m-u : ℝ)*b ≤ (y:ℝ)*u) :
    200*(a+b) < 31*m ∧ (5005 ≤ m → 1000*(a+b) < 143*m) := by
  by_cases h : 1000*w < 285*m
  · omega
  have ht' : u+2*w ≤ m := by omega
  have hw' : 3*w ≤ m := by omega
  have hr := row_real (m := m) (x := x) (y := y) (u := u) (w := w) (a := a) (b := b)
    (by exact_mod_cast hm) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast hs) (by exact_mod_cast hx) (by exact_mod_cast ht')
    (by exact_mod_cast hw') (by exact_mod_cast le_of_not_gt h) ha hker
  by_cases hbig : 5005 ≤ m
  · have h₁ : 1000*(a+b) < 143*m := by exact_mod_cast hr.2 (by exact_mod_cast hbig)
    omega
  by_cases hmid : 307*m ≤ 1000*w
  · have h₁ : 200*(a+b) < 31*m := by
      exact_mod_cast hr.1 ⟨by exact_mod_cast lt_of_not_ge hbig,by exact_mod_cast hmid⟩
    omega
  omega

end A36.Flags
