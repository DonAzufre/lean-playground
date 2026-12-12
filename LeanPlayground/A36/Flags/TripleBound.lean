module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform gap for three odd prime divisors

The two gaps of at least two between the factors yield a surplus of
at least one eighth in the coefficient of the order. This absorbs the
constant loss since the smallest possible order is 105.
-/

@[expose] public section

namespace A36.Flags

private theorem surplus {x y z : ℝ} (hx : 2/3 ≤ x)
    (hy : x + (1-x)^2 ≤ y) (hz : x + 3/2*(1-x)^2 ≤ z) :
    2 * (x/2) * (2+x/2) + 1/8 ≤ x*y + x*z + y*z := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y-x := by linarith [sq_nonneg (1-x)]
  have hz0 : 0 ≤ z-x := by linarith [sq_nonneg (1-x)]
  have h : 5*x/2 - 2 + 5*(1-x)^2 ≥ 3/16 := by
    linarith [sq_nonneg (x-3/4)]
  linarith [mul_nonneg hy0 hz0, mul_le_mul_of_nonneg_left hy hx0,
    mul_le_mul_of_nonneg_left hz hx0, mul_le_mul_of_nonneg_left h hx0]

private theorem ratio_bound {x : ℝ} (hx : 3 ≤ x) : 2*x/(x-1) ≤ 3 :=
  (div_le_iff₀ (by linarith : 0 < x-1)).mpr (by linarith)

private theorem triple_real {p q l n : ℝ} (hp : 3 ≤ p) (hq : p+2 ≤ q) (hl : q+2 ≤ l)
    (hn : 105 ≤ n) :
    (n*((p-1)/p * ((q-1)/q) * ((l-1)/l))/2-1) *
      (2*p/(p-1)+2*q/(q-1)+2*l/(l-1)) > 2*n*((p-1)/(2*p))*(2+(p-1)/(2*p)) := by
  have hq' : 3 ≤ q := by linarith
  have hl' : 3 ≤ l := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hl0 : 0 < l := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hl1 : 0 < l-1 := by linarith
  have hx : 2/3 ≤ (p-1)/p := (le_div_iff₀ hp0).mpr (by linarith)
  have hy : (p-1)/p + (1-(p-1)/p)^2 ≤ (q-1)/q := by
    field_simp
    linarith [mul_nonneg hp1.le (sub_nonneg.mpr hq)]
  have hz : (p-1)/p + 3/2*(1-(p-1)/p)^2 ≤ (l-1)/l := by
    field_simp
    linarith [mul_nonneg (by linarith : 0 ≤ 2*p-3) (by linarith : 0 ≤ l-(p+4))]
  have hmain := mul_le_mul_of_nonneg_left (surplus hx hy hz) (by linarith : 0 ≤ n)
  have he : n*((p-1)/p * ((q-1)/q) * ((l-1)/l))/2 *
      (2*p/(p-1)+2*q/(q-1)+2*l/(l-1)) =
      n*((p-1)/p*((q-1)/q) + (p-1)/p*((l-1)/l) + (q-1)/q*((l-1)/l)) := by
    field_simp
    ring
  rw [sub_mul, one_mul, he, show (p-1)/(2*p) = (p-1)/p/2 by ring]
  linarith only [hmain, hn, ratio_bound hp, ratio_bound hq', ratio_bound hl']

/-- The weighted capacities from three distinct odd prime factors are
incompatible with the lower bound from transcendence degree. -/
theorem triple_bound {p q l n : ℕ} (hp : 3 ≤ p) (hq : p+2 ≤ q) (hl : q+2 ≤ l)
    (hn : p*q*l ≤ n) :
    let η := ((p:ℝ)-1)/p * ((q:ℝ)-1)/q * ((l:ℝ)-1)/l
    let α := ((p:ℝ)-1)/(2*p)
    ((n:ℝ)*η/2-1) * (2*p/(p-1:ℝ)+2*q/(q-1:ℝ)+2*l/(l-1:ℝ)) >
      2*(n:ℝ)*α*(2+α) := by
  have h105 : 105 ≤ n := calc
    105 = 3*5*7 := rfl
    _ ≤ p*q*l := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    _ ≤ n := hn
  simpa only [mul_div_assoc] using triple_real (p := p) (q := q) (l := l) (n := n)
    (by exact_mod_cast hp) (by exact_mod_cast hq)
    (by exact_mod_cast hl) (by exact_mod_cast h105)

end A36.Flags
