module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four distinct prime divisors starting at five

After expanding the term linear in the order, its coefficient is
increasing in each of the last three ratios. For small first primes
use the lower bounds on the remaining primes individually. Starting
at eleven all four ratios can be replaced by the smallest one.
-/

@[expose] public section

namespace A36.Flags

private noncomputable def gain (x y z w : ℝ) : ℝ :=
  (x*y*z + x*y*w + x*z*w + y*z*w) * (2-x/2) - 4*(x/2)*(3-x/2)

private theorem gain_mono {x y z w a b c : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hy : a ≤ y) (hz : b ≤ z) (hw : c ≤ w) :
    gain x a b c ≤ gain x y z w := by
  have h₁ : x*a ≤ x*y := mul_le_mul_of_nonneg_left hy hx
  have h₂ : x*b ≤ x*z := mul_le_mul_of_nonneg_left hz hx
  have h₃ : a*b ≤ y*z := mul_le_mul hy hz hb (ha.trans hy)
  have hy' := ha.trans hy
  have hz' := hb.trans hz
  unfold gain
  gcongr
  linarith

private theorem gain_large {x : ℝ} (hx : 10/11 ≤ x) (hx' : x ≤ 1) :
    1/200 ≤ gain x x x x := by
  have h₁ : 1/100 ≤ -2*x^3 + 8*x^2 + x - 6 := by
    linarith only [hx, sq_nonneg (x-10/11), pow_nonneg (sub_nonneg.mpr hx') 3]
  unfold gain
  linarith only [hx, mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ x)]

private theorem ratio_mono {p q : ℝ} (hp : 0 < p) (hq : p ≤ q) :
    (p-1)/p ≤ (q-1)/q := by
  rw [div_le_div_iff₀ hp (hp.trans_le hq)]
  linarith

private theorem gain_lower {p q l r : ℕ} (hp : 5 ≤ p) (hq : p+2 ≤ q)
    (hl : 11 ≤ l) (hlq : q+2 ≤ l) (hr : l+2 ≤ r) :
    1/200 ≤ gain (((p:ℝ)-1)/p) (((q:ℝ)-1)/q) (((l:ℝ)-1)/l) (((r:ℝ)-1)/r) := by
  have hp' : 5 ≤ (p : ℝ) := by exact_mod_cast hp
  have hx : 0 ≤ ((p:ℝ)-1)/p := div_nonneg (by linarith) (by positivity)
  have hx' : ((p:ℝ)-1)/p ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hz : 10/11 ≤ ((l:ℝ)-1)/l :=
    (le_div_iff₀ (by positivity)).mpr (by linarith [show 11 ≤ (l:ℝ) by exact_mod_cast hl])
  have hr₀ : 0 < r := by omega
  have hw : 12/13 ≤ ((r:ℝ)-1)/r :=
    (le_div_iff₀ (by positivity)).mpr (by
      linarith [show 13 ≤ (r:ℝ) by exact_mod_cast (show 13 ≤ r by omega)])
  by_cases h : 11 ≤ p
  · have hp₀ : 0 < (p:ℝ) := by positivity
    have ha : 10/11 ≤ ((p:ℝ)-1)/p :=
      (le_div_iff₀ hp₀).mpr (by linarith [show 11 ≤ (p:ℝ) by exact_mod_cast h])
    exact (gain_large ha hx').trans (gain_mono hx hx' hx hx hx
      (ratio_mono hp₀ (by exact_mod_cast (show p ≤ q by omega)))
      (ratio_mono hp₀ (by exact_mod_cast (show p ≤ l by omega)))
      (ratio_mono hp₀ (by exact_mod_cast (show p ≤ r by omega))))
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  rcases (show p = 5 ∨ p = 6 ∨ 7 ≤ p by omega) with rfl | rfl | h7
  · have hy : 6/7 ≤ ((q:ℝ)-1)/q :=
      (le_div_iff₀ hq₀).mpr (by linarith [show 7 ≤ (q:ℝ) by exact_mod_cast hq])
    refine le_trans ?_ (gain_mono hx hx' (by norm_num) (by norm_num) (by norm_num) hy hz hw)
    norm_num [gain]
  · have hy : 7/8 ≤ ((q:ℝ)-1)/q :=
      (le_div_iff₀ hq₀).mpr (by linarith [show 8 ≤ (q:ℝ) by exact_mod_cast hq])
    refine le_trans ?_ (gain_mono hx hx' (by norm_num) (by norm_num) (by norm_num) hy hz hw)
    norm_num [gain]
  · have hy : 8/9 ≤ ((q:ℝ)-1)/q :=
      (le_div_iff₀ hq₀).mpr (by linarith [show 9 ≤ (q:ℝ) by exact_mod_cast (show 9 ≤ q by omega)])
    refine le_trans ?_ (gain_mono hx hx' (by norm_num) (by norm_num) (by norm_num) hy hz hw)
    have h₉ : ((p:ℝ)-1)/p ≤ 9/10 :=
      (div_le_iff₀ (by positivity)).mpr
        (by linarith [show (p:ℝ) ≤ 10 by exact_mod_cast (show p ≤ 10 by omega)])
    unfold gain
    linarith only [h₉, mul_nonneg (sub_nonneg.mpr h₉) hx]

private theorem ratio_upper {p : ℝ} (hp : 5 ≤ p) : 2*p/(p-1) ≤ 5/2 :=
  (div_le_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)

private theorem four_real {p q l r n : ℝ} (hp : 5 ≤ p) (hq : 5 ≤ q) (hl : 5 ≤ l)
    (hr : 5 ≤ r) (hn : 5005 ≤ n)
    (hg : 1/200 ≤ gain ((p-1)/p) ((q-1)/q) ((l-1)/l) ((r-1)/r)) :
    (n*((p-1)/p * ((q-1)/q) * ((l-1)/l) * ((r-1)/r))/2-1) *
      (2*p/(p-1)+2*q/(q-1)+2*l/(l-1)+2*r/(r-1)) * (2-(p-1)/(2*p)) >
      4*n*((p-1)/(2*p))*(3-(p-1)/(2*p)) := by
  have hp₀ : 0 < p := by linarith
  have hq₀ : 0 < q := by linarith
  have hl₀ : 0 < l := by linarith
  have hr₀ : 0 < r := by linarith
  have hp₁ : 0 < p-1 := by linarith
  have hq₁ : 0 < q-1 := by linarith
  have hl₁ : 0 < l-1 := by linarith
  have hr₁ : 0 < r-1 := by linarith
  have he : n*((p-1)/p * ((q-1)/q) * ((l-1)/l) * ((r-1)/r))/2 *
      (2*p/(p-1)+2*q/(q-1)+2*l/(l-1)+2*r/(r-1)) =
      n*((p-1)/p*((q-1)/q)*((l-1)/l) + (p-1)/p*((q-1)/q)*((r-1)/r) +
        (p-1)/p*((l-1)/l)*((r-1)/r) + (q-1)/q*((l-1)/l)*((r-1)/r)) := by
    field_simp
    ring
  have hcap : (2*p/(p-1)+2*q/(q-1)+2*l/(l-1)+2*r/(r-1)) * (2-(p-1)/p/2) ≤ 20 := by
    have hb : (p-1)/p ≤ 1 := (div_le_one hp₀).mpr (by linarith)
    have hb' := div_pos hp₁ hp₀
    exact (show (2*p/(p-1)+2*q/(q-1)+2*l/(l-1)+2*r/(r-1)) * (2-(p-1)/p/2) ≤ 10*2 from
      mul_le_mul (by linarith [ratio_upper hp, ratio_upper hq, ratio_upper hl, ratio_upper hr])
        (by linarith) (by linarith) (by norm_num)).trans (by norm_num)
  unfold gain at hg
  have hmain := mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ n)
  rw [sub_mul, one_mul, he, show (p-1)/(2*p) = (p-1)/p/2 by ring]
  linarith only [hmain, hn, hcap]

/-- The second moment inequality for four distinct primes is incompatible
with the required dimension whenever the smallest prime is at least five. -/
theorem four_bound {p q l r n : ℕ} (hp : 5 ≤ p) (hq : p+2 ≤ q)
    (hl : q+2 ≤ l) (hr : l+2 ≤ r) (hn : p*q*l*r ≤ n) (hl' : l.Prime) :
    let η := ((p:ℝ)-1)/p * ((q:ℝ)-1)/q * ((l:ℝ)-1)/l * ((r:ℝ)-1)/r
    let t := ((p:ℝ)-1)/(2*p)
    ((n:ℝ)*η/2-1)*(2*p/(p-1:ℝ)+2*q/(q-1:ℝ)+2*l/(l-1:ℝ)+2*r/(r-1:ℝ))*(2-t) >
      4*(n:ℝ)*t*(3-t) := by
  have hl₁ : 11 ≤ l := by
    have h₉ : l ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hl')
    have h₁₀ : l ≠ 10 := fun h => (by decide : ¬ Nat.Prime 10) (h ▸ hl')
    omega
  have hn' : 5005 ≤ n := calc
    5005 = 5*7*11*13 := rfl
    _ ≤ p*q*l*r := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) hl₁) (by omega)
    _ ≤ n := hn
  simpa only [mul_div_assoc] using four_real (p := p) (q := q) (l := l) (r := r) (n := n)
    (by exact_mod_cast hp) (by exact_mod_cast (show 5 ≤ q by omega))
    (by exact_mod_cast (show 5 ≤ l by omega)) (by exact_mod_cast (show 5 ≤ r by omega))
    (by exact_mod_cast hn') (gain_lower hp hq hl₁ hl hr)

end A36.Flags
