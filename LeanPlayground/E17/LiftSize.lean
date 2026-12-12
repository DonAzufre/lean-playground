module

public import LeanPlayground.E17.LiftDefs

/-!
# Paying for the auxiliary register

Choose n = (2^t)^2 and k = 4t. The guaranteed improvement grows like
2^t, so it can pay even the deliberately conservative cost of supplying
each of the k singlets from 3^(d−1) inputs.
-/

@[expose] public noncomputable section
namespace E17.Weak.Lift

private theorem square_le_two_pow (t : ℕ) (ht : 4 ≤ t) : t^2 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ 2 t]
    nlinarith

def cost (d n k : ℕ) := 3^(d-1) * k + n

theorem size_choice {d : ℕ} (hd : 2 ≤ d) :
    ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ (d+1)*n + 1 ≤ 2^k ∧
      fraction d * (cost d n k : ℝ) <
        (n:ℝ) * fraction d + Real.sqrt n / ((d:ℝ)+1) - 1 := by
  let A := 3^(d-1)
  let t := (d+1)*(4*A+1)+4
  let n := (2^t)^2
  let k := 4*t
  have ht : 4 ≤ t := by unfold t; omega
  have hsq := square_le_two_pow t ht
  have hd' : d+2 ≤ t := by unfold t; nlinarith
  have hm : (d+1)*(A*k+1) < 2^t := by
    apply lt_of_lt_of_le _ hsq
    calc
      _ ≤ (d+1)*(4*A+1)*t := by unfold k; nlinarith
      _ < t^2 := by
        rw [sq]
        exact Nat.mul_lt_mul_of_pos_right (by unfold t; omega) (by omega)
  have hn : 0 < n := by unfold n; positivity
  refine ⟨n, k, hn, by unfold k; omega, ?_, ?_⟩
  · have hdn : d+2 ≤ n := by unfold n; nlinarith [Nat.one_le_pow t 2 (by decide)]
    have he : 2^k = n^2 := by
      unfold n k
      rw [← pow_mul, ← pow_mul, show t * ((2:ℕ) * 2) = 4*t by ring]
    rw [he]
    nlinarith
  · have hm' : ((d:ℝ)+1)*((A:ℝ)*k+1) < (2:ℝ)^t := by exact_mod_cast hm
    have hs : Real.sqrt (n:ℝ) = 2^t := by
      unfold n
      push_cast
      rw [Real.sqrt_sq (by positivity)]
    have hl : (A:ℝ)*k+1 < Real.sqrt (n:ℝ) / ((d:ℝ)+1) := by
      rw [lt_div_iff₀ (by positivity), hs, mul_comm]
      exact hm'
    change fraction d * ((A*k+n:ℕ):ℝ) < _
    rw [Nat.cast_add, Nat.cast_mul]
    linarith only [hl, mul_le_mul_of_nonneg_right (fraction_bounds hd).2
      (by positivity : 0 ≤ (A:ℝ)*k)]

end E17.Weak.Lift
