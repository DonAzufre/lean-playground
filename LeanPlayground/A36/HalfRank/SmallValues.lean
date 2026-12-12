module

public import LeanPlayground.A36.HalfRank.Grids
public import LeanPlayground.A36.HalfRank.Packing
public import LeanPlayground.A36.HalfRank.Propagation
public import LeanPlayground.A36.HalfRank.Scales
public import LeanPlayground.A36.HalfRank.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finding a value between two exponential scales

Assume the annulus is empty. The separation argument supplies an exponential
sum with a large coefficient, almost vanishing on the first grid. Extrapolate
to the second grid, use the empty annulus there, then extrapolate again.
Coefficient recovery contradicts the large coefficient.
-/

@[expose] public section

namespace A36.HalfRank

open Filter Real

private theorem choose_size {d : ℕ} (hd : 4 ≤ d) (D : ℕ) :
    ∃ A S : ℕ, 1 ≤ A ∧ 1 ≤ S ∧ D < A^d ∧
      (2 * d + 2 : ℝ) * (A : ℝ) ^ d + 1 ≤ (S : ℝ) ^ d / 2 := by
  let A := D + 1
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * ((2 * d + 2 : ℝ) * (A : ℝ) ^ d + 1))
  refine ⟨A,k+1,Nat.succ_pos _,Nat.succ_pos _,
    (Nat.lt_succ_self D).trans_le (Nat.le_self_pow (by omega) _), ?_⟩
  have hi : (k:ℝ) ≤ (↑(k+1:ℕ):ℝ)^d := by
    exact_mod_cast (Nat.le_succ k).trans (Nat.le_self_pow (by omega : d ≠ 0) _)
  linarith

set_option maxHeartbeats 800000 in
/-- A multiplicatively closed lattice forces controlled small values at
every sufficiently large scale. The height filtration need not be discrete. -/
theorem small_values {d : ℕ} (hd : 4 ≤ d) {α : Fin d → ℝ}
    {T : Fin d → Fin d → Fin d → ℤ} (hα : LinearIndependent ℚ α)
    (hT : ∀ i j, α i * α j = ∑ k, (T i j k : ℝ) * α k) {t : ℝ} (ht : t ≠ 0)
    (B : ℕ → Set ℂ) (hmono : Monotone B) (h1 : 1 ∈ B 1) (hneg : -1 ∈ B 1)
    (hm : ∀ {i j : ℕ} {x y : ℂ}, x ∈ B i → y ∈ B j → x * y ∈ B (i+j))
    (hs : ∀ {ι : Type} [Fintype ι] {i j : ℕ} {f : ι → ℂ}, Fintype.card ι ≤ 2^j →
      (∀ k, f k ∈ B i) → (∑ k, f k) ∈ B (i+j))
    (hx : ∀ i, signedExp α t i ∈ B 1) :
    ∃ K : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∃ z ∈ B (K * N^2),
      exp (-C * ((N:ℝ)^d * log N)) ≤ ‖z‖ ∧ ‖z‖ ≤ exp (-c * ((N:ℝ)^d * log N)) := by
  let X := Fin d × Bool
  let m := Fintype.card X
  let D := Fintype.card (Blocks X)
  let x := signedExp α t
  obtain ⟨A,S,hA,hS,hsize,hAS⟩ := choose_size hd D
  obtain ⟨M,hM,hmon⟩ := monomials hT t
  obtain ⟨R,δ,hR,hδ,hgrid⟩ := grids hα hT ht hA hS
  let C := (3 * d + 4 : ℝ) * (S : ℝ) ^ d
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨K,hK,hsc⟩ := scales hd A M m D hA hM C hC
  let J := (4*m+20)*(M*A*S)
  refine ⟨J,1/2,2*C,by norm_num,by positivity,?_⟩
  filter_upwards [hsc, propagation d A S hd hA hS hAS C le_rfl R δ K hR hδ hK,
    eventually_ge_atTop 1] with N hscale hprop hN
  let H := M*A*N^2
  let L := M*A*S*N^2
  let V := (N : ℝ)^d * log N
  have hL : H ≤ L :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hS)
  have hJ : (4*m+20)*L = J*N^2 := (Nat.mul_assoc _ _ _).symm
  obtain ⟨hH,he,hnum,hlt,hb,herr⟩ := hscale
  have hμ : Fintype.card (Grid d (A*N)) ≤ 2^H := by rw [grid_card]; exact hnum
  have hmore : D * Fintype.card (Grid d N) < Fintype.card (Grid d (A*N)) := by
    rw [grid_card, grid_card, mul_pow]
    exact Nat.mul_lt_mul_of_pos_right hsize (by positivity)
  by_contra! hempty
  have hgap (z : ℂ) (hz : z ∈ B (J*N^2)) (h : ‖z‖ ≤ exp (-(1/2)*V)) :
      ‖z‖ ≤ exp (-(2*C)*V) :=
    le_of_not_gt fun hh => (hempty z hz hh.le).not_ge h
  have gap (z : ℂ) (hz : z ∈ box x H) (w : ℂ) (hw : w ∈ box x H) :
      ‖z - w‖ ≤ exp (-(1/2)*V) → ‖z - w‖ ≤ exp (-(2*C)*V) := by
    apply hgap
    rw [← hJ]
    exact hmono (Nat.mul_le_mul (by unfold m X; omega) hL)
      (box_sub B hmono h1 hneg hm hs x hx hH he z w hz hw)
  let G (i : Grid d (A*N)) (j : Grid d N) := Complex.exp ((freq α i : ℂ) * node α t j)
  have hG (i : Grid d (A*N)) (j : Grid d N) :
      ∃ p : X → ℕ, (∀ k, p k ≤ H) ∧ G i j = ∏ k, x k ^ p k := by
    rw [show H = M*(A*N)*N by unfold H; ring]
    exact hmon i j
  obtain ⟨z,w,hz,hw,⟨i,hi⟩,hsmall⟩ := packing (signedExp_norm α t) hH he hμ hmore
    (exp_pos _).le hlt gap G hG
  obtain ⟨hν,hνs,hu,hus,hv,hvs⟩ := hgrid N
  refine hi.not_ge (hprop (fun j => (freq α j : ℂ)) (fun j => z j - w j)
    (node α t) (node α t) (grid_card d (A*N)) (grid_card d N) (grid_card d (S*N))
    hν hνs hu hus hv hvs ?_ (fun j => (hsmall j).trans herr) ?_ i)
  · intro j
    refine (norm_sub_le _ _).trans (le_trans ?_ hb)
    rw [two_mul]
    exact add_le_add (box_norm (signedExp_norm α t) he (hz j))
      (box_norm (signedExp_norm α t) he (hw j))
  · intro j hj
    refine (hgap _ ?_ hj).trans (exp_le_exp.mpr ?_)
    · choose p hp hp' using fun k : Grid d (A*N) => hmon k j
      simp only [hp', ← hJ]
      refine box_sum_sub B hmono h1 hneg hm hs x hx hH he hμ z w hz hw hL p fun k l =>
        (hp k l).trans ?_
      exact le_of_eq (by unfold L; ring)
    · exact mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast hN)))

end A36.HalfRank
