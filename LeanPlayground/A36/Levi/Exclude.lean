module

public import LeanPlayground.A36.Levi.Limit
public import LeanPlayground.A36.Levi.Support
public import LeanPlayground.A36.Levi.Unbounded
public import LeanPlayground.A36.Cubic.Contradiction
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Excluding the large-prime-count case

All the data used in the cubic contradiction come from one limiting
height. The two flags come from the original approximating sequence.
The orthonormal frame is obtained separately, by the strict supports
at that same height. No assertion about smoothness of a tropical limit
or convergence of derivatives of the original sequence is needed.
-/

@[expose] public noncomputable section

namespace A36.Levi

open Finset Filter Topology MvPolynomial Cubic

variable {n r : ℕ} [NeZero n]

theorem cone_data {S : Set (ZMod n → ℂ)} (ht : ∀ z ∈ S, Torus z)
    {x : ZMod n → ℝ} (hx : x ∈ cone S) :
    Primitive (fun i => (x i : ℂ)) ∧ Prefix x ∧ Prefix (fun i => -x i) := by
  obtain ⟨R,z,hR,hz,he⟩ := cone_seq hx
  have h (k : ℕ) := ht _ (hz k)
  have hlim := tendsto_pi_nhds.mp he
  exact ⟨real_lim R z x h hlim,flags z R x hR (fun k => (h k).nz)
    (fun k => (h k).even) (fun k => (h k).pair) hlim⟩

private theorem trace_dist (x : ZMod n → ℝ) (a : Fin r → EuclideanSpace ℂ (ZMod n)) :
    ∑ l, form (fun i j => |x i-x j|) (a l) =
      ∑ i, ∑ j, |x i-x j| * (projection a i i+projection a j j-2*projection a i j) := by
  simp only [form,projection_dist,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem cubic_bound {lam : ℝ} (hr : 0 < r) (x : ZMod n → ℝ)
    (a : Fin r → EuclideanSpace ℂ (ZMod n))
    (h₁ : moment 3 x / (n:ℝ)^2 ≤ lam + 1/4000000)
    (h₂ : ∀ l, (lam - 4/3*(1/4000000)) * (n:ℝ) ≤ 2 * form (fun i j => |x i-x j|) (a l)) :
    (∑ i, ∑ j, |x i-x j|^3)/(n:ℝ)^2 ≤ 2/((r:ℝ)*n) *
      (∑ i, ∑ j, |x i-x j| * (projection a i i+projection a j j-2*projection a i j)) +
        1/1000000 := by
  have h := sum_le_sum (s := univ) fun l _ => h₂ l
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at h
  have hp : 0 < (r:ℝ)*n := mul_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr (NeZero.pos n))
  rw [← trace_dist,div_mul_eq_mul_div]
  have he : lam - 4/3*(1/4000000) ≤
      2 * (∑ l, form (fun i j => |x i-x j|) (a l)) / ((r:ℝ)*n) := by
    rw [le_div_iff₀ hp]
    linarith only [h]
  unfold moment at h₁
  linarith only [h₁,he]

/-- No primitive torus as above can have this many independent coordinates
when the order has at least thirteen distinct prime factors. -/
theorem exclude (hn : 1 < n) (ho : Odd n) (hk : 13 ≤ n.primeFactors.card)
    (hmirror : Moment.MirrorBound n) (hr : n.totient ≤ 4*r)
    {z : ZMod n → ℂ} (ht : ∀ y ∈ locus z, Torus y)
    (s : Fin r → ZMod n) (hi : AlgebraicIndependent ℚ (z ∘ s)) : False := by
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hr₀ : 0 < r := by have := Nat.totient_pos.mpr (NeZero.pos n); omega
  obtain ⟨D,V,hD,hdiag,hV⟩ := fields z s hi
  let S := regular z D
  have ht' : ∀ y ∈ S, Torus y := fun y hy => ht y hy.1
  have hzero (u : ZMod n → ℝ) (hu : u ∈ cone S) : ∑ i, u i = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero]
    exact (cone_data ht' hu).1.zero hn
  let j : Fin r := ⟨0,hr₀⟩
  have hu (B : ℝ) : ∃ y ∈ S, B < ‖y (s j)‖ := by
    obtain ⟨y,hy,hd,hb⟩ := unbounded z (s j) (hi.transcendental j) D hD B
    exact ⟨y,⟨hy,hd⟩,hb⟩
  obtain ⟨x,lam,d,hx,hx₂,hd,h₁,hm⟩ :=
    choose_minimum (by rw [ZMod.card]) hn₀ hzero (cone_nonzero (s j) hu)
      (by norm_num : (0:ℝ) < 1/4000000) (by norm_num)
  obtain ⟨a,ha,hp,he,h₂⟩ := limit_frame hn ht s V hV D hdiag hx lam (1/4000000)
    (fun L _ => strict_support hzero hx hd (by norm_num) hm L)
  obtain ⟨hx',hf⟩ := cone_data ht' hx
  exact Cubic.contradiction hn ho hk hmirror hr x (hzero x hx) hx₂
    (fun i => Complex.ofReal_injective (hx'.even i)) hx'.unit hf a ha
    (fun l => (hp l).unit) he (cubic_bound hr₀ x a h₁ h₂)

end A36.Levi
