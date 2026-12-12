module

public import LeanPlayground.A36.Moment.Center
public import LeanPlayground.A36.Moment.First
public import LeanPlayground.A36.Mirror.Factor
import LeanPlayground.A36.Flags.Galois
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension from an averaged second trace

The unit conjugates have the same dimension. Before averaging, the
scalar diagonal shift cancels the fixed-point contribution left by
centering the reflection term. This is valid for shifts corresponding
to parameters between one and four thirds.
-/

@[expose] public noncomputable section

namespace A36.Moment

open Finset ThreePrime Flags

variable {n : ℕ} [NeZero n]

/-- Fourfold reflection bound before the normalization of the vectors. -/
def MirrorBound (n : ℕ) [NeZero n] : Prop :=
  ∀ f g : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) →
    ‖∑ u : (ZMod n)ˣ, ∑ x, ∑ y, ∑ z, ∑ w, f x * f y * g z * g w *
      character (u.val * ((x+y)*z + (x-y)*w))‖ ≤
      (n.totient:ℝ) * (n:ℝ)^3 * ∏ p ∈ n.primeFactors, Mirror.factor p

private def error (S T : Finset (ZMod n)) :=
  16 * reflected S T - 16*n*first S T + (n:ℝ)^2

private theorem reflected_error (ho : Odd n) {S T : Finset (ZMod n)}
    (hS : ∀ x, -x ∈ S ↔ x ∈ S) (hT : ∀ x, -x ∈ T ↔ x ∈ T)
    (hmirror : MirrorBound n) :
    (∑ u : (ZMod n)ˣ, error S (twist u T)) ≤
      (n.totient:ℝ) * (n:ℝ)^3 * ∏ p ∈ n.primeFactors, Mirror.factor p := by
  have h := hmirror (fun x => sign S x) (fun x => sign T x) (norm_sign S) (norm_sign T)
  simp_rw [center ho hS hT] at h
  change ‖∑ u : (ZMod n)ˣ, (error S (twist u⁻¹ T):ℂ)‖ ≤ _ at h
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at h
  have he : (∑ u : (ZMod n)ˣ, error S (twist u⁻¹ T)) = ∑ u : (ZMod n)ˣ, error S (twist u T) :=
    Equiv.sum_comp (Equiv.inv _) (fun u => error S (twist u T))
  rw [he] at h
  exact (le_abs_self _).trans h

private theorem algebra {N a b K J L M : ℝ} (hN : 0 < N) (ha : 0 ≤ a)
    (hb : 1 ≤ b) (hb' : b ≤ 4/3) (hJ : J ≤ Real.sqrt N * (a*N))
    (h : 2*((1-b)*N+b*N)^2 * K ≤
      a*N*(((1-b)*N)^2+2*((1-b)*N)*b*(a*N))+b^2*M+((1-b)*N)^2+
        2*((1-b)*N)*b*J+b^2*L) :
    2*N^2*K ≤
      N^3*((b-1)^2*a + 2*(1-b)*b*a^2 + a/Real.sqrt N) +
      b^2*M + (b^2/16)*(16*L-16*N*J+N^2) := by
  have hshift : ((1-b)*N)^2 ≤ (b^2/16)*N^2 := by
    have haux : (1-b)^2 ≤ b^2/16 := by
      linarith only [mul_nonneg (show 0 ≤ 4-3*b by linarith) (show 0 ≤ 5*b-4 by linarith)]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right haux (sq_nonneg _)
  have hs : 0 < Real.sqrt N := by positivity
  have hs' : N^3*(a/Real.sqrt N) = N*(Real.sqrt N * (a*N)) := by
    rw [← mul_div_assoc, div_eq_iff hs.ne']
    calc
      _ = N^2*a*(Real.sqrt N)^2 := by rw [Real.sq_sqrt hN.le]; ring
      _ = _ := by ring
  have hj : b*(2-b)*J ≤ Real.sqrt N * (a*N) := by
    have hb₁ : 0 ≤ b*(2-b) := mul_nonneg (by linarith) (by linarith)
    have hb₂ : b*(2-b) ≤ 1 := by linarith only [sq_nonneg (b-1)]
    exact (mul_le_mul_of_nonneg_left hJ hb₁).trans
      (mul_le_of_le_one_left (by positivity) hb₂)
  linarith only [h, hshift, hs', mul_le_mul_of_nonneg_left hj hN.le]

private theorem one_twist {ι : Type} [Fintype ι] (ho : Odd n)
    (S T : Finset (ZMod n)) (hS : ∀ x, -x ∈ S ↔ x ∈ S)
    (hT : ∀ x, -x ∈ T ↔ x ∈ T) (hst : S.card = T.card)
    {a b : ℝ} (ha : (S.card:ℝ) = a*n) (hb : 1 ≤ b) (hb' : b ≤ 4/3)
    (f : ι → ZMod n → ℂ) (hli : LinearIndependent ℂ f)
    (he : ∀ i j, f i (-j) = f i j) (hs : ∀ i j, f i j ≠ 0 → j ∈ S)
    (ht : ∀ i j, transform (f i) j ≠ 0 → j ∈ T) (u : (ZMod n)ˣ) :
    2*(n:ℝ)^2*Fintype.card ι ≤
      (n:ℝ)^3*((b-1)^2*a + 2*(1-b)*b*a^2 + a/Real.sqrt n) +
      b^2*main S (twist u T) + (b^2/16)*error S (twist u T) := by
  obtain ⟨g,hg,hge,hgs,hgt⟩ := galois S T f hli he hs ht u
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have ha' : 0 ≤ a := nonneg_of_mul_nonneg_left
    (ha ▸ Nat.cast_nonneg (α := ℝ) S.card) hn
  have hst' : S.card = (twist u T).card := hst.trans (card_twist u T).symm
  have h := square ho S (twist u T) hS (symm_twist hT u) g hg hge hgs
    (fun i j hj => mem_filter.mpr ⟨mem_univ _, hgt i j hj⟩) ((1-b)*n) b
  have hJ := first_bound ho S (twist u T) hst'
  rw [← hst', ha] at h
  rw [ha] at hJ
  exact algebra hn ha' hb hb' hJ h

/-- A common bound for sparse supports and supports with primitive energy.
The parameter `t` records the gain in the ordinary second moment. -/
theorem bound {ι : Type} [Fintype ι] (ho : Odd n)
    (S T : Finset (ZMod n)) (hS : ∀ x, -x ∈ S ↔ x ∈ S)
    (hT : ∀ x, -x ∈ T ↔ x ∈ T) (hst : S.card = T.card)
    {a t b : ℝ} (ha : (S.card:ℝ) = a*n) (hb : 1 ≤ b) (hb' : b ≤ 4/3)
    (f : ι → ZMod n → ℂ) (hli : LinearIndependent ℂ f)
    (he : ∀ i j, f i (-j) = f i j) (hs : ∀ i j, f i j ≠ 0 → j ∈ S)
    (ht : ∀ i j, transform (f i) j ≠ 0 → j ∈ T)
    (hmain : (∑ u : (ZMod n)ˣ, ∑ x ∈ S, ∑ y ∈ S,
      ‖∑ k ∈ twist u T, character (k*(x-y))‖^2) ≤
        (n.totient:ℝ)*(n:ℝ)^3 * (a^2-a*(1-a)*t))
    (hmirror : MirrorBound n) :
    2*(Fintype.card ι:ℝ)/n ≤ (b-1)^2*a+b*(2-b)*a^2-b^2*a*(1-a)*t+a/Real.sqrt n+
      b^2*((∏ p ∈ n.primeFactors, Mirror.factor p)/16) := by
  have h := sum_le_sum (s := univ) fun u _ =>
    one_twist ho S T hS hT hst ha hb hb' f hli he hs ht u
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
    ZMod.card_units_eq_totient, ← mul_sum] at h
  unfold main at h
  have herr := reflected_error ho hS hT hmirror
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_le_iff₀ hn]
  have hp : 0 < (n.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  apply le_of_mul_le_mul_left _ (show 0 < (n.totient:ℝ)*(n:ℝ)^2 by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left hmain (sq_nonneg b),
    mul_le_mul_of_nonneg_left herr (show 0 ≤ b^2/16 by positivity)]

end A36.Moment
