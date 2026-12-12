module

public import LeanPlayground.E17.PoincareEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Sharp exchange inequality on a star

Fix the centre i and one leaf j. Split the function orthogonally into
the sum of the two spaces fixed away from i or j, and its complement.
The complement is handled inductively after removing j.

For a vector p in the sum, let T be the sum of the exchanges with i,
including the identity. The residual r = (|s|-1)p - Tp is fixed away
from i. Hence Tr is fixed everywhere and is orthogonal to p. By symmetry
of T we get ‖r‖² = (|s|-1)⟨p,r⟩, giving the required estimate on p.
-/

@[expose] public noncomputable section
namespace E17.Refine
namespace Poincare

variable {m : ℕ} {s : Finset (Rep m)} {i j : Rep m} {p v : Row m → ℂ}

private def fixedSpace (s : Finset (Rep m)) : Submodule ℂ (EuclideanSpace ℂ (Row m)) where
  carrier := {w | Fixed s w.ofLp}
  zero_mem' := fun _ _ _ _ _ => rfl
  add_mem' := by
    intro p v hp hv i hi j hj x
    simp only [PiLp.add_apply, hp i hi j hj x, hv i hi j hj x]
  smul_mem' := by
    intro c p hp i hi j hj x
    simp only [PiLp.smul_apply, hp i hi j hj x]

private theorem split_two (s t : Finset (Rep m)) (u : Row m → ℂ) :
    ∃ a b v, u = (a+b) + v ∧ Fixed s a ∧ Fixed t b ∧ Perp s v ∧ Perp t v := by
  let K := fixedSpace s ⊔ fixedSpace t
  obtain ⟨p, hp, v, hv, he⟩ := K.exists_add_mem_mem_orthogonal (WithLp.toLp 2 u)
  have h (w : Row m → ℂ) (hw : WithLp.toLp 2 w ∈ K) : gram w v.ofLp = 0 := by
    have e := (K.mem_orthogonal v).mp hv (WithLp.toLp 2 w) hw
    simp only [PiLp.inner_apply, RCLike.inner_apply] at e
    rw [gram, dotProduct_comm]
    exact congrArg Complex.re e
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
  refine ⟨a.ofLp, b.ofLp, v.ofLp, congrArg WithLp.ofLp he, ha, hb, ?_, ?_⟩
  · exact fun w hw => h w (Submodule.mem_sup_left hw)
  · exact fun w hw => h w (Submodule.mem_sup_right hw)

private theorem fixed_after_swap (hi : i ∈ s)
    (hb : Fixed (s.erase j) p) : Fixed (s.erase i) (p ∘ flip i j) := by
  have mem (k : Rep m) (hk : k ∈ s.erase i) : Equiv.swap i j k ∈ s.erase j := by
    obtain ⟨hki,hks⟩ := Finset.mem_erase.mp hk
    by_cases hkj : k = j
    · subst k
      rw [Equiv.swap_apply_right]
      exact Finset.mem_erase.mpr ⟨Ne.symm hki, hi⟩
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    exact Finset.mem_erase.mpr ⟨hkj, hks⟩
  intro k hk l hl x
  have e : flip i j (flip k l x) =
      flip (Equiv.swap i j k) (Equiv.swap i j l) (flip i j x) := by
    funext r
    exact congrArg x (DFunLike.congr_fun (Equiv.swap_mul_eq_mul_swap (Equiv.swap i j) k l) r)
  simp only [Function.comp_apply, e, hb _ (mem k hk) _ (mem l hl)]

private def residual (s : Finset (Rep m)) (i j : Rep m) (p : Row m → ℂ) :=
  (s.erase j).card • p - sumFlip s i p

private theorem sumFlip_add (s : Finset (Rep m)) (i : Rep m) (p v : Row m → ℂ) :
    sumFlip s i (p+v) = sumFlip s i p + sumFlip s i v := by
  funext x
  simp [sumFlip, Finset.sum_add_distrib]

private theorem fixed_residual (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    {a b : Row m → ℂ} (ha : Fixed (s.erase i) a) (hb : Fixed (s.erase j) b) :
    Fixed (s.erase i) (residual s i j (a+b)) := by
  have he : sumFlip s i b = (s.erase j).card • b + b ∘ flip i j := by
    funext x
    rw [sumFlip, ← Finset.sum_erase_add _ _ hj, Pi.add_apply, Pi.smul_apply, Function.comp_apply]
    congr 1
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun k hk => hb _ (Finset.mem_erase.mpr ⟨hij, hi⟩) k hk x
  have hr : residual s i j (a+b) =
      (s.erase j).card • a - sumFlip s i a - b ∘ flip i j := by
    rw [residual, sumFlip_add, he, smul_add]
    abel
  rw [hr]
  intro k hk l hl x
  simp only [Pi.sub_apply, Pi.smul_apply, ha k hk l hl,
    fixed_sumFlip hi ha k (Finset.mem_of_mem_erase hk) l (Finset.mem_of_mem_erase hl),
    fixed_after_swap hi hb k hk l hl]

private theorem gram_residual (s : Finset (Rep m)) (i j : Rep m) (p v : Row m → ℂ) :
    gram (residual s i j p) v =
      (s.erase j).card * gram p v - gram (sumFlip s i p) v := by
  rw [residual, gram, star_sub, star_nsmul, sub_dotProduct, smul_dotProduct, Complex.sub_re,
    nsmul_eq_mul, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  rfl

private theorem projected_bound (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hp : Perp s p) (hr : Fixed (s.erase i) (residual s i j p)) :
    2 * energy p ≤ rowSum s p i := by
  let r := residual s i j p
  have hc : 0 < ((s.erase j).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, hi⟩⟩)
  have hz : gram (sumFlip s i p) r = 0 := by
    rw [sumFlip_comm]
    exact hp _ (fixed_sumFlip hi hr)
  have h₀ : 0 ≤ gram r r := by
    rw [gram_self]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : 0 ≤ gram p r := by
    apply nonneg_of_mul_nonneg_right _ hc
    simpa only [gram_residual s i j p r, hz, sub_zero] using
      (show 0 ≤ gram (residual s i j p) r from h₀)
  rw [gram_comm] at h₁
  unfold r at h₁
  rw [gram_residual, gram_self, Finset.card_erase_of_mem hj,
    Nat.cast_sub (Finset.card_pos.mpr ⟨j,hj⟩), Nat.cast_one] at h₁
  rw [row_id]
  linarith only [h₁]

private theorem split_bound (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hu : Perp s (p+v)) (hr : Fixed (s.erase i) (residual s i j p))
    (hv : Perp (s.erase i) v) (ho : gram p v = 0)
    (ih : 2 * energy v ≤ rowSum (s.erase j) v i) :
    2 * energy (p+v) ≤ rowSum s (p+v) i := by
  have hp : Perp s p := by
    intro w hw
    have h := hu w hw
    have he := hv w (fun a ha b hb => hw a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
    rwa [gram_add', he, add_zero] at h
  have hz := hv _ hr
  rw [gram_residual, ho, mul_zero, zero_sub, neg_eq_zero] at hz
  have hq := projected_bound hi hj hij hp hr
  have he : 2 * energy v ≤ rowSum s v i :=
    ih.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have en : energy (p+v) = energy p + energy v := by
    rw [← gram_self, gram_add, gram_add', gram_add', gram_self, gram_self, gram_comm v p, ho]
    ring
  rw [row_id] at hq he
  rw [row_id, en, sumFlip_add, gram_add, gram_add', gram_add', sumFlip_comm s i v p, hz]
  linarith only [hq, he]

theorem sharp_aux (s : Finset (Rep m)) (hi : i ∈ s) (u : Row m → ℂ) (hu : Perp s u) :
    2 * energy u ≤ rowSum s u i := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    by_cases hs : s.card ≤ 1
    · have hf : Fixed s u := by
        intro a ha b hb x
        rw [Finset.card_le_one.mp hs a ha b hb, flip_self]
      have he : energy u = 0 := (gram_self u).symm.trans (hu _ hf)
      rw [he, mul_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hne : (s.erase i).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hi]
      omega)
    obtain ⟨j, hj'⟩ := hne
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj'
    obtain ⟨a,b,v,rfl,ha,hb,hv,hv'⟩ := split_two (s.erase i) (s.erase j) u
    apply split_bound hi hj (Ne.symm hji) hu (fixed_residual hi hj (Ne.symm hji) ha hb) hv
    · rw [gram_add, hv _ ha, hv' _ hb, add_zero]
    · exact ih (s.erase j) (Finset.erase_ssubset hj) (Finset.mem_erase.mpr ⟨Ne.symm hji,hi⟩) v hv'

end Poincare
open Poincare

theorem sharp_star {m : ℕ} (u : Row m → ℂ) (h : ∀ x, ∑ y ∈ orbit x, u y = 0) :
    energy u ≤ 1/2 * ∑ i : Fin m, ∑ x, ‖u x - u (exch i x)‖^2 := by
  have he := sharp_aux Finset.univ (Finset.mem_univ none) u (perp_univ u h)
  rw [rowSum, Fintype.sum_option, show diff u none none = 0 by simp [diff, flip_self], zero_add] at he
  change 2 * energy u ≤ ∑ i : Fin m, ∑ x, ‖u x - u (exch i x)‖^2 at he
  linarith only [he]

end E17.Refine
