module

public import LeanPlayground.A36.HalfRank.Shift
public import LeanPlayground.A36.HalfRank.Doubling
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# A pigeonhole argument for small values

When distances in the small box avoid an interval, any maximal separated
set covers it at the finer scale. The fixed decomposition of the large box
then codes every value of a shifted sum using only a bounded number of
points of the separated set, independently of the side length.
-/

@[expose] public noncomputable section

namespace A36.HalfRank

open Finset

private theorem net (X : Set ℂ) (hf : X.Finite) (h0 : 0 ∈ X) (h1 : 1 ∈ X)
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (gap : ∀ z ∈ X, ∀ w ∈ X, ‖z - w‖ ≤ a → ‖z - w‖ ≤ b) :
    ∃ R : Finset ℂ, 1 < R.card ∧ (∀ z ∈ R, z ∈ X) ∧
      (∀ x y : R, x ≠ y → a < ‖x.val - y.val‖) ∧
      ∀ z ∈ X, ∃ w : R, ‖z - w.val‖ ≤ b := by
  classical
  let P := fun S : Finset ℂ => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → a < ‖x-y‖
  let F := hf.toFinset.powerset.filter P
  have hm (S : Finset ℂ) : S ∈ F ↔ (∀ x ∈ S, x ∈ X) ∧ P S := by
    simp [F, Finset.subset_iff]
  have h01 : {0,1} ∈ F := by
    apply (hm _).mpr
    refine ⟨by simp [h0,h1], ?_⟩
    intro x hx y hy hn
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all
  obtain ⟨R,hR,hmax⟩ := exists_max_image F Finset.card ⟨_,h01⟩
  obtain ⟨hsub, hsep⟩ := (hm R).mp hR
  refine ⟨R, ?_, hsub, fun x y h => hsep _ x.property _ y.property
    (fun e => h (Subtype.ext e)), ?_⟩
  · have ht := hmax _ h01
    simpa [Nat.succ_le_iff] using ht
  intro z hz
  by_contra! bad
  have hfar (w : ℂ) (hw : w ∈ R) : a < ‖z-w‖ :=
    lt_of_not_ge fun h => (bad ⟨w,hw⟩).not_ge (gap _ hz _ (hsub w hw) h)
  have hn : z ∉ R := fun h => by simpa [ha.not_gt] using hfar z h
  have hi : insert z R ∈ F := by
    refine (hm _).mpr ⟨?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact hz
      · exact hsub _ h
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl|hxR <;> rcases mem_insert.mp hy with rfl|hyR
    · exact False.elim (hxy rfl)
    · exact hfar y hyR
    · rw [norm_sub_rev]
      exact hfar x hxR
    · exact hsep _ hxR _ hyR hxy
  simpa [card_insert_of_notMem hn] using hmax _ hi

variable {ι μ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [Fintype σ]
  {H : ℕ} {x : ι → ℂ}

abbrev Blocks (ι : Type) := ((ι → Fin 3) × Fin 3)

private theorem encode (hx : ∀ i, ‖x i‖ = 1) (hH : 0 < H)
    {R : Finset ℂ} {b : ℝ}
    (cover : ∀ z ∈ box x H, ∃ w : R, ‖z - w.val‖ ≤ b) :
    ∃ decode : (Blocks ι → R) → ℂ, ∀ z ∈ box x (3*H),
      ∃ v, ‖z - decode v‖ ≤ Fintype.card (Blocks ι) * ((2:ℝ)^(2*H)*b) := by
  obtain ⟨c,hc,dc⟩ := doubling x hx H hH
  refine ⟨fun v => ∑ j, c j * (v j).val, ?_⟩
  intro z hz
  obtain ⟨f,hf,rfl⟩ := dc z hz
  choose v hv using fun j => cover _ (hf j)
  refine ⟨v, ?_⟩
  simp only [← sum_sub_distrib, ← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hc i) (hv i) (norm_nonneg _) (by positivity)

/-- Two distinct families have the same code on all of the small grid.
Their difference is large somewhere in coefficient space and small on that grid. -/
theorem packing (hx : ∀ i, ‖x i‖ = 1) (hH : 0 < H)
    (he : H^Fintype.card ι ≤ 2^H) (hμ : Fintype.card μ ≤ 2^H)
    (hsize : Fintype.card (Blocks ι) * Fintype.card σ < Fintype.card μ)
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (gap : ∀ z ∈ box x H, ∀ w ∈ box x H, ‖z - w‖ ≤ a → ‖z - w‖ ≤ b)
    (G : μ → σ → ℂ) (hG : ∀ j k, ∃ p : ι → ℕ, (∀ i, p i ≤ H) ∧ G j k = ∏ i, x i ^ p i) :
    ∃ z w : μ → ℂ, (∀ j, z j ∈ box x H) ∧ (∀ j, w j ∈ box x H) ∧
      (∃ j, a < ‖z j - w j‖) ∧ ∀ k, ‖∑ j, (z j - w j) * G j k‖ ≤
        2 * (Fintype.card (Blocks ι) * ((2:ℝ)^(2*H)*b)) := by
  classical
  obtain ⟨R,hR,hsub,hsep,cover⟩ := net _ (box_finite x H) (box_zero x H) (box_one x hH)
    ha ha' gap
  obtain ⟨decode,enc⟩ := encode hx hH cover
  let F (z : μ → R) (k : σ) := ∑ j, (z j).val * G j k
  have hF (z : μ → R) (k : σ) : F z k ∈ box x (3*H) := by
    choose p hp heq using fun j => hG j k
    simp only [F, heq]
    exact shift_sum x he hμ _ (fun j => hsub _ (z j).property) p hp
  choose code hc using fun z k => enc _ (hF z k)
  have hcard : Fintype.card (σ → Blocks ι → R) < Fintype.card (μ → R) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ← pow_mul, Fintype.card_coe]
    exact Nat.pow_lt_pow_right hR hsize
  obtain ⟨z,w,hne,hcode⟩ := Fintype.exists_ne_map_eq_of_card_lt code hcard
  refine ⟨fun j => (z j).val, fun j => (w j).val, fun j => hsub _ (z j).property,
    fun j => hsub _ (w j).property, ?_, ?_⟩
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    exact ⟨j, hsep _ _ hj⟩
  · intro k
    simp only [sub_mul, sum_sub_distrib]
    have hz := hc z k
    rw [hcode] at hz
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub (F z k) _ (F w k)).trans
      (add_le_add hz (by rw [norm_sub_rev]; exact hc w k))

end A36.HalfRank
