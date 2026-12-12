module

public import LeanPlayground.A36.Flags.Infinity
public import LeanPlayground.A36.Flags.Cumulative
public import LeanPlayground.A36.ThreePrime.Thin
public import LeanPlayground.A36.ThreePrime.Grid

/-!
# Independent vectors at the two opposite extrema

Each coarse extreme is a cumulative cut for the refined valuation. Distinct
fine values within it yield independent even vectors. The two Fourier
supports are disjoint, and both spatial supports have density at most
one half on every coset of every nontrivial subgroup.
-/

@[expose] public noncomputable section

namespace A36.Flags

open IsLocalRing Finset ThreePrime

variable {n : ℕ} [NeZero n]

/-- An even family with fixed simultaneous supports and sparse spatial fibers. -/
structure Band (S T : Finset (ZMod n)) (a : ℕ) : Prop where
  size : S.card = T.card
  even : ∀ j, -j ∈ T ↔ j ∈ T
  reflected : ∀ j, -j ∈ S ↔ j ∈ S
  sparse : ∀ (p d : ℕ) [NeZero p], 1 < p → d * p = n → ∀ i : ZMod n,
    2 * #{j : ZMod p | i + (d : ZMod n) * (j.val : ZMod n) ∈ S} ≤ p
  space : ∃ f : Fin a → ZMod n → ℂ, LinearIndependent ℂ f ∧
      (∀ i j, f i (-j) = f i j) ∧ (∀ i j, f i j ≠ 0 → j ∈ S) ∧
      (∀ i j, transform (f i) j ≠ 0 → j ∈ T)

private def topSet (V : ValuationSubring ℂ) (M : V.ValueGroup) (z : ZMod n → ℂ) :=
  univ.filter fun j => M ≤ V.valuation (z j)

private def depth (W : ValuationSubring ℂ) (S : Finset (ZMod n)) (z : ZMod n → ℂ) :=
  (S.image fun i => W.valuation (z i)).card

private theorem top_band (V W : ValuationSubring ℂ) [CharZero (ResidueField W)] (hw : W ≤ V)
    (M : V.ValueGroup) (hM : 1 < M) (t : ℝ) (hu : Uniform (phase (n := n) t))
    (hi : ∀ j : ZMod n, V.valuation (phase t j) ≤ M)
    (lo : ∀ j : ZMod n, V.valuation ((phase t j)⁻¹) ≤ M) :
    Band (topSet V M (phase (n := n) t)) (topSet V M (transform (phase t)))
      (depth W (topSet V M (phase (n := n) t)) (phase t)) := by
  let z := phase (n := n) t
  let w := transform z
  let D := (insert 0 (univ.image z ∪ univ.image w))
  let E := D.filter fun y => V.valuation y < M
  have hpos : 0 < M := zero_lt_one.trans hM
  obtain ⟨x, hx, hmax⟩ := exists_max_image E W.valuation
    ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,by rwa [map_zero]⟩⟩
  have cut (f : ZMod n → ℂ) (hf : ∀ j, f j ∈ D) :
      (univ.filter fun j => W.valuation x < W.valuation (f j)) = topSet V M f := by
    apply filter_congr
    intro j _
    exact ⟨fun h => le_of_not_gt fun h' => h.not_ge
      (hmax _ (mem_filter.mpr ⟨hf j,h'⟩)), fun h =>
      refine_lt hw ((mem_filter.mp hx).2.trans_le h)⟩
  have cz := cut z (fun j => mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ j))))
  have cw := cut w (fun j => mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ j))))
  have hc := cumulative W z (norm_phase t) (phase_neg t) hu x
  dsimp only at hc
  change (univ.filter fun j => W.valuation x < W.valuation (transform z j)) = _ at cw
  rw [cz,cw] at hc
  obtain ⟨hsize,f,hf,he,hS,hT⟩ := hc
  refine ⟨hsize, ?_, ?_, ?_, ?_⟩
  · intro j
    simp only [topSet, mem_filter, mem_univ, transform_even (phase_neg t)]
  · intro j
    simp only [topSet, mem_filter, mem_univ, phase_neg t]
  · intro p d _ hp hd i
    have hl (j : ZMod n) : M⁻¹ ≤ V.valuation (phase t j) := by
      have := lo j
      rw [Valuation.map_inv] at this
      simpa only [inv_inv] using (inv_le_inv₀ hpos
        (inv_pos.mpr (V.valuation.pos_iff.mpr (phase_ne_zero t j)))).mpr this
    have hn : M⁻¹ < M := (inv_lt_one_of_one_lt₀ hM).trans hM
    have hb := ThreePrime.half
      (fun j : ZMod p => V.valuation (phase t (i + (d : ZMod n) * (j.val : ZMod n))))
      (inv_pos.mpr hpos) hn (inv_mul_cancel₀ hpos.ne').ge
      (fun j => hl _) (by rw [← map_prod, prod_stride hd hp, map_one])
    simpa only [topSet, mem_filter, mem_univ, true_and, ZMod.card,
      show ∀ j : ZMod n, M ≤ V.valuation (phase t j) ↔ V.valuation (phase t j) = M from
        fun j => ⟨fun h => (hi j).antisymm h,fun h => h.ge⟩] using hb
  · let L := (topSet V M z).image fun j => W.valuation (z j)
    let e : Fin L.card ≃ L := (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm
    exact ⟨f ∘ e, hf.comp e e.injective, fun i => he _, fun i => hS _, fun i => hT _⟩

/-- The two bands together carry at least as many independent directions
as an algebraically independent family of phases. -/
theorem extremes {r : ℕ} (t : ℝ) (hu : Uniform (phase (n := n) t))
    (s : Fin r → ZMod n) (h : AlgebraicIndependent ℚ (fun i => phase t (s i))) :
    ∃ (S T U Y : Finset (ZMod n)) (a b : ℕ),
      Band S T a ∧ Band U Y b ∧ Disjoint T Y ∧ r ≤ a+b := by
  let z := phase (n := n) t
  let w := phase (n := n) (-t)
  have hw (j : ZMod n) : w j = (z j)⁻¹ := by
    simp [z,w,phase,neg_mul,Complex.exp_neg]
  have hu' : Uniform w := by
    rw [show w = fun j => (z j)⁻¹ from funext hw]
    exact uniform_inv _ (norm_phase t) hu
  let x (p : ZMod n × Bool) := if p.2 then z p.1 else w p.1
  obtain ⟨V,W,hWV,hV,hW,M,hM,hx,u,huM,hi⟩ := infinity x (fun i => (s i,true)) h
  have zp (j) : V.valuation (z j) ≤ M := hx (j,true)
  have wp (j) : V.valuation (w j) ≤ M := hx (j,false)
  have zn (j) : V.valuation ((z j)⁻¹) ≤ M := hw j ▸ wp j
  have wn (j) : V.valuation ((w j)⁻¹) ≤ M := by rw [hw, inv_inv]; exact zp j
  let S := topSet V M z
  let U := topSet V M w
  let T := topSet V M (transform z)
  let Y := topSet V M (transform w)
  refine ⟨S,T,U,Y,depth W S z,depth W U w,top_band V W hWV M hM t hu zp zn,
    top_band V W hWV M hM (-t) hu' wp wn,?_,?_⟩
  · refine disjoint_left.mpr fun j hj hk => ?_
    have ht : 1 < V.valuation (transform z j) := hM.trans_le (mem_filter.mp hj).2
    have hy : 1 < V.valuation (transform w j) := hM.trans_le (mem_filter.mp hk).2
    have hn : V.valuation (n : ℂ) = 1 := by
      have hunit : IsUnit (n : V) := by
        rw [← residue_ne_zero_iff_isUnit, map_natCast]
        exact Nat.cast_ne_zero.mpr (NeZero.ne n)
      rw [← map_natCast V.subtype n]
      exact (V.valuation_eq_one_iff _).mp hunit
    have hm := transform_mul_inverse (norm_phase t) hu j
    rw [← show w = fun j => (phase t j)⁻¹ from funext hw, transform_even (phase_neg (-t))] at hm
    have hmul := one_lt_mul_of_lt_of_le ht hy.le
    rw [← map_mul, show transform z j * transform w j = n from hm, hn] at hmul
    exact lt_irrefl _ hmul
  · let L := S.image (fun i => W.valuation (z i))
    let R := U.image (fun i => W.valuation (w i))
    have sub : (univ.image fun i => W.valuation (x (u i))) ⊆ L ∪ R := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      have hv := (huM i).ge
      by_cases hb : (u i).2 = true
      · simp only [x,hb,ite_true] at hv ⊢
        exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hv⟩))
      · simp only [x,hb] at hv ⊢
        exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hv⟩))
    have hc := (card_le_card sub).trans (card_union_le L R)
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin] at hc
    exact hc

end A36.Flags
