module

public import LeanPlayground.A36.ThreePrime.Grid
public import LeanPlayground.A36.ThreePrime.Fourier

/-!
# Coprime product coordinates with the standard Fourier characters

Use complementary strides for positions and the inverse Chinese remainder
map for frequencies. This gives exactly the standard characters in each
factor, so the one-dimensional transform is the iterated transform.
-/

@[expose] public section

namespace A36.Flags

open Finset ThreePrime

variable {p q : ℕ} [NeZero p] [NeZero q] (hc : Nat.Coprime p q)

private theorem stride_character {a b n : ℕ} [NeZero a] [NeZero b] [NeZero n]
    (hn : n = a * b) (k : ZMod n) (x : ZMod b) :
    character (k * ((a : ZMod n) * (x.val : ZMod n))) = character ((k.val : ZMod b) * x) := by
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne a)
  have h : k * ((a : ZMod n) * (x.val : ZMod n)) = ↑(a * (k.val * x.val) : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, mul_left_comm]
  have h' : (n : ℂ) = (a : ℂ) * b := by exact_mod_cast hn
  rw [h, character_natCast, Nat.cast_mul, h', mul_left_comm _ (a : ℂ),
    mul_div_mul_left _ _ ha, ← character_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]

private theorem kernel (k : ZMod p) (j : ZMod q) (x : ZMod p) (y : ZMod q) :
    character ((ZMod.chineseRemainder hc).symm (k,j) * grid hc (x,y)) =
      character (k*x) * character (j*y) := by
  let z := (ZMod.chineseRemainder hc).symm (k,j)
  have hz : (↑z.val : ZMod p × ZMod q) = (k,j) := by
    rw [← map_natCast (ZMod.chineseRemainder hc), ZMod.natCast_zmod_val]
    exact RingEquiv.apply_symm_apply _ _
  have hk : (z.val : ZMod p) = k := congrArg Prod.fst hz
  have hj : (z.val : ZMod q) = j := congrArg Prod.snd hz
  change character (z * grid hc (x,y)) = _
  rw [grid_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, mul_add, AddChar.map_add_eq_mul,
    stride_character (Nat.mul_comm p q), stride_character (rfl : p*q = p*q), hk, hj]

private theorem iterated (f : ZMod (p*q) → ℂ) (k : ZMod p) (j : ZMod q) :
    transform (fun y => transform (fun x => f (grid hc (x,y))) k) j =
      transform f ((ZMod.chineseRemainder hc).symm (k,j)) := by
  unfold transform
  rw [← Equiv.sum_comp (grid hc), Fintype.sum_prod_type, sum_comm]
  simp only [sum_mul, kernel, mul_assoc]

private theorem sum_slices {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] (e : α × β ≃ γ) (S : Finset γ) :
    ∑ i : α, #{j : β | e (i,j) ∈ S} = #S := by
  simp only [card_filter]
  rw [← Fintype.sum_prod_type (fun z => if e z ∈ S then 1 else 0)]
  rw [Equiv.sum_comp e (fun z => if z ∈ S then 1 else 0), sum_boole]
  simp

include hc

/-- Transfer a simultaneous support condition on a cycle to rectangular
coordinates, preserving independence, sizes and reflection symmetry. -/
theorem to_grid (S T : Finset (ZMod (p*q)))
    (hT : ∀ j, -j ∈ T ↔ j ∈ T) (hS : ∀ j, -j ∈ S ↔ j ∈ S)
    {ι : Type} [Fintype ι] (f : ι → ZMod (p*q) → ℂ) (hli : LinearIndependent ℂ f)
    (he : ∀ i j, f i (-j) = f i j)
    (hs : ∀ i j, f i j ≠ 0 → j ∈ S)
    (ht : ∀ i j, transform (f i) j ≠ 0 → j ∈ T) :
    ∃ (s : ZMod q → Finset (ZMod p)) (t : ZMod p → Finset (ZMod q)),
      (∑ j, (s j).card) = S.card ∧ (∑ i, (t i).card) = T.card ∧
      (∀ j, (s (-j)).card = (s j).card) ∧ (∀ i, (t (-i)).card = (t i).card) ∧
      ∃ F : ι → ZMod p → ZMod q → ℂ, LinearIndependent ℂ F ∧
        (∀ i x y, F i (-x) (-y) = F i x y) ∧
        (∀ i x y, x ∉ s y → F i x y = 0) ∧
        (∀ i k j, j ∉ t k → transform (fun y => transform (fun x => F i x y) k) j = 0) := by
  let s := fun y : ZMod q => univ.filter fun x : ZMod p => grid hc (x,y) ∈ S
  let t := fun k : ZMod p => univ.filter fun j : ZMod q =>
    (ZMod.chineseRemainder hc).symm (k,j) ∈ T
  let F := fun i (x : ZMod p) (y : ZMod q) => f i (grid hc (x,y))
  refine ⟨s, t, sum_slices ((Equiv.prodComm _ _).trans (grid hc)) S,
    sum_slices (ZMod.chineseRemainder hc).symm.toEquiv T, ?_, ?_, F, ?_, ?_, ?_, ?_⟩
  · intro y
    simp only [s, card_filter]
    symm
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
    rw [Equiv.neg_apply, ← Prod.neg_mk, grid_neg]
    simp only [hS]
  · intro k
    simp only [t, card_filter]
    symm
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun j => ?_
    rw [Equiv.neg_apply, ← Prod.neg_mk, map_neg]
    simp only [hT]
  · let L : (ZMod p → ZMod q → ℂ) →ₗ[ℂ] (ZMod (p*q) → ℂ) :=
      { toFun := fun g z => g ((grid hc).symm z).1 ((grid hc).symm z).2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hL : L ∘ F = f := by
      funext i z
      change f i (grid hc ((grid hc).symm z)) = f i z
      rw [Equiv.apply_symm_apply]
    exact LinearIndependent.of_comp L (hL.symm ▸ hli)
  · intro i x y
    change f i (grid hc (-(x,y))) = f i (grid hc (x,y))
    rw [grid_neg, he]
  · intro i x y hx
    exact by_contra fun h => hx (mem_filter.mpr ⟨mem_univ _, hs i _ h⟩)
  · intro i k j hj
    unfold F
    rw [iterated]
    exact by_contra fun h => hj (mem_filter.mpr ⟨mem_univ _, ht i _ h⟩)

end A36.Flags
