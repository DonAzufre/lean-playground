module

public import LeanPlayground.A36.Cycle65.Narrow
public import LeanPlayground.A36.Cycle65.Support
public import LeanPlayground.A36.PrimeGrid

/-! # Retaining the order of frequency pairs through the reduction at thirteen -/

@[expose] public section

namespace A36.Cycle65
open FiveRows ThreePrime Finset IsLocalRing

/-- The reduced array has two saturated rows. Its sorted nonzero
frequency pairs have widths at least eight and two respectively. -/
def ReducedShape : Prop :=
  ∀ {L : Type} [Field L] [CharP L 13] (w : L), IsPrimitiveRoot w 5 →
    ∀ B : ZMod 5 → ZMod 13 → L, (∃ r j, B r j ≠ 0) → (∀ r j, B (-r) (-j) = B r j) →
      (∀ r, weight (B r) ≤ 6) → (∀ j, weight (fun r => B r j) ≤ 2) →
      (∑ l, width (mode w B l)) ≤ 26 →
      (∃ ε : ZMod 13, (ε = 1 ∨ ε = -1) ∧ (∀ j, B 1 j ≠ 0 ↔ j^6 = ε) ∧
        (∀ j, B 2 j ≠ 0 ↔ j^6 = -ε)) ∧
      (8 ≤ width (mode w B 1) ∧ 2 ≤ width (mode w B 2) ∨
        8 ≤ width (mode w B 2) ∧ 2 ≤ width (mode w B (-1)))

/-- Any one extreme satisfying the two line bounds must have two
narrow slices. The shape of the two saturated rows is retained to
control the opposite extreme. -/
theorem classify {K : Type} [Field K] [CharZero K] (shape : ReducedShape)
    (w u : K) (hw : IsPrimitiveRoot w 5) (hu : IsPrimitiveRoot u 13)
    (F : ZMod 5 → ZMod 13 → K) (hpos : ∃ r j, F r j ≠ 0)
    (hsym : ∀ r j, F (-r) (-j) = F r j)
    (hr : ∀ r, weight (F r) ≤ 6) (hc : ∀ j, weight (fun r => F r j) ≤ 2)
    (T : ZMod 5 → ℕ) (ht : ∀ l, T (-l) = T l)
    (hsize : ∑ l, T l = weight (Function.uncurry F))
    (hfreq : ∀ l, weight (freq w u F l) = T l) :
    Narrow w u F ∧ ∃ ε : ZMod 13, (ε = 1 ∨ ε = -1) ∧
      (∀ j, F 1 j ≠ 0 ↔ j^6 = ε) ∧ (∀ j, F 2 j ≠ 0 ↔ j^6 = -ε) := by
  classical
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨V, c, f, hchar, hne, hf, hpos', sub⟩ := rescale_grid 13 F hpos
  let W : V := ⟨w, root_mem V (by decide) hw.pow_eq_one⟩
  let v := residue V W
  let B := fun r j => residue V (f r j)
  have hv : IsPrimitiveRoot v 5 := primitive_reduce (p := 13) V (by decide) W hw
  have hs (r j) : B (-r) (-j) = B r j :=
    congrArg (residue V) (Subtype.ext (by rw [hf, hf, hsym]))
  have hd (l) : width (mode v B l) ≤ T l := by
    apply (width_le_iff _ _).mpr
    exact PrimeGrid.mode V W (one_mul 13).symm u hu F f c hne hf l _ (hfreq l)
  have hsum : (∑ l, width (mode v B l)) ≤ 26 := by
    refine (sum_le_sum (fun l _ => hd l)).trans ?_
    rw [hsize]
    calc
      _ = ∑ j, weight (fun r => F r j) := by
        simp only [weight, card_filter, Fintype.sum_prod_type]
        rw [sum_comm]
        rfl
      _ ≤ ∑ _ : ZMod 13, 2 := sum_le_sum fun j _ => hc j
      _ = 26 := by rw [sum_const, card_univ, ZMod.card]; rfl
  obtain ⟨⟨ε, he, h1, h2⟩, H⟩ := shape v hv B hpos' hs
    (fun r => (weight_le_of_support (sub r)).trans (hr r))
    (fun j => (weight_le_of_support (fun r => sub r j)).trans (hc j)) hsum
  obtain ⟨hf1, hf2, -, hn⟩ := support F B sub hr hc hsym ε he h1 h2
  refine ⟨narrow w u hw hu F hsym hc ε he hf1 hf2 hn T ht hsize hfreq ?_, ε, he, hf1, hf2⟩
  rcases H with ⟨hl, hm⟩|⟨hl, hm⟩
  · exact Or.inl ⟨hl.trans (hd 1), hm.trans (hd 2)⟩
  · exact Or.inr ⟨hl.trans (hd 2), (hm.trans (hd (-1))).trans (ht 1).le⟩

end A36.Cycle65
