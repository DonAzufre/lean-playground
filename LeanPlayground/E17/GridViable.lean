module

public import LeanPlayground.E17.GridSlice
public import LeanPlayground.E17.WedgeGram

/-!
# Kernel and metric constraints at any node of an exact protocol

If one symbol is missing in the first register on one side, the other
register must support exact one-copy conversion for each residual slice.
Both registers play the same role. In particular no nonzero first Kraus
operator can annihilate an entire symbol, in any basis on either copy.
-/

@[expose] public noncomputable section
namespace E17.Grid
open Matrix Wedge

variable {P : Terminal} {H J I L : Type} [Fintype H] [DecidableEq H]
    [Fintype J] [DecidableEq J] [Fintype I] [Fintype L]
    {U V : Matrix H Site ℂ} {S : Bi (Fin 2)} {t : Bool} {a b : SymbolVec}

omit [DecidableEq H] [Fintype J] [DecidableEq J] in
private theorem post {A : Matrix J H ℂ} {U : Matrix H Site ℂ} (h : slice t U b = 0) :
    slice t (A * U) b = 0 := by rw [slice_mul, h, Matrix.mul_zero]

theorem Tree.fit (h : Tree P U V S) (he : loss S = 0)
    (hz : slice t U b = 0 ∨ slice t V a = 0) :
    Fit (slice t U a) (slice t V b) := by
  induction h with
  | @done H _ _ U V e _ =>
    have hr : Complete (fun _ : Unit => relabel e) :=
      (complete_single _).mpr (relabel_complete e)
    apply Fit.left hr
    intro _
    apply Fit.right hr
    intro _
    rw [← slice_mul, ← slice_mul]
    rcases hz with hz|hz
    · exact Fit.done (slice_leaf he (post hz) a)
    · have he' : loss (act (relabel e * V) (relabel e * U) (copies 3 2)) = 0 :=
        (swap_loss _ _).trans he
      exact (Fit.done (slice_leaf he' (post hz) b)).swap
  | @round H J I L _ _ _ _ _ _ U V A B T ha hb next ih =>
    have hn (i : I) (j : L) : 0 ≤ loss (T i j) := loss_nonneg (next i j)
    simp only [loss_sum] at he
    have hz' (i : I) : ∑ j, loss (T i j) = 0 :=
      eq_zero (fun i => Finset.sum_nonneg fun j _ => hn i j) he i
    apply Fit.left ha
    intro i
    apply Fit.right (hb i)
    intro j
    rw [← slice_mul, ← slice_mul]
    exact ih i j (eq_zero (hn i) (hz' i) j) (hz.imp post post)

theorem slices (h : Run (Fin 2) (act U V (copies 3 2)) S)
    (he : S.trace.re * 2 = overlap S) (hz : slice t U b = 0 ∨ slice t V a = 0) :
    Fit (slice t U a) (slice t V b) :=
  (of_run h rfl).fit (sub_eq_zero.mpr he) hz

private theorem ident_slice (t : Bool) (b u : SymbolVec) (x y : Fin 3) :
    (slice t (1 : Matrix Site Site ℂ) b *ᵥ u) (coord t x y) = b x * u y := by
  have inj (i s : Fin 3) : coord t x y = coord t s i ↔ x=s ∧ y=i := by
    constructor
    · intro he
      cases t
      · exact ⟨congrArg (fun z : Site => z.2.1) he, congrArg (fun z : Site => z.1) he⟩
      · exact ⟨congrArg (fun z : Site => z.1) he, congrArg (fun z : Site => z.2.1) he⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [Matrix.mulVec, dotProduct, slice, Matrix.of_apply, Matrix.one_apply,
    inj, ite_mul, one_mul, zero_mul, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem ident_kernel (hb : b ≠ 0) (u : SymbolVec)
    (h : slice t (1 : Matrix Site Site ℂ) b *ᵥ u = 0) : u = 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hb
  funext y
  exact (mul_eq_zero.mp ((ident_slice t b u x y).symm.trans
    (congrFun h (coord t x y)))).resolve_left hx

omit [DecidableEq J] in
private theorem vanish (A : Matrix J Site ℂ) (hb : b ≠ 0)
    (hf : ∀ a, Fit (slice t A a) (slice t (1 : Matrix Site Site ℂ) b)) : A = 0 := by
  have hz (a : SymbolVec) : slice t A a = 0 := by
    rcases (hf a).1.swap with h|h|⟨_,u,hu,h⟩
    · have hn := ident_kernel hb b (by rw [h, Matrix.zero_mulVec])
      exact (hb hn).elim
    · exact h
    · exact (hu (ident_kernel hb u h)).elim
  ext i ⟨x,y,⟨⟩⟩
  change A i (x,y,()) = 0
  cases t
  · simpa [slice, coord, Pi.single_apply] using
      congrArg (fun M : Matrix J (Fin 3) ℂ => M i x) (hz (Pi.single y 1))
  · simpa [slice, coord, Pi.single_apply] using
      congrArg (fun M : Matrix J (Fin 3) ℂ => M i y) (hz (Pi.single x 1))

/-- This first-round obstruction places no restrictions on later measurements. -/
theorem first_full {A : I → Matrix J Site ℂ} {B : I → L → Matrix J Site ℂ}
    {T : I → L → Bi (Fin 2)} (ha : Complete A) (hb : ∀ i, Complete (B i))
    (hs : ∀ i j, Run (Fin 2) (act (A i) (B i j) (copies 3 2)) (T i j))
    (he : testClose (∑ i, ∑ j, T i j) (bellProj (Fin 2)) 0)
    (i : I) (hi : A i ≠ 0) (t : Bool) (b : SymbolVec) (hne : b ≠ 0) :
    slice t (A i) b ≠ 0 := by
  have hr := Run.round ha hb hs
  have hin := copies_state (by decide : 2 ≤ 3) 2
  have htr := hr.trace_eq.trans hin.2
  have hu := (overlap_bounds (hr.psd hin.1)).2
  have hl := he.bell_error
  simp only [htr, Fintype.card_fin, Nat.cast_ofNat, Complex.one_re, mul_one] at hl hu
  have hx : loss (∑ i, ∑ j, T i j) = 0 := by
    rw [loss, htr, Complex.one_re]; linarith only [hl,hu]
  have hn (i : I) (j : L) : 0 ≤ loss (T i j) := loss_nonneg (of_run (hs i j) rfl)
  simp only [loss_sum] at hx
  have hz : ∑ j, loss (T i j) = 0 :=
    eq_zero (fun i => Finset.sum_nonneg fun j _ => hn i j) hx i
  intro h
  apply hi
  apply vanish (t := t) _ hne
  intro a
  apply Fit.right (hb i)
  intro j
  rw [← slice_mul, Matrix.mul_one]
  exact slices (hs i j) (sub_eq_zero.mp (eq_zero (hn i) hz j)) (.inl h)

end E17.Grid
