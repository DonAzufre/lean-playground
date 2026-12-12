module

public import LeanPlayground.E17.GridBalance

/-!
# Common changes of grid coordinates

A change of the two local symbol bases by permutations and nonzero
rescalings changes the diagonal weights of both parties in the same
way. The row and column factors occur with identical multiplicities in
both orientations of a pair, so the entire refinement tree survives.
-/

@[expose] public noncomputable section
namespace E17.Grid

variable {p q : W} {a b : Fin 3 → ℝ}

/-- The factors are squared moduli of changes in the local basis vectors. -/
def rescale (a b : Fin 3 → ℝ) (p : W) : W := fun z => a z.1 * b z.2 * p z

theorem rescale_add (a b : Fin 3 → ℝ) (p q : W) :
    rescale a b (p+q) = rescale a b p + rescale a b q := by
  funext z
  exact mul_add _ _ _

theorem rescale_nonneg (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hp : 0 ≤ p) :
    0 ≤ rescale a b p :=
  fun z => mul_nonneg (mul_pos (ha _) (hb _)).le (hp z)

theorem rescale_ne (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (p : W) (z : G) :
    rescale a b p z ≠ 0 ↔ p z ≠ 0 := by
  rw [rescale, mul_ne_zero_iff, and_iff_right (mul_pos (ha _) (hb _)).ne']

theorem mask_rescale (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (p : W) :
    mask (rescale a b p) = mask p := by
  apply mask_ext (mask_lt p)
  exact fun z => (hit z).trans (rescale_ne ha hb p z).symm

private theorem pair_factor (a : Fin 3 → ℝ) {i j k l : Fin 3}
    (h : (i = k ∧ j = l) ∨ (i = l ∧ j = k)) : a i * a j = a k * a l := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact mul_comm _ _

theorem Pair.rescale (h : Pair p q) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    Pair (rescale a b p) (rescale a b q) := by
  obtain ⟨x,x',y,y',hx,hy,hp,hq,h₁,h₂,h₃,h₄,he⟩ := h
  refine ⟨x,x',y,y',hx,hy,fun z => (rescale_ne ha hb p z).trans (hp z),
    fun z => (rescale_ne ha hb q z).trans (hq z),h₁,h₂,h₃,h₄,?_⟩
  unfold Grid.rescale
  calc
    _ = a x.1 * a y.1 * (b x.2 * b y.2) * (p x * q y) := by ring
    _ = _ := by rw [pair_factor a h₃, pair_factor b h₄, he]; ring

theorem Plan.rescale (h : Plan p q) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    Plan (rescale a b p) (rescale a b q) := by
  induction h with
  | @leaf p q hp hq h =>
    refine .leaf (rescale_nonneg ha hb hp) (rescale_nonneg ha hb hq) ?_
    rcases h with hn|hp
    · exact .inl fun x y hx hy =>
        hn x y ((rescale_ne ha hb p x).mp hx) ((rescale_ne ha hb q y).mp hy)
    · exact .inr (hp.rescale ha hb)
  | left _ _ ih ig => rw [rescale_add]; exact .left ih ig
  | right _ _ ih ig => rw [rescale_add]; exact .right ih ig

/-- A common permutation of the axes, followed by a common rescaling. -/
def change (e f : Equiv.Perm (Fin 3)) (a b : Fin 3 → ℝ) (p : W) : W :=
  rescale a b (fun z => p (e z.1, f z.2))

theorem Plan.congr (h : Plan p q) (e f : Equiv.Perm (Fin 3))
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    Plan (change e f a b p) (change e f a b q) :=
  (h.reindex e f).rescale ha hb

theorem congr_iff (e f : Equiv.Perm (Fin 3)) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    Plan (change e f a b p) (change e f a b q) ↔ Plan p q := by
  refine ⟨fun h => ?_,fun h => h.congr e f ha hb⟩
  let c := fun i => (a (e.symm i))⁻¹
  let d := fun j => (b (f.symm j))⁻¹
  have hc (i) : 0 < c i := inv_pos.mpr (ha _)
  have hd (j) : 0 < d j := inv_pos.mpr (hb _)
  have hinv (r : W) : change e.symm f.symm c d (change e f a b r) = r := by
    funext z
    simp only [change, rescale, c, d, Equiv.apply_symm_apply]
    rw [← mul_inv, inv_mul_cancel_left₀ (mul_pos (ha _) (hb _)).ne']
  simpa only [hinv] using h.congr e.symm f.symm hc hd

end E17.Grid
