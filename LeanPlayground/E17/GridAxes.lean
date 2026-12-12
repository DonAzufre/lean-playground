module

public import LeanPlayground.E17.GridCongruence
public import LeanPlayground.E17.GridMaximum
public import LeanPlayground.E17.GridSeven

/-!
# Uniqueness of the product basis for regular diagonal weights

A pair of rows is distinguished by a nonzero two-by-two minor. Under
this hypothesis for both rows and columns, a product change of basis
preserving diagonality acts by a permutation and rescaling on each axis.
Consequently a plan can be transported using the shared party alone.
-/

@[expose] public noncomputable section
namespace E17.Grid
open Matrix
open scoped Kronecker

variable {p q r : W}

/-- Every pair of rows is linearly independent. -/
def SeparateRows (p : W) : Prop :=
  ∀ i i' : Fin 3, i ≠ i' → ∃ j j' : Fin 3,
    p (i,j)*p (i',j') ≠ p (i,j')*p (i',j)

/-- The row and column axes can each be recovered from the weight matrix. -/
def Axes (p : W) : Prop := SeparateRows p ∧ SeparateRows (fun z => p (z.2,z.1))

private theorem axes_of_minors (e : Equiv.Perm (Fin 3))
    (h : ∀ i j : Fin 3, i ≠ j → p (i,e i)*p (j,e j) ≠ p (i,e j)*p (j,e i)) : Axes p := by
  refine ⟨fun i j hij => ⟨e i,e j,h i j hij⟩,?_⟩
  intro a b hab
  refine ⟨e.symm a,e.symm b,?_⟩
  simpa only [Equiv.apply_symm_apply,mul_comm] using h _ _ (e.symm.injective.ne hab)

theorem PermSix.axes (hp : PermSix p) : Axes p := by
  obtain ⟨e,he⟩ := hp
  apply axes_of_minors e
  intro i j hij
  have hz : p (i,e i) = 0 := by simpa using he i i
  rw [hz,zero_mul]
  exact (mul_ne_zero ((he i j).mpr hij) ((he j i).mpr hij.symm)).symm

theorem Seven.axes (hp : Seven p) : Axes p := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hr,hc,he⟩ := hp
  change a ≠ c at hr
  change b ≠ d at hc
  let f := Equiv.swap a b
  let e := f.trans (Equiv.swap (f c) d)
  have hf : f a = b := Equiv.swap_apply_left _ _
  have h₁ : e a = b := by
    change Equiv.swap (f c) d (f a) = b
    rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne hr) (hf ▸ hc),hf]
  have h₂ : e c = d := Equiv.swap_apply_left _ _
  have hz (i j) : p (i,e j) ≠ 0 ↔ (i ≠ a ∨ j ≠ a) ∧ (i ≠ c ∨ j ≠ c) := by
    rw [he,← h₁,← h₂]
    simp only [ne_eq,Prod.mk.injEq,Equiv.apply_eq_iff_eq]
    tauto
  apply axes_of_minors e
  intro i j hij
  have same : p (i,e i)*p (j,e j) = 0 := by
    by_contra hn
    obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hn
    have hai := (hz _ _).mp hi
    have haj := (hz _ _).mp hj
    have pigeon : ∀ i j a c : Fin 3, i ≠ j → a ≠ c →
        i = a ∨ i = c ∨ j = a ∨ j = c := by decide
    grind
  rw [same]
  exact (mul_ne_zero ((hz _ _).mpr (by grind)) ((hz _ _).mpr (by grind))).symm

theorem Plan.full_axes (h : Plan p q) (hp : p ≠ 0) (hq : mask q = 511) : Axes q := by
  obtain ⟨e,he⟩ := h.six_of_full hp hq
  exact axes_of_minors e fun _ _ hij => (h.full_minor hq he hij).ne'

abbrev SymbolMatrix := Matrix (Fin 3) (Fin 3) ℂ

def form (p : W) : Matrix G G ℂ := diagonal fun z => (p z : ℂ)

/-- Each new basis vector is a nonzero multiple of the indicated old one. -/
def AxisMap (A : SymbolMatrix) (e : Equiv.Perm (Fin 3)) : Prop :=
  ∀ i k, A i k ≠ 0 ↔ i = e k

variable {A B C D : SymbolMatrix}

private theorem row_ne (ha : IsUnit A) (i : Fin 3) : ∃ k, A i k ≠ 0 := by
  obtain ⟨L,hL⟩ := ha.exists_right_inv
  by_contra! h
  have he := congrArg (fun M : SymbolMatrix => M i i) hL
  simp [Matrix.mul_apply,h] at he

private theorem col_ne (ha : IsUnit A) (k : Fin 3) : ∃ i, A i k ≠ 0 := by
  obtain ⟨L,hL⟩ := ha.exists_left_inv
  by_contra! h
  have he := congrArg (fun M : SymbolMatrix => M k k) hL
  simp [Matrix.mul_apply,h] at he

private theorem get_perm (ha : IsUnit A)
    (hu : ∀ i i' k, A i k ≠ 0 → A i' k ≠ 0 → i = i') :
    ∃ e, AxisMap A e := by
  choose f hf using col_ne ha
  have hs : Function.Surjective f := by
    intro i
    obtain ⟨k,hk⟩ := row_ne ha i
    exact ⟨k,hu _ _ _ (hf k) hk⟩
  refine ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs,hs⟩,?_⟩
  intro i k
  change A i k ≠ 0 ↔ i = f k
  exact ⟨fun h => hu _ _ _ h (hf k),fun h => h.symm ▸ hf k⟩

-- Multiplying the congruence on the left by the inverse adjoint separates
-- both old and new rows. Two live entries in column k would force all
-- minors of the corresponding two rows of p to vanish.
private theorem row_perm (hp : SeparateRows p) (ha : IsUnit A) (hb : IsUnit B)
    (h : ∀ i j k l, (p (i,j) : ℂ) * (A i k * B j l) = C i k * D j l * (r (k,l) : ℂ)) :
    ∃ e, AxisMap A e := by
  apply get_perm ha
  intro i i' k hi hi'
  by_contra hn
  obtain ⟨j,j',hm⟩ := hp i i' hn
  obtain ⟨l,hl⟩ := row_ne hb j
  obtain ⟨l',hl'⟩ := row_ne hb j'
  have he : (p (i,j) : ℂ)*p (i',j') = (p (i,j') : ℂ)*p (i',j) := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hi hl) (mul_ne_zero hi' hl'))
    calc
      _ = ((p (i,j) : ℂ) * (A i k * B j l)) *
          ((p (i',j') : ℂ) * (A i' k * B j' l')) := by ring
      _ = ((p (i,j') : ℂ) * (A i k * B j' l')) *
          ((p (i',j) : ℂ) * (A i' k * B j l)) := by
        rw [h,h,h,h]
        ring
      _ = _ := by ring
  exact hm (by exact_mod_cast he)

theorem Axes.unique (hp : Axes p) (ha : IsUnit A) (hb : IsUnit B)
    (h : (A ⊗ₖ B)ᴴ * form p * (A ⊗ₖ B) = form r) :
    ∃ e f, AxisMap A e ∧ AxisMap B f := by
  obtain ⟨C,hC⟩ := ha.star.exists_left_inv
  obtain ⟨D,hD⟩ := hb.star.exists_left_inv
  rw [Matrix.star_eq_conjTranspose] at hC hD
  have he := congrArg (fun M => (C ⊗ₖ D) * M) h
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,hC,hD,Matrix.one_kronecker_one,Matrix.one_mul] at he
  have entry (i j k l) :
      (p (i,j) : ℂ) * (A i k * B j l) = C i k * D j l * (r (k,l) : ℂ) := by
    simpa only [form,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.kronecker_apply]
      using congrArg (fun M => M (i,j) (k,l)) he
  obtain ⟨e,h₁⟩ := row_perm hp.1 ha hb entry
  obtain ⟨f,h₂⟩ := row_perm (C := D) (D := C) (r := fun z => r (z.2,z.1)) hp.2 hb ha
    (fun i j k l => by simpa only [mul_comm] using entry j i l k)
  exact ⟨e,f,h₁,h₂⟩

variable {e f : Equiv.Perm (Fin 3)}

def factor (A : SymbolMatrix) (e : Equiv.Perm (Fin 3)) (i : Fin 3) : ℝ :=
  ‖A (e i) i‖^2

theorem AxisMap.factor_pos (h : AxisMap A e) (i : Fin 3) : 0 < factor A e i :=
  pow_pos (norm_pos_iff.mpr ((h _ _).mpr rfl)) _

private theorem prod_axis (ha : AxisMap A e) (hb : AxisMap B f) (z x : G) :
    (A ⊗ₖ B) z x ≠ 0 ↔ z = (e x.1,f x.2) := by
  rcases z with ⟨i,j⟩
  rcases x with ⟨k,l⟩
  rw [Matrix.kronecker_apply,mul_ne_zero_iff,ha,hb,Prod.mk.injEq]

theorem AxisMap.change_form (ha : AxisMap A e) (hb : AxisMap B f) (p : W) :
    (A ⊗ₖ B)ᴴ * form p * (A ⊗ₖ B) = form (change e f (factor A e) (factor B f) p) := by
  ext x y
  rw [Matrix.mul_apply,Finset.sum_eq_single (e y.1,f y.2)]
  · rw [form,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    by_cases h : x = y
    · subst x
      rcases y with ⟨k,l⟩
      simp only [form,Matrix.diagonal_apply_eq,change,rescale,factor,Matrix.kronecker_apply]
      rw [mul_right_comm,Complex.star_def,Complex.conj_mul',norm_mul]
      push_cast
      ring
    · have hz : (A ⊗ₖ B) (e y.1,f y.2) x = 0 := by
        by_contra hn
        have he := (prod_axis ha hb _ _).mp hn
        exact h (Prod.ext (e.injective (congrArg Prod.fst he).symm)
          (f.injective (congrArg Prod.snd he).symm))
      rw [hz,star_zero,zero_mul,zero_mul,form,Matrix.diagonal_apply_ne _ h]
  · intro z _ hz
    rw [not_ne_iff.mp (mt (prod_axis ha hb z y).mp hz),mul_zero]
  · simp

theorem form_injective : Function.Injective form := by
  intro p q h
  funext z
  simpa [form] using congrArg (fun M : Matrix G G ℂ => M z z) h

theorem Plan.transport (h : Plan p q) (hp : Axes p) (ha : IsUnit A) (hb : IsUnit B)
    (hd : (A ⊗ₖ B)ᴴ * form p * (A ⊗ₖ B) = form r) :
    ∃ t, (A ⊗ₖ B)ᴴ * form q * (A ⊗ₖ B) = form t ∧ Plan r t := by
  obtain ⟨e,f,he,hf⟩ := hp.unique ha hb hd
  have heq := form_injective (hd.symm.trans (he.change_form hf p))
  rw [heq]
  exact ⟨_,he.change_form hf q,h.congr e f he.factor_pos hf.factor_pos⟩

/-- A common basis change can be read off from just one party in any of
the three support cases of the regular classification. -/
theorem Plan.transport_regular (h : Plan p q) (hq : q ≠ 0)
    (hp : PermSix p ∨ Seven p ∨ mask p = 511) (ha : IsUnit A) (hb : IsUnit B)
    (hd : (A ⊗ₖ B)ᴴ * form p * (A ⊗ₖ B) = form r) :
    ∃ t, (A ⊗ₖ B)ᴴ * form q * (A ⊗ₖ B) = form t ∧ Plan r t := by
  apply h.transport _ ha hb hd
  rcases hp with hp|hp|hp
  · exact hp.axes
  · exact hp.axes
  · exact h.swap.full_axes hq hp

end E17.Grid
