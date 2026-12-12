module

public import LeanPlayground.E17.GridAxes

/-!
# Merging local effects in different product bases

Both children have scalar refinement plans in some product basis. A
regular support on the unchanged party allows the two bases to be
aligned. When all symbols survive the sum, the partner is again regular.
-/

@[expose] public noncomputable section
namespace E17.Grid
open Matrix
open scoped Kronecker

abbrev GridForm := Matrix G G ℂ

def congrForm (A B : SymbolMatrix) (X : GridForm) : GridForm :=
  (A ⊗ₖ B)ᴴ * X * (A ⊗ₖ B)

def Regular (p : W) : Prop := PermSix p ∨ Seven p ∨ mask p = 511

/-- Every row and column has a nonzero diagonal entry in every product basis. -/
def FullSymbols (X : GridForm) : Prop :=
  ∀ A B, IsUnit A → IsUnit B →
    (∀ i, ∃ j, congrForm A B X (i,j) (i,j) ≠ 0) ∧
    (∀ j, ∃ i, congrForm A B X (i,j) (i,j) ≠ 0)

/-- Only the first effect needs regular support. The partner may be a square. -/
def DiagonalPlan (X Y : GridForm) : Prop :=
  ∃ A B p q, IsUnit A ∧ IsUnit B ∧ congrForm A B X = form p ∧ congrForm A B Y = form q ∧
    Plan p q ∧ Regular p ∧ q ≠ 0

def RegularPair (X Y : GridForm) : Prop :=
  ∃ A B p q, IsUnit A ∧ IsUnit B ∧ congrForm A B X = form p ∧ congrForm A B Y = form q ∧
    Plan p q ∧ Regular p ∧ Regular q

variable {p q r : W} {X Y Z : GridForm} {A B C D : SymbolMatrix}

theorem Regular.rows (hp : Regular p) (i : Fin 3) : ∃ j, p (i,j) ≠ 0 := by
  rcases hp with hp|hp|hp
  · obtain ⟨e,he⟩ := hp
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨e j,(he i j).mpr hj.symm⟩
  · obtain ⟨x,y,_,_,he⟩ := hp
    have hz : ∀ a b : Fin 3, ∃ j : Fin 3, j ≠ a ∧ j ≠ b := by decide
    obtain ⟨j,hx,hy⟩ := hz x.2 y.2
    exact ⟨j,(he (i,j)).mpr ⟨fun h => hx (congrArg Prod.snd h),fun h => hy (congrArg Prod.snd h)⟩⟩
  · exact ⟨0,(all_entries p).mp hp _⟩

theorem Regular.ne_zero (hp : Regular p) : p ≠ 0 := by
  obtain ⟨j,hj⟩ := hp.rows 0
  exact fun h => hj (congrFun h _)

theorem Plan.regular (h : Plan p q) (hp : Regular p) (hq : ∀ i, ∃ j, q (i,j) ≠ 0) :
    Regular q := by
  rcases hp with hp|hp|hp
  · exact .inr (h.six_cases hp hq)
  · exact (h.seven_cases hp hq).imp_right Or.inl
  · obtain ⟨j,hj⟩ := hq 0
    exact .inl (h.swap.six_of_full (fun he => hj (congrFun he _)) hp)

theorem FullSymbols.rows (hx : FullSymbols X) (ha : IsUnit A) (hb : IsUnit B)
    (he : congrForm A B X = form p) (i : Fin 3) : ∃ j, p (i,j) ≠ 0 := by
  obtain ⟨j,hj⟩ := (hx A B ha hb).1 i
  exact ⟨j,by simpa [he,form] using hj⟩

theorem RegularPair.swap (h : RegularPair X Y) : RegularPair Y X := by
  obtain ⟨A,B,p,q,ha,hb,hx,hy,h,hp,hq⟩ := h
  exact ⟨A,B,q,p,ha,hb,hy,hx,h.swap,hq,hp⟩

theorem RegularPair.diagonalPlan (h : RegularPair X Y) : DiagonalPlan X Y := by
  obtain ⟨A,B,p,q,ha,hb,hx,hy,h,hp,hq⟩ := h
  exact ⟨A,B,p,q,ha,hb,hx,hy,h,hp,hq.ne_zero⟩

theorem DiagonalPlan.regularPair (h : DiagonalPlan X Y) (hy : FullSymbols Y) :
    RegularPair X Y := by
  obtain ⟨A,B,p,q,ha,hb,hx,hq,h,hp,_⟩ := h
  exact ⟨A,B,p,q,ha,hb,hx,hq,h,hp,h.regular hp (hy.rows ha hb hq)⟩

theorem congrForm_mul (A B C D : SymbolMatrix) (X : GridForm) :
    congrForm C D (congrForm A B X) = congrForm (A*C) (B*D) X := by
  simp only [congrForm,Matrix.mul_kronecker_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem congrForm_add (A B : SymbolMatrix) (X Y : GridForm) :
    congrForm A B (X+Y) = congrForm A B X + congrForm A B Y := by
  simp only [congrForm,Matrix.mul_add,Matrix.add_mul]

theorem form_add (p q : W) : form (p+q) = form p + form q := by
  simp [form,Matrix.diagonal_add]

private theorem connect (ha : IsUnit A) (hc : IsUnit C) :
    ∃ L, IsUnit L ∧ A * L = C := by
  refine ⟨↑ha.unit⁻¹ * C,ha.unit⁻¹.isUnit.mul hc,?_⟩
  rw [← Matrix.mul_assoc,show A * ↑ha.unit⁻¹ = 1 from ha.unit.mul_inv,Matrix.one_mul]

/-- Move a plan into any basis diagonalizing the first effect. -/
theorem DiagonalPlan.align (h : DiagonalPlan X Y) (hc : IsUnit C) (hd : IsUnit D)
    (he : congrForm C D X = form r) : ∃ t, congrForm C D Y = form t ∧ Plan r t := by
  obtain ⟨A,B,p,q,ha,hb,hx,hy,h,hp,hq⟩ := h
  obtain ⟨L,hl,rfl⟩ := connect ha hc
  obtain ⟨M,hm,rfl⟩ := connect hb hd
  rw [← congrForm_mul,hx] at he
  rw [← congrForm_mul,hy]
  exact h.transport_regular hq hp hl hm he

theorem DiagonalPlan.merge (h : DiagonalPlan X Y) (g : DiagonalPlan X Z) :
    DiagonalPlan X (Y+Z) := by
  obtain ⟨A,B,p,q,ha,hb,hx,hy,h,hp,hq⟩ := h
  obtain ⟨r,hz,hr⟩ := g.align ha hb hx
  refine ⟨A,B,p,q+r,ha,hb,hx,?_,h.right hr,hp,?_⟩
  · rw [congrForm_add,hy,hz,form_add]
  · intro he
    apply hq
    exact le_antisymm ((le_add_of_nonneg_right hr.nonneg.2).trans_eq he) h.nonneg.2

/-- When the sum fills both coordinates, the second party also acquires
a regular support in the same product basis. -/
theorem DiagonalPlan.fuse (h : DiagonalPlan X Y) (g : DiagonalPlan X Z)
    (hyz : FullSymbols (Y+Z)) : RegularPair X (Y+Z) :=
  (h.merge g).regularPair hyz

/-- A child whose partner already has regular support needs no additional
fullness hypothesis at the parent. -/
theorem RegularPair.fuse (h : RegularPair X Y) (g : DiagonalPlan X Z) :
    RegularPair X (Y+Z) := by
  obtain ⟨A,B,p,q,ha,hb,hx,hy,h,hp,hq⟩ := h
  obtain ⟨r,hz,hr⟩ := g.align ha hb hx
  refine ⟨A,B,p,q+r,ha,hb,hx,?_,h.right hr,hp,(h.right hr).regular hp ?_⟩
  · rw [congrForm_add,hy,hz,form_add]
  intro i
  obtain ⟨j,hj⟩ := hq.rows i
  exact ⟨j,(add_pos_of_pos_of_nonneg (lt_of_le_of_ne (h.nonneg.2 _) hj.symm)
    (hr.nonneg.2 (i,j))).ne'⟩

theorem RegularPair.add_right (h : RegularPair X Y) (g : RegularPair X Z) :
    RegularPair X (Y+Z) := h.fuse g.diagonalPlan

theorem RegularPair.add_left (h : RegularPair X Z) (g : RegularPair Y Z) :
    RegularPair (X+Y) Z := (h.swap.add_right g.swap).swap

private theorem full_of_unit (ha : IsUnit A) (hb : IsUnit B) (hx : IsUnit X)
    (he : congrForm A B X = form p) : mask p = 511 := by
  have ht : IsUnit (A ⊗ₖ B) := by
    obtain ⟨L,hl⟩ := ha.exists_right_inv
    obtain ⟨M,hm⟩ := hb.exists_right_inv
    apply isUnit_iff_exists_inv.mpr
    exact ⟨L ⊗ₖ M,by rw [← Matrix.mul_kronecker_mul,hl,hm,Matrix.one_kronecker_one]⟩
  have hf : IsUnit (form p) := by
    rw [← he]
    exact (ht.star.mul hx).mul ht
  obtain ⟨K,hk⟩ := hf.exists_right_inv
  apply (all_entries p).mpr
  intro z hz
  have hd := congrArg (fun M : GridForm => M z z) hk
  simp [form,Matrix.diagonal_mul,hz] at hd

/-- In particular the two identity effects cannot have a regular
diagonal plan, in any product basis. -/
theorem DiagonalPlan.not_both_units (h : DiagonalPlan X Y) (hx : IsUnit X) (hy : IsUnit Y) :
    False := by
  obtain ⟨A,B,p,q,ha,hb,he,hf,h,_,_⟩ := h
  have hp := full_of_unit ha hb hx he
  have hq := full_of_unit ha hb hy hf
  have hn := (all_entries p).mp hp
  obtain ⟨e,hh⟩ := h.six_of_full (fun hz => hn (0,0) (congrFun hz _)) hq
  exact (hh 0 0).mp (hn _) rfl

theorem no_regular_root : ¬ RegularPair 1 1 :=
  fun h => h.diagonalPlan.not_both_units isUnit_one isUnit_one

end E17.Grid
