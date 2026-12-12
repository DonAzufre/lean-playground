module

public import LeanPlayground.E17.GridBalance
public import LeanPlayground.E17.GridCases
public import LeanPlayground.E17.GridSix
public import LeanPlayground.E17.GridSupport

/-!
# Partners of six- and seven-word supports

A seven-word support omits two sites in distinct rows and columns.
If its partner occupies every row, its holes are the other two corners
of the rectangle, possibly completed to a missing permutation. A six-word
support missing a permutation can only face seven or nine words under
the same condition.
-/
@[expose] public noncomputable section
namespace E17.Grid
variable {p q : W}

def PermSix (p : W) : Prop :=
  ∃ e : Equiv.Perm (Fin 3), ∀ i j, p (i,e j) ≠ 0 ↔ i ≠ j

def Seven (p : W) : Prop :=
  ∃ x y : G, x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ ∀ z, p z ≠ 0 ↔ z ≠ x ∧ z ≠ y

private def holes (x y : G) : ℕ := 511 ^^^ ((2 ^ idx x) ||| (2 ^ idx y))

private theorem holes_test : ∀ x y z : G,
    (holes x y).testBit (idx z) = true ↔ z ≠ x ∧ z ≠ y := by
  decide +kernel

private theorem holes_mask {x y : G} (h : ∀ z, p z ≠ 0 ↔ z ≠ x ∧ z ≠ y) :
    mask p = holes x y := by
  refine mask_ext ((show ∀ x y : G, holes x y < 512 by decide) x y) fun z => ?_
  rw [h]
  exact holes_test x y z

-- Inspect just the listed partners of a nonempty mask.
private theorem listed {a b : ℕ} (ha : a ≠ 0) (h : ok a b) : b ∈ Table.row a := by
  rw [← bitmap_mem, show bitmap (Table.row a) = bits a by rw [bits, ite_eq_right ha]]
  exact h.2.2

private theorem seven_bits : ∀ x y : G, x.1 ≠ y.1 → x.2 ≠ y.2 →
    ∀ m ∈ Table.row (holes x y),
    (∀ i : Fin 3, ∃ j : Fin 3, m.testBit (idx (i,j)) = true) →
    m.testBit (idx (x.1,y.2)) = false ∧ m.testBit (idx (y.1,x.2)) = false ∧
      (m = holes (x.1,y.2) (y.1,x.2) ∨ ok m 511) := by
  decide +kernel

private theorem rows_bits (hq : ∀ i, ∃ j, q (i,j) ≠ 0) :
    ∀ i, ∃ j, (mask q).testBit (idx (i,j)) = true :=
  fun i => (hq i).imp fun _ hj => (hit _).mpr hj

theorem Plan.seven_corners (h : Plan p q) {x y : G} (hr : x.1 ≠ y.1) (hc : x.2 ≠ y.2)
    (hm : ∀ z, p z ≠ 0 ↔ z ≠ x ∧ z ≠ y) (hq : ∀ i, ∃ j, q (i,j) ≠ 0) :
    q (x.1,y.2) = 0 ∧ q (y.1,x.2) = 0 ∧
      (PermSix q ∨ ∀ z, q z ≠ 0 ↔ z ≠ (x.1,y.2) ∧ z ≠ (y.1,x.2)) := by
  have hs := h.support
  rw [holes_mask hm] at hs
  have hn := (show ∀ x y : G, holes x y ≠ 0 by decide) x y
  obtain ⟨hx,hy,ho⟩ := seven_bits x y hr hc (mask q) (listed hn hs) (rows_bits hq)
  have zx : q (x.1,y.2) = 0 := by
    by_contra hn
    exact Bool.false_ne_true (hx.symm.trans ((hit _).mpr hn))
  have zy : q (y.1,x.2) = 0 := by
    by_contra hn
    exact Bool.false_ne_true (hy.symm.trans ((hit _).mpr hn))
  refine ⟨zx,zy,?_⟩
  rcases ho with he|ho
  · right
    intro z
    rw [← hit, he, holes_test]
  left
  rcases full_cases ho with hz|hf|hsix|⟨z,hz⟩
  · obtain ⟨j,hj⟩ := hq 0
    exact (hj (congrFun ((mask_eq_zero q).mp hz) (0,j))).elim
  · exfalso
    have hn : q (x.1,y.2) ≠ 0 := by
      rw [← hit,hf,← mask_one,hit]
      exact one_ne_zero
    exact hn zx
  · exact hsix
  · have ex : (x.1,y.2) = z := Classical.byContradiction fun hn => ((hz _).mpr hn) zx
    have ey : (y.1,x.2) = z := Classical.byContradiction fun hn => ((hz _).mpr hn) zy
    exact (hr (Prod.mk.inj (ex.trans ey.symm)).1).elim

theorem Plan.seven_cases (h : Plan p q) (hp : Seven p) (hq : ∀ i, ∃ j, q (i,j) ≠ 0) :
    PermSix q ∨ Seven q := by
  obtain ⟨x,y,hr,hc,hm⟩ := hp
  exact (h.seven_corners hr hc hm hq).2.2.imp_right fun hz =>
    ⟨(x.1,y.2),(y.1,x.2),hr,hc.symm,hz⟩

private theorem six_bits : ∀ m ∈ Table.row 238,
    (∀ i : Fin 3, ∃ j : Fin 3, m.testBit (idx (i,j)) = true) →
    (∃ x y : G, x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ m = holes x y) ∨ m = 511 := by
  decide +kernel

theorem Plan.six_cases (h : Plan p q) (hp : PermSix p) (hq : ∀ i, ∃ j, q (i,j) ≠ 0) :
    Seven q ∨ mask q = 511 := by
  obtain ⟨e,he⟩ := hp
  let q' : W := fun z => q (z.1,e z.2)
  have hs : ok 238 (mask q') := by
    rw [← Six.mask_eq (p := fun z => p (z.1,e z.2)) he]
    exact (h.reindex (Equiv.refl _) e).support
  have hq' : ∀ i, ∃ j, q' (i,j) ≠ 0 := by
    intro i
    obtain ⟨j,hj⟩ := hq i
    exact ⟨e.symm j,by simpa only [q', Equiv.apply_symm_apply]⟩
  rcases six_bits (mask q') (listed (by decide) hs) (rows_bits hq') with ⟨x,y,hr,hc,hz⟩|hf
  · left
    refine ⟨(x.1,e x.2),(y.1,e y.2),hr,e.injective.ne hc,?_⟩
    rintro ⟨i,j⟩
    have hh := (hit (p := q') (i,e.symm j)).symm
    rw [hz, holes_test] at hh
    rcases x with ⟨s,t⟩
    rcases y with ⟨u,v⟩
    simpa only [q', Equiv.apply_symm_apply, ne_eq, Prod.mk.injEq, Equiv.symm_apply_eq] using hh
  · right
    refine mask_ext (by decide) ?_
    rintro ⟨i,j⟩
    have hh : q' (i,e.symm j) ≠ 0 := by
      rw [← hit,hf,← mask_one,hit]
      exact one_ne_zero
    rw [← mask_one,hit]
    exact iff_of_true one_ne_zero (by simpa only [q', Equiv.apply_symm_apply] using hh)

end E17.Grid
