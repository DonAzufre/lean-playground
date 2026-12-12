module

public import LeanPlayground.E17.GridBalance
public import LeanPlayground.E17.GridMatchPlan

/-!
# Orientation balance is sufficient against a two-by-two square

The square is taken to be the first two rows and columns. The remaining
two strips each match two labels, and inside the square the four
opposite-label masses can be split into pairs of equal weights.
-/
@[expose] public noncomputable section
namespace E17.Grid
variable {p q : W}

/-- On every rectangle, no orientation outweighs the other three together. -/
def Balanced (p q : W) : Prop :=
  ∀ i j a b : Fin 3, i ≠ j → a ≠ b →
    p (i,a)*q (j,b) ≤ p (j,b)*q (i,a) + p (i,b)*q (j,a) + p (j,a)*q (i,b)

/-- The upper left square is exactly the support. -/
def Square (q : W) : Prop := ∀ z, q z ≠ 0 ↔ z.1 ≠ 2 ∧ z.2 ≠ 2

-- Realize the masses as weighted degrees of a complete graph on four vertices.
-- The difference between opposite edge weights is fixed. First choose the
-- minimum weights for ac/bd and ad/bc, then absorb the remainder in ab and cd.
private theorem split_four {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : a ≤ d + b + c) (h₂ : b ≤ c + a + d)
    (h₃ : c ≤ b + d + a) (h₄ : d ≤ a + c + b) :
    ∃ x y z u v w : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
      a = x + y + z ∧ b = x + u + v ∧ c = y + u + w ∧ d = z + v + w := by
  let s := (a+b+c+d)/2
  let y := max (a+c-s) 0
  let z := max (a+d-s) 0
  let u := max (b+c-s) 0
  let v := max (b+d-s) 0
  have ey : y - v = a+c-s := by
    unfold y v s
    rw [max_def, max_def]
    split_ifs <;> linarith
  have ez : z - u = a+d-s := by
    unfold z u s
    rw [max_def, max_def]
    split_ifs <;> linarith
  refine ⟨a-y-z,y,z,u,v,c-y-u,?_,le_max_right _ _,le_max_right _ _,le_max_right _ _,
    le_max_right _ _,?_,?_,?_,?_,?_⟩
  · unfold y z s
    rw [max_def, max_def]
    split_ifs <;> linarith
  · unfold y u s
    rw [max_def, max_def]
    split_ifs <;> linarith
  all_goals dsimp [s] at ey ez; linarith only [ey,ez]

private def two (x x' : G) (a b : ℝ) : W :=
  fun z => if z = x then a else if z = x' then b else 0

private theorem two_plan {x x' : G} {a b : ℝ} (h : x ≠ x') (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : a = 0 ↔ b = 0)
    (h₁ : ∀ y, q y ≠ 0 → Edge x y → ∃ y', Linked x x' y y' ∧ a*q y = b*q y')
    (h₂ : ∀ y', q y' ≠ 0 → Edge x' y' → ∃ y, Linked x x' y y' ∧ a*q y = b*q y') :
    Plan (two x x' a b) q := by
  have hp : 0 ≤ two x x' a b := by
    intro z
    simp only [two,Pi.zero_apply]
    split_ifs <;> first | assumption | exact le_rfl
  by_cases hn : a = 0
  · apply Plan.leaf hp hq
    left
    intro z _ he
    simp [two,hn,hz.mp hn] at he
  apply Matched.plan _ hp hq
  refine ⟨x,x',h,?_,?_,?_⟩
  · intro z
    have hn' := mt hz.mpr hn
    unfold two
    split_ifs <;> grind
  · simpa [two,h.symm] using h₁
  · simpa [two,h.symm] using h₂

private def opp (z : G) : G := (1-z.1,1-z.2)

private theorem corner_uniq {x y : G} (hx : x.1 ≠ 2 ∧ x.2 ≠ 2)
    (hy : y.1 ≠ 2 ∧ y.2 ≠ 2) (h : Edge x y) : y = opp x := by
  revert h hy hx y x
  unfold Edge
  decide +kernel

private theorem corner_link {x x' : G} (hx : x.1 ≠ 2 ∧ x.2 ≠ 2)
    (hx' : x'.1 ≠ 2 ∧ x'.2 ≠ 2) : Linked x x' (opp x) (opp x') := by
  have edge : ∀ a : Fin 3, a ≠ 2 → a ≠ 1-a := by decide
  have link : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 →
      (a=b ∧ 1-a=1-b) ∨ (a=1-b ∧ 1-a=b) := by decide
  exact ⟨⟨edge _ hx.1,edge _ hx.2⟩,link _ _ hx.1 hx'.1,link _ _ hx.2 hx'.2⟩

private def part (q : W) (x x' : G) (t : ℝ) : W :=
  two x x' (t/q (opp x)) (t/q (opp x'))

private theorem part_plan {x x' : G} {t : ℝ} (hq : 0 ≤ q) (hs : Square q)
    (h : x ≠ x') (hx : x.1 ≠ 2 ∧ x.2 ≠ 2) (hx' : x'.1 ≠ 2 ∧ x'.2 ≠ 2)
    (ht : 0 ≤ t) : Plan (part q x x' t) q := by
  have hh (z : G) (hz : z.1 ≠ 2 ∧ z.2 ≠ 2) : q (opp z) ≠ 0 := by
    apply (hs _).mpr
    revert hz z
    decide +kernel
  have e : t/q (opp x)*q (opp x) = t/q (opp x')*q (opp x') := by
    rw [div_mul_cancel₀ _ (hh x hx), div_mul_cancel₀ _ (hh x' hx')]
  apply two_plan h hq (div_nonneg ht (hq _)) (div_nonneg ht (hq _))
  · simp [div_eq_zero_iff,hh x hx,hh x' hx']
  · intro y hy he
    rw [corner_uniq hx ((hs y).mp hy) he]
    exact ⟨_,corner_link hx hx',e⟩
  · intro y hy he
    rw [corner_uniq hx' ((hs y).mp hy) he]
    exact ⟨_,corner_link hx hx',e⟩

private def corner (p : W) : W := fun z => if z.1 ≠ 2 ∧ z.2 ≠ 2 then p z else 0

private theorem parts_sum {x y z u v w : ℝ} (hs : Square q)
    (ha : p (0,0)*q (1,1) = x+y+z) (hb : p (0,1)*q (1,0) = x+u+v)
    (hc : p (1,0)*q (0,1) = y+u+w) (hd : p (1,1)*q (0,0) = z+v+w) :
    corner p = part q (0,0) (0,1) x + part q (0,0) (1,0) y + part q (0,0) (1,1) z +
      part q (0,1) (1,0) u + part q (0,1) (1,1) v + part q (1,0) (1,1) w := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [corner,part,two,opp,← add_div] <;>
    apply (eq_div_iff ((hs _).mpr (by decide))).mpr <;> assumption

private theorem corner_plan (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : Square q)
    (h₁ : p (0,0)*q (1,1) ≤ p (1,1)*q (0,0) + p (0,1)*q (1,0) + p (1,0)*q (0,1))
    (h₂ : p (0,1)*q (1,0) ≤ p (1,0)*q (0,1) + p (0,0)*q (1,1) + p (1,1)*q (0,0))
    (h₃ : p (1,0)*q (0,1) ≤ p (0,1)*q (1,0) + p (1,1)*q (0,0) + p (0,0)*q (1,1))
    (h₄ : p (1,1)*q (0,0) ≤ p (0,0)*q (1,1) + p (1,0)*q (0,1) + p (0,1)*q (1,0)) :
    Plan (corner p) q := by
  obtain ⟨x,y,z,u,v,w,hx,hy,hz,hu,hv,hw,ha,hb,hc,hd⟩ := split_four
    (mul_nonneg (hp _) (hq _)) (mul_nonneg (hp _) (hq _))
    (mul_nonneg (hp _) (hq _)) (mul_nonneg (hp _) (hq _)) h₁ h₂ h₃ h₄
  rw [parts_sum hs ha hb hc hd]
  refine .left (.left (.left (.left (.left ?_ ?_) ?_) ?_) ?_) ?_
  all_goals apply part_plan hq hs <;> first | assumption | decide

/-- Each opposite pair in the square has at most half the total mass. -/
def HalfMass (p q : W) : Prop :=
  let a := p (0,0)*q (1,1)
  let b := p (0,1)*q (1,0)
  let c := p (1,0)*q (0,1)
  let d := p (1,1)*q (0,0)
  2*a ≤ a+b+c+d ∧ 2*b ≤ a+b+c+d ∧ 2*c ≤ a+b+c+d ∧ 2*d ≤ a+b+c+d

theorem Square.plan (hs : Square q) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs' : ∀ z, p z ≠ 0 → z.1 ≠ 2 ∧ z.2 ≠ 2) (h : HalfMass p q) : Plan p q := by
  have he : corner p = p := by
    funext z
    unfold corner
    split <;> grind
  rw [← he]
  obtain ⟨ha,hb,hc,hd⟩ := h
  apply corner_plan hp hq hs <;> linarith only [ha,hb,hc,hd]

private theorem Square.outside (hs : Square q) (i j : Fin 3) (h : i = 2 ∨ j = 2) :
    q (i,j) = 0 := by
  by_contra hz
  exact h.elim ((hs _).mp hz).1 ((hs _).mp hz).2

private theorem strip_eq (h : Balanced p q) (hs : Square q)
    {i : Fin 3} (hi : i ≠ 2) : p (2,0)*q (i,1) = p (2,1)*q (i,0) := by
  have h₁ := h 2 i 0 1 hi.symm (by decide)
  have h₂ := h 2 i 1 0 hi.symm (by decide)
  simp only [hs.outside 2 0 (.inl rfl),hs.outside 2 1 (.inl rfl),
    mul_zero, zero_add, add_zero] at h₁ h₂
  exact h₁.antisymm h₂

private theorem strip_plan (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : Square q)
    (h : Balanced p q) :
    Plan (two (2,0) (2,1) (p (2,0)) (p (2,1))) q := by
  apply two_plan (by decide) hq (hp _) (hp _)
  · have he := strip_eq h hs (i := 0) (by decide)
    have h₁ := (hs (0,0)).mpr (by decide)
    have h₂ := (hs (0,1)).mpr (by decide)
    simpa [mul_eq_zero,h₁,h₂] using (congrArg (· = 0) he).to_iff
  · rintro ⟨i,j⟩ hy he
    obtain ⟨hi,hj⟩ := (hs _).mp hy
    have hj' : (0 : Fin 3) ≠ j := he.2
    change j ≠ 2 at hj
    have : j = 1 := by omega
    subst j
    exact ⟨(i,0),⟨he,.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩,strip_eq h hs hi⟩
  · rintro ⟨i,j⟩ hy he
    obtain ⟨hi,hj⟩ := (hs _).mp hy
    have hj' : (1 : Fin 3) ≠ j := he.2
    change j ≠ 2 at hj
    have : j = 0 := by omega
    subst j
    have h₁ : Edge (2,0) (i,1) := ⟨hi.symm,show (0 : Fin 3) ≠ 1 by decide⟩
    exact ⟨(i,1),⟨h₁,.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩,strip_eq h hs hi⟩

private theorem corner_zero (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : Square q)
    (h : Balanced p q) : p (2,2) = 0 := by
  have he := h 2 0 2 0 (by decide) (by decide)
  simp only [hs.outside 2 2 (.inl rfl),hs.outside 2 0 (.inl rfl),
    hs.outside 0 2 (.inr rfl),mul_zero,add_zero] at he
  exact (mul_eq_zero.mp (he.antisymm (mul_nonneg (hp _) (hq _)))).resolve_right
    ((hs _).mpr (by decide))

theorem Balanced.transpose (h : Balanced p q) :
    Balanced (fun z => p (z.2,z.1)) (fun z => q (z.2,z.1)) := by
  intro i j a b hi ha
  dsimp only
  rw [add_right_comm]
  exact h a b i j ha hi

/-- Against a square, orientation balance captures all constraints, even
when the first party also has weight outside the square. -/
theorem Square.plan_iff (hs : Square q) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Plan p q ↔ Balanced p q := by
  refine ⟨Plan.balance,fun h => ?_⟩
  have hc := corner_plan hp hq hs (h 0 1 0 1 (by decide) (by decide))
    (h 0 1 1 0 (by decide) (by decide)) (h 1 0 0 1 (by decide) (by decide))
    (h 1 0 1 0 (by decide) (by decide))
  have hr := strip_plan hp hq hs h
  have ht := (strip_plan (fun z => hp (z.2,z.1)) (fun z => hq (z.2,z.1))
    (fun z => (hs (z.2,z.1)).trans and_comm) h.transpose).transpose
  have hz := corner_zero hp hq hs h
  convert (hc.left hr).left ht using 1
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [corner,two,hz]

/-- Move the missing row and column to index two. -/
theorem plan_iff_of_square (hp : 0 ≤ p) (hq : 0 ≤ q) {i j : Fin 3}
    (hs : ∀ z, q z ≠ 0 ↔ z.1 ≠ i ∧ z.2 ≠ j) : Plan p q ↔ Balanced p q := by
  refine ⟨Plan.balance,fun h => ?_⟩
  let e := Equiv.swap (2 : Fin 3) i
  let f := Equiv.swap (2 : Fin 3) j
  let t := e.prodCongr f
  have ht : Square (q ∘ t) := by
    rintro ⟨a,b⟩
    change q (e a,f b) ≠ 0 ↔ a ≠ 2 ∧ b ≠ 2
    rw [hs]
    have he : i = e 2 := (Equiv.swap_apply_left _ _).symm
    have hf : j = f 2 := (Equiv.swap_apply_left _ _).symm
    simp only [he,hf,ne_eq,Equiv.apply_eq_iff_eq]
  have hh : Balanced (p ∘ t) (q ∘ t) := fun _ _ _ _ h₁ h₂ =>
    h _ _ _ _ (e.injective.ne h₁) (f.injective.ne h₂)
  have he := (ht.plan_iff (fun z => hp (t z)) (fun z => hq (t z))).mpr hh
  simpa [Function.comp_def,t] using he.reindex e.symm f.symm

end E17.Grid
