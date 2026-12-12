module

public import LeanPlayground.E17.GridLink

/-!
# From paired labels to a refinement plan

For fixed distinct labels on the first side, the relation on the second
side is a partial matching. Split off one matched pair at a time, leaving
only labels with no active edge at the final null leaf.
-/
@[expose] public noncomputable section
namespace E17.Grid

variable {x x' y y' u v : G} {p q : W}

private theorem distinct (hx : x ≠ x') (h : Linked x x' y y') : y ≠ y' := by
  unfold Linked Edge at h
  grind [Prod.ext_iff]

private theorem separate (hx : x ≠ x') (h : Linked x x' y y') (g : Linked x x' u v) :
    (u ≠ y ∧ u ≠ y') ↔ (v ≠ y ∧ v ≠ y') := by
  unfold Linked Edge at h g
  grind [Prod.ext_iff]

private def supportOf (q : W) := Finset.univ.filter fun z => q z ≠ 0

private theorem build (hp : 0 ≤ p) (n : ℕ) (hn : (supportOf q).card = n)
    (hq : 0 ≤ q) (hm : Matched p q) : Plan p q := by
  induction n using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    obtain ⟨x,x',hx,hp',h₁,h₂⟩ := hm
    have hs : p x ≠ 0 := (hp' x).mpr (.inl rfl)
    have ht : p x' ≠ 0 := (hp' x').mpr (.inr rfl)
    by_cases he : ∃ y, q y ≠ 0 ∧ Edge x y
    · obtain ⟨y,hy,he⟩ := he
      obtain ⟨y',hl,heq⟩ := h₁ y hy he
      have hy' : q y' ≠ 0 := fun h => mul_ne_zero hs hy (by rw [heq,h,mul_zero])
      let r : W := fun z => if z = y ∨ z = y' then q z else 0
      let t : W := fun z => if z = y ∨ z = y' then 0 else q z
      have hsum : q = r + t := by
        funext z
        simp only [r,t,Pi.add_apply]
        split <;> simp
      have hr : 0 ≤ r := fun z => ite_nonneg (hq z) le_rfl
      have htn : 0 ≤ t := fun z => ite_nonneg le_rfl (hq z)
      have hb : Pair p r := by
        refine ⟨x,x',y,y',hx,distinct hx hl,hp',?_,he.1,he.2,hl.2.1,hl.2.2,?_⟩
        · intro z
          by_cases hz : z = y ∨ z = y'
          · rcases hz with rfl|rfl <;> simp [r, hy, hy']
          · simp [r,hz]
        · simpa [r] using heq
      have hm' : Matched p t := by
        have ha (z : G) : t z ≠ 0 → (z ≠ y ∧ z ≠ y') ∧ q z ≠ 0 := by
          simp only [t,ne_eq]
          split <;> grind
        have ho (z : G) (hz : z ≠ y ∧ z ≠ y') : t z = q z := by simp [t,hz.1,hz.2]
        refine ⟨x,x',hx,hp',?_,?_⟩
        · intro u hu hxu
          obtain ⟨hnu,hqu⟩ := ha u hu
          obtain ⟨v,hv,hv'⟩ := h₁ u hqu hxu
          exact ⟨v,hv,by rw [ho _ hnu, ho _ ((separate hx hl hv).mp hnu), hv']⟩
        · intro v hv hxv
          obtain ⟨hnv,hqv⟩ := ha v hv
          obtain ⟨u,hu,hu'⟩ := h₂ v hqv hxv
          exact ⟨u,hu,by rw [ho _ hnv, ho _ ((separate hx hl hu).mpr hnv), hu']⟩
      have hlt : (supportOf t).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        constructor
        · simp [Finset.subset_iff, supportOf, t]
        · intro hsub
          have hy0 := hsub (show y ∈ supportOf q by simp [supportOf,hy])
          simp [supportOf,t] at hy0
      rw [hsum]
      exact .right (.leaf hp hr (.inr hb)) (ih _ hlt rfl htn hm')
    · apply Plan.leaf hp hq
      left
      intro z w hz hw
      by_contra hn'
      have hzw : Edge z w := ⟨fun h => hn' (.inl h),fun h => hn' (.inr h)⟩
      rcases (hp' z).mp hz with rfl|rfl
      · exact he ⟨w,hw,hzw⟩
      · obtain ⟨y,hy,heq⟩ := h₂ w hw hzw
        exact he ⟨y,fun h => mul_ne_zero ht hw (by rw [← heq,h,mul_zero]),hy.1⟩

theorem Matched.plan (h : Matched p q) (hp : 0 ≤ p) (hq : 0 ≤ q) : Plan p q :=
  build hp _ rfl hq h

end E17.Grid
