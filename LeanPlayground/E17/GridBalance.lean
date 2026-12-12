module

public import LeanPlayground.E17.GridBase

/-!
# Orientation balance and symmetries of a local refinement tree

Each nonzero orientation at a perfect leaf has a distinct partner of the
same weight. The resulting inequality on each pair of hidden edges is
additive in either parent's weights. If just two orientations remain,
they have equal weights at every node.
-/
@[expose] public noncomputable section
namespace E17.Grid
variable {p q : W}

theorem Plan.swap (h : Plan p q) : Plan q p := by
  induction h with
  | @leaf p q hp hq h =>
    refine Plan.leaf hq hp ?_
    rcases h with h|⟨x,x',y,y',hx,hy,hp',hq',h₁,h₂,h₃,h₄,he⟩
    · exact .inl fun x y hx hy => (h y x hy hx).imp Eq.symm Eq.symm
    · refine .inr ⟨y,y',x,x',hy,hx,hq',hp',h₁.symm,h₂.symm,?_,?_,?_⟩
      · exact h₃.imp And.symm And.symm
      · exact h₄.imp And.symm And.symm
      · rwa [mul_comm, mul_comm (q y')]
  | left _ _ ih ig => exact .right ih ig
  | right _ _ ih ig => exact .left ih ig

theorem Plan.transpose (h : Plan p q) :
    Plan (fun z => p (z.2,z.1)) (fun z => q (z.2,z.1)) := by
  induction h with
  | @leaf p q hp hq h =>
    refine Plan.leaf (fun z => hp (z.2,z.1)) (fun z => hq (z.2,z.1)) ?_
    rcases h with h|⟨x,x',y,y',hx,hy,hp',hq',h₁,h₂,h₃,h₄,he⟩
    · exact .inl fun x y hx hy => (h (x.2,x.1) (y.2,y.1) hx hy).symm
    · refine .inr ⟨x.swap,x'.swap,y.swap,y'.swap,Prod.swap_injective.ne hx,
        Prod.swap_injective.ne hy,?_,?_,h₂,h₁,h₄,h₃,he⟩
      · intro z
        exact (hp' z.swap).trans (or_congr Prod.swap_eq_iff_eq_swap Prod.swap_eq_iff_eq_swap)
      · intro z
        exact (hq' z.swap).trans (or_congr Prod.swap_eq_iff_eq_swap Prod.swap_eq_iff_eq_swap)
  | left _ _ ih ig => exact .left ih ig
  | right _ _ ih ig => exact .right ih ig

theorem Plan.reindex (h : Plan p q) (e f : Equiv.Perm (Fin 3)) :
    Plan (fun z => p (e z.1, f z.2)) (fun z => q (e z.1, f z.2)) := by
  induction h with
  | @leaf p q hp hq h =>
    let E := e.prodCongr f
    refine Plan.leaf (fun z => hp (E z)) (fun z => hq (E z)) ?_
    rcases h with h|⟨x,x',y,y',hx,hy,hp',hq',h₁,h₂,h₃,h₄,he⟩
    · exact .inl fun x y hx hy => (h (E x) (E y) hx hy).imp (fun he => e.injective he) (fun hf => f.injective hf)
    · refine .inr ⟨E.symm x,E.symm x',E.symm y,E.symm y',E.symm.injective.ne hx,
        E.symm.injective.ne hy,?_,?_,e.symm.injective.ne h₁,f.symm.injective.ne h₂,?_,?_,?_⟩
      · exact fun z => (hp' (E z)).trans (or_congr E.eq_symm_apply.symm
          E.eq_symm_apply.symm)
      · exact fun z => (hq' (E z)).trans (or_congr E.eq_symm_apply.symm
          E.eq_symm_apply.symm)
      · exact h₃.imp (And.imp (congrArg e.symm) (congrArg e.symm))
          (And.imp (congrArg e.symm) (congrArg e.symm))
      · exact h₄.imp (And.imp (congrArg f.symm) (congrArg f.symm))
          (And.imp (congrArg f.symm) (congrArg f.symm))
      · change p (E (E.symm x)) * q (E (E.symm y)) = p (E (E.symm x')) * q (E (E.symm y'))
        simpa only [Equiv.apply_symm_apply] using he
  | left _ _ ih ig => exact .left ih ig
  | right _ _ ih ig => exact .right ih ig

private theorem partner (i j a b : Fin 3) (hi : i ≠ j) (ha : a ≠ b)
    (h : Null p q ∨ Pair p q) (h₁ : p (i,a) ≠ 0) (h₂ : q (j,b) ≠ 0) :
    p (i,a) * q (j,b) = p (j,b) * q (i,a) ∨
    p (i,a) * q (j,b) = p (i,b) * q (j,a) ∨
    p (i,a) * q (j,b) = p (j,a) * q (i,b) := by
  rcases h with h|⟨⟨s,t⟩,⟨s',t'⟩,⟨u,v⟩,⟨u',v'⟩,hx,hy,hp,hq,h₃,h₄,h₅,h₆,he⟩
  · exact False.elim ((h (i,a) (j,b) h₁ h₂).elim hi ha)
  have h₇ := (hp _).mp h₁
  have h₈ := (hq _).mp h₂
  simp only [Prod.mk.injEq] at hx hy h₃ h₄ h₅ h₆ h₇ h₈
  grind

theorem Plan.balance (h : Plan p q) (i j a b : Fin 3) (hi : i ≠ j) (ha : a ≠ b) :
    p (i,a)*q (j,b) ≤ p (j,b)*q (i,a) + p (i,b)*q (j,a) + p (j,a)*q (i,b) := by
  induction h with
  | @leaf p q hp hq h =>
    have h₁ := mul_nonneg (hp (j,b)) (hq (i,a))
    have h₂ := mul_nonneg (hp (i,b)) (hq (j,a))
    have h₃ := mul_nonneg (hp (j,a)) (hq (i,b))
    by_cases hz : p (i,a) * q (j,b) = 0
    · rw [hz]
      exact add_nonneg (add_nonneg h₁ h₂) h₃
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hz
    rcases partner i j a b hi ha h hx hy with h'|h'|h' <;> linarith only [h₁,h₂,h₃,h']
  | left _ _ ih ig | right _ _ ih ig =>
    simp only [Pi.add_apply, add_mul, mul_add]
    linarith only [ih,ig]

theorem Plan.equal (h : Plan p q) (i j a b : Fin 3) (hi : i ≠ j) (ha : a ≠ b)
    (z₁ : p (i,b) * q (j,a) = 0) (z₂ : p (j,a) * q (i,b) = 0) :
    p (i,a)*q (j,b) = p (j,b)*q (i,a) := by
  have h₁ := h.balance i j a b hi ha
  have h₂ := h.balance j i b a hi.symm ha.symm
  linarith only [h₁,h₂,z₁,z₂]

theorem Plan.across (h : Plan p q) (i j a b : Fin 3) (hi : i ≠ j) (ha : a ≠ b)
    (z₁ : p (j,a) * q (i,b) = 0) (z₂ : p (j,b) * q (i,a) = 0) :
    p (i,a)*q (j,b) = p (i,b)*q (j,a) := by
  have h₁ := h.balance i j a b hi ha
  have h₂ := h.balance i j b a hi ha.symm
  linarith only [h₁,h₂,z₁,z₂]

end E17.Grid
