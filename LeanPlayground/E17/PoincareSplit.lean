module

public import LeanPlayground.E17.RefineMix

/-!
# Splitting a row function by one distinguished slot

When a function is invariant under swaps away from one slot, summing
over exchanges with that slot makes it invariant under all swaps.
-/

@[expose] public noncomputable section
namespace E17.Refine.Poincare
variable {m : ℕ}

def flip (i j : Rep m) (x : Row m) : Row m := x ∘ Equiv.swap i j

theorem flip_self (i : Rep m) (x : Row m) : flip i i x = x := by simp [flip]

theorem flip_twice (i j : Rep m) (x : Row m) : flip i j (flip i j x) = x := by
  funext k
  simp [flip]

theorem flip_comm (i j : Rep m) : flip i j = flip j i := by
  unfold flip
  rw [Equiv.swap_comm i j]

theorem three_flips {i j k : Rep m} (hki : k ≠ i) (hkj : k ≠ j) (x : Row m) :
    flip j k x = flip i j (flip i k (flip i j x)) := by
  have h := Equiv.swap_mul_swap_mul_swap hki hkj
  rw [Equiv.swap_comm k i] at h
  funext a
  exact congrArg x (DFunLike.congr_fun h.symm a)

def Fixed (s : Finset (Rep m)) (u : Row m → ℂ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ x, u (flip i j x) = u x

def gram (u v : Row m → ℂ) : ℝ := (star u ⬝ᵥ v).re

def Perp (s : Finset (Rep m)) (u : Row m → ℂ) : Prop :=
  ∀ p, Fixed s p → gram p u = 0

variable {s : Finset (Rep m)} {i : Rep m} {u p v : Row m → ℂ}

theorem fixed_star (i : Rep m) (h : ∀ j ∈ s, ∀ x, u (flip i j x) = u x) :
    Fixed s u := by
  intro j hj k hk x
  by_cases hki : k = i
  · subst k
    rw [flip_comm]
    exact h j hj x
  by_cases hkj : k = j
  · subst k
    rw [flip_self]
  rw [three_flips hki hkj, h j hj, h k hk, h j hj]

private theorem move {i j k : Rep m} (hk : k ≠ i) (hkj : k ≠ j) (x : Row m) :
    flip i j (flip i k x) = flip j k (flip i j x) := by
  rw [three_flips hk hkj, flip_twice]

def sumFlip (s : Finset (Rep m)) (i : Rep m) (p : Row m → ℂ) : Row m → ℂ :=
  fun x => ∑ j ∈ s, p (flip i j x)

theorem fixed_sumFlip (hi : i ∈ s) (hp : Fixed (s.erase i) p) :
    Fixed s (sumFlip s i p) := by
  apply fixed_star i
  intro k hk x
  by_cases hki : k = i
  · subst k
    rw [flip_self]
  have hswap : {a | Equiv.swap i k a ≠ a} ⊆ (↑s : Set (Rep m)) := by
    intro a ha
    by_cases hai : a = i
    · exact hai ▸ hi
    by_cases hak : a = k
    · exact hak ▸ hk
    exact (ha (Equiv.swap_apply_of_ne_of_ne hai hak)).elim
  unfold sumFlip
  refine Eq.trans ?_ (Equiv.Perm.sum_comp (Equiv.swap i k) s (fun j => p (flip i j x)) hswap)
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases hji : j = i
  · subst j
    rw [Equiv.swap_apply_left, flip_self]
  by_cases hjk : j = k
  · subst j
    rw [Equiv.swap_apply_right, flip_twice, flip_self]
  rw [Equiv.swap_apply_of_ne_of_ne hji hjk, move hki (Ne.symm hjk)]
  exact hp j (Finset.mem_erase.mpr ⟨hji, hj⟩) k (Finset.mem_erase.mpr ⟨hki, hk⟩) _

theorem perp_univ (u : Row m → ℂ) (h : ∀ x, ∑ y ∈ orbit x, u y = 0) :
    Perp Finset.univ u := by
  intro p hp
  have same (x y : Row m) (he : count y = count x) : p y = p x := by
    apply orbit_induction x (P := fun z => p z = p x) rfl _ he
    intro z i hz
    exact (hp none (Finset.mem_univ _) (some i) (Finset.mem_univ _) z).trans hz
  have hz : star p ⬝ᵥ u = 0 := by
    rw [dotProduct, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image count)
      (g := count) (fun x hx => Finset.mem_image_of_mem _ hx)]
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    calc
      _ = ∑ y ∈ orbit x, star (p x) * u y := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [Pi.star_apply, same x y (Finset.mem_filter.mp hy).2]
      _ = 0 := by rw [← Finset.mul_sum, h, mul_zero]
  rw [gram, hz, Complex.zero_re]

end E17.Refine.Poincare
