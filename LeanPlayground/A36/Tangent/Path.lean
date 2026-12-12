module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Isotropic families on a weighted path

The radical is controlled by the initial coordinate of each connected component.
An even path with no missing edge has zero radical, by applying the recurrence
from both ends.
-/

@[expose] public noncomputable section

namespace A36.Tangent

open Finset Module

/-- Alternating edge sum on a path with vertices numbered from zero to `N - 1`. -/
def path (N : ℕ) (c f g : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range (N - 1), c i * (f i * g (i+1) - f (i+1) * g i)

variable {N : ℕ}

/-- Evaluation, extended by zero off the finite path. -/
private def coord (i : ℕ) : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
  if hi : i < N then LinearMap.proj ⟨i, hi⟩ else 0

private theorem coord_apply (v : Fin N → ℂ) (i : ℕ) (hi : i < N) :
    coord i v = v ⟨i, hi⟩ := by
  simp [coord, hi]

private def form (N : ℕ) (c : ℕ → ℂ) : LinearMap.BilinForm ℂ (Fin N → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun f g => path N c (fun i => coord i f) (fun i => coord i g))
    (by
      intro f g h
      simp only [path, map_add, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring)
    (by
      intro a f g
      simp only [path, map_smul, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring)
    (by
      intro f g h
      simp only [path, map_add, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring)
    (by
      intro a f g
      simp only [path, map_smul, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring)

private theorem form_apply (c f g : ℕ → ℂ) :
    form N c (fun i => f i) (fun i => g i) = path N c f g := by
  simp only [form, LinearMap.mk₂_apply, path]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [coord_apply _ _ (show i < N by omega), coord_apply _ _ (show i+1 < N by omega),
    coord_apply _ _ (show i+1 < N by omega), coord_apply _ _ (show i < N by omega)]

private theorem test {c : ℕ → ℂ} {v : Fin N → ℂ} (hv : v ∈ LinearMap.ker (form N c))
    (j : ℕ) :
    ∑ k ∈ range (N - 1), c k * (coord k v * (if k + 1 = j then 1 else 0) -
      coord (k+1) v * (if k = j then 1 else 0)) = 0 := by
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hv)
    (fun i : Fin N => if i.val = j then (1 : ℂ) else 0)
  refine Eq.trans ?_ h
  simp only [form, LinearMap.mk₂_apply, path]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [coord_apply (fun i : Fin N => if i.val = j then (1 : ℂ) else 0) _ (show i+1 < N by omega),
      coord_apply (fun i : Fin N => if i.val = j then (1 : ℂ) else 0) _ (show i < N by omega)]

/-- Propagate a zero one step across the middle vertex of a length-two segment. -/
private theorem forward {c : ℕ → ℂ} {v : Fin N → ℂ} (hv : v ∈ LinearMap.ker (form N c))
    {i : ℕ} (hi : i < N - 1) (hc : c i ≠ 0) (hp : ∀ k, k+1 = i → coord k v = 0) :
    coord (i+1) v = 0 := by
  have h := test hv i
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)] at h
  · simpa [hc] using h
  · intro k _ hk
    by_cases hki : k+1 = i
    · simp [hp k hki, hk]
    · simp [hki, hk]

private theorem backward {c : ℕ → ℂ} {v : Fin N → ℂ} (hv : v ∈ LinearMap.ker (form N c))
    {i : ℕ} (hi : i < N - 1) (hc : c i ≠ 0) (hp : i+2 < N → coord (i+2) v = 0) :
    coord i v = 0 := by
  have h := test hv (i+1)
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)] at h
  · simpa [hc] using h
  · intro k hk hk'
    by_cases hki : k = i+1
    · subst k
      rw [mem_range] at hk
      simp [hp (by omega)]
    · simp [hki, hk']

private theorem radical_bound (c : ℕ → ℂ)
    (hc : ∀ i < N - 1, ∀ j < N - 1, c i = 0 → c j = 0 → i = j) :
    finrank ℂ (LinearMap.ker (form N c)) ≤ 2 := by
  obtain ⟨z, hz⟩ : ∃ z : ℕ, ∀ i < N - 1, c i = 0 → i = z := by
    by_cases h : ∃ j < N - 1, c j = 0
    · obtain ⟨j, hj, hj'⟩ := h
      exact ⟨j, fun i hi hi' => hc i hi j hj hi' hj'⟩
    · exact ⟨0, fun i hi hi' => False.elim (h ⟨i, hi, hi'⟩)⟩
  let R := LinearMap.ker (form N c)
  let e : R →ₗ[ℂ] ℂ × ℂ := ((coord 0).prod (coord (z+1))).comp R.subtype
  have he : Function.Injective e := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨v, hv⟩ h
    change (coord 0 v, coord (z+1) v) = (0, 0) at h
    obtain ⟨h0, hz'⟩ := Prod.mk.inj h
    have hzero : ∀ i < N, coord i v = 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        cases i with
        | zero => exact h0
        | succ i =>
          by_cases hci : c i = 0
          · rw [hz i (by omega) hci]
            exact hz'
          · exact forward hv (by omega) hci fun j hj => ih j (by omega) (by omega)
    apply Subtype.ext
    funext i
    simpa [coord_apply v i.val i.isLt] using hzero i.val i.isLt
  simpa [finrank_prod, R] using LinearMap.finrank_le_finrank_of_injective he

private theorem radical_even {m : ℕ} (c : ℕ → ℂ) (hc : ∀ i < 2*m - 1, c i ≠ 0) :
    LinearMap.ker (form (2*m) c) = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have hodd : ∀ k < m, coord (2*k+1) v = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact forward hv (by omega) (hc 0 (by omega)) (by omega)
    | succ k ih =>
      intro hk
      refine forward hv (by omega) (hc _ (by omega)) ?_
      intro j hj
      rw [show j = 2*k+1 by omega]
      exact ih (by omega)
  have heven : ∀ k ≤ m, k < m → coord (2*k) v = 0 := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => omega
    | of_succ k hk ih =>
      intro _
      refine backward hv (by omega) (hc _ (by omega)) ?_
      intro h
      rw [show 2*k+2 = 2*(k+1) by omega]
      exact ih (by omega)
  funext i
  change v i = 0
  rw [← coord_apply v i.val i.isLt]
  obtain ⟨k, hk, h⟩ : ∃ k < m, i.val = 2*k ∨ i.val = 2*k+1 :=
    ⟨i.val/2, by omega, by omega⟩
  rcases h with h | h
  · rw [h]
    exact heven k hk.le hk
  · rw [h]
    exact hodd k hk

variable {ι : Type*} [Fintype ι]

private theorem twice_card_le (c : ℕ → ℂ) (f : ι → ℕ → ℂ)
    (hf : LinearIndependent ℂ (fun k (i : Fin N) => f k i))
    (hp : ∀ k l, path N c (f k) (f l) = 0) :
    2 * Fintype.card ι ≤ N + finrank ℂ (LinearMap.ker (form N c)) := by
  let V := Submodule.span ℂ (Set.range (fun k (i : Fin N) => f k i))
  have hV : V ≤ (form N c).orthogonal V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    apply Submodule.mem_orthogonalBilin_span.mpr
    rintro _ ⟨k, rfl⟩
    exact (form_apply c (f k) (f l)).trans (hp k l)
  have hdim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := form N c) V
  rw [finrank_pi, Fintype.card_fin] at hdim
  have hcard : finrank ℂ V = Fintype.card ι := finrank_span_eq_card hf
  have hle := Submodule.finrank_mono hV
  have hker := Submodule.finrank_mono (inf_le_right :
    V ⊓ LinearMap.ker (form N c) ≤ LinearMap.ker (form N c))
  omega

/-- If at most one edge vanishes, an isotropic family of independent vectors
has size at most `⌊N/2⌋ + 1`. -/
theorem path_bound (c : ℕ → ℂ) (f : ι → ℕ → ℂ)
    (hc : ∀ i < N - 1, ∀ j < N - 1, c i = 0 → c j = 0 → i = j)
    (hf : LinearIndependent ℂ (fun k (i : Fin N) => f k i))
    (hp : ∀ k l, path N c (f k) (f l) = 0) : Fintype.card ι ≤ N / 2 + 1 := by
  have h := twice_card_le c f hf hp
  have hker := radical_bound c hc
  omega

/-- On an even path without missing edges the bound is exactly half the
number of vertices. -/
theorem path_bound_even {m : ℕ} (c : ℕ → ℂ) (f : ι → ℕ → ℂ)
    (hc : ∀ i < 2*m - 1, c i ≠ 0)
    (hf : LinearIndependent ℂ (fun k (i : Fin (2*m)) => f k i))
    (hp : ∀ k l, path (2*m) c (f k) (f l) = 0) : Fintype.card ι ≤ m := by
  have h := twice_card_le c f hf hp
  rw [radical_even c hc, finrank_bot] at h
  omega

end A36.Tangent
