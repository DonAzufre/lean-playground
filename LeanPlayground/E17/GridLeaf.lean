module

public import LeanPlayground.E17.GridBase
public import LeanPlayground.E17.ZeroTest

/-!
# Exact sparse terminal branches on two qutrit copies

The Bell coherence requires two orientations of the same two edges.
Its equal diagonal entries force the two weights to agree. A branch
with zero output has no nonzero input pair in the antisymmetric support.
-/
@[expose] public noncomputable section
namespace E17.Grid
open Matrix
open scoped ComplexOrder

abbrev Site := (word 3 2).basis
def site (x : G) : Site := (x.1,x.2,())
private theorem site_inj : Function.Injective site := by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  exact Prod.ext (congrArg (fun p : Site => p.1) h) (congrArg (fun p : Site => p.2.1) h)

def op (x : Fin 2 → G) (a : Fin 2 → ℂ) := pick (site ∘ x) a

theorem decompose {A : Matrix (Fin 2) Site ℂ} (ha : RowSparse A) :
    ∃ x a, A = op x a := by
  obtain ⟨x,a,rfl⟩ := ha
  exact ⟨fun i => ((x i).1,(x i).2.1),a,rfl⟩

variable {x y : Fin 2 → G} {a b : Fin 2 → ℂ}

private theorem entry (x y : Fin 2 → G) (a b : Fin 2 → ℂ) (i j l m : Fin 2) :
    act (op x a) (op y b) (copies 3 2) (i,j) (l,m) =
      (a i * b j) * copies 3 2 (site (x i),site (y j)) (site (x l),site (y m)) *
      star (a l * b m) := by
  simp [act, op, Matrix.kronecker, Matrix.mul_apply, Fintype.sum_prod_type, pick,
    apply_ite (star : ℂ → ℂ), mul_ite, ite_mul]

private theorem rho_ne {a b c d : Fin 3} (h : rho 3 (a,b) (c,d) ≠ 0) :
    a ≠ b ∧ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  simp only [rho, Matrix.smul_apply, smul_eq_mul, wedge, Matrix.of_apply] at h
  split_ifs at h <;> grind

theorem entries_ne {v w s t : G}
    (h : copies 3 2 (site v,site w) (site s,site t) ≠ 0) :
    (v.1 ≠ w.1 ∧ v.2 ≠ w.2) ∧
    ((v.1 = s.1 ∧ w.1 = t.1) ∨ (v.1 = t.1 ∧ w.1 = s.1)) ∧
    ((v.2 = s.2 ∧ w.2 = t.2) ∨ (v.2 = t.2 ∧ w.2 = s.2)) := by
  change rho 3 (v.1,w.1) (s.1,t.1) *
    (rho 3 (v.2,w.2) (s.2,t.2) * trivialPair ((),()) ((),())) ≠ 0 at h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  have h₃ := rho_ne (mul_ne_zero_iff.mp h₂).1
  exact ⟨⟨(rho_ne h₁).1,h₃.1⟩,(rho_ne h₁).2,h₃.2⟩

theorem matrix_diag {v w : G} (h : v.1 ≠ w.1 ∧ v.2 ≠ w.2) :
    copies 3 2 (site v,site w) (site v,site w) = 1/36 := by
  change rho 3 (v.1,w.1) (v.1,w.1) *
    (rho 3 (v.2,w.2) (v.2,w.2) * trivialPair ((),()) ((),())) = _
  norm_num [rho, wedge, h.1, h.2, trivialPair]

private theorem output_diag {i j : Fin 2} (ha : a i ≠ 0) (hb : b j ≠ 0)
    (h : (x i).1 ≠ (y j).1 ∧ (x i).2 ≠ (y j).2) :
    act (op x a) (op y b) (copies 3 2) (i,j) (i,j) ≠ 0 := by
  rw [entry, matrix_diag h]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (by norm_num))
    (star_ne_zero.mpr (mul_ne_zero ha hb))

private theorem equal_amp {i : Fin 2} (h : (x i).1 ≠ (y i).1 ∧ (x i).2 ≠ (y i).2) :
    (act (op x a) (op y b) (copies 3 2) (i,i) (i,i)).re =
      ‖a i‖ ^ 2 * ‖b i‖ ^ 2 / 36 := by
  rw [entry, matrix_diag h, mul_right_comm, Complex.star_def, Complex.mul_conj]
  rw [Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
  generalize ‖a i‖^2 * ‖b i‖^2 = r
  norm_num [div_eq_mul_inv]

theorem weight_eq (x : Fin 2 → G) (a : Fin 2 → ℂ) (z : G) :
    weights (op x a) z = (if x 0 = z then ‖a 0‖^2 else 0) +
      (if x 1 = z then ‖a 1‖^2 else 0) := by
  change (((op x a)ᴴ * op x a) (site z) (site z)).re = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, op, pick, Function.comp_apply,
    Matrix.of_apply, Fin.sum_univ_two, site_inj.eq_iff]
  split_ifs <;> simp [Complex.conj_mul', ← Complex.ofReal_pow]

theorem nz_amp {z : G} (h : weights (op x a) z ≠ 0) :
    ∃ i, x i = z ∧ a i ≠ 0 := by
  rw [weight_eq] at h
  by_contra! he
  split_ifs at h <;> simp_all

theorem support (h : x 0 ≠ x 1) (h₀ : a 0 ≠ 0) (h₁ : a 1 ≠ 0) (z : G) :
    weights (op x a) z ≠ 0 ↔ z = x 0 ∨ z = x 1 := by
  rw [weight_eq]
  by_cases h' : x 0 = z
  · subst z
    simp [Ne.symm h,h₀]
  by_cases h₂ : x 1 = z
  · subst z
    simp [h,h₁]
  simp [h', Ne.symm h',h₂,Ne.symm h₂]

private theorem diag_support {t : ℂ} {i : Fin 2} (ht : t ≠ 0)
    (he : act (op x a) (op y b) (copies 3 2) (i,i) (i,i) = t) :
    (a i ≠ 0 ∧ b i ≠ 0) ∧ ((x i).1 ≠ (y i).1 ∧ (x i).2 ≠ (y i).2) := by
  rw [entry] at he
  rw [← he] at ht
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1
  exact ⟨mul_ne_zero_iff.mp hp,(entries_ne hq).1⟩

/-- Any exact leaf is either zero on every supported pair or an equally
weighted pair of orientations of a single edge in each coordinate. -/
theorem leaf_classify {A B : Matrix (Fin 2) (word 3 2) ℂ}
    (ha : RowSparse A) (hb : RowSparse B)
    (he : (act A B (copies 3 2)).trace.re * 2 = overlap (act A B (copies 3 2))) :
    Null (weights A) (weights B) ∨ Pair (weights A) (weights B) := by
  obtain ⟨x,a,rfl⟩ := decompose ha
  obtain ⟨y,b,rfl⟩ := decompose hb
  have hp : (act (op x a) (op y b) (copies 3 2)).PosSemidef :=
    (copies_state (by decide : 2 ≤ 3) 2).1.mul_mul_conjTranspose_same _
  obtain ⟨t,h⟩ := bell_factor hp he
  by_cases ht : t = 0
  · left
    intro v w hv hw
    obtain ⟨i,rfl,hi⟩ := nz_amp hv
    obtain ⟨j,rfl,hj⟩ := nz_amp hw
    by_contra! hn
    exact output_diag hi hj hn (by simp [h,ht])
  right
  have hd (i : Fin 2) : act (op x a) (op y b) (copies 3 2) (i,i) (i,i) = t := by simp [h]
  obtain ⟨⟨ha₀,hb₀⟩,h₀⟩ := diag_support ht (hd 0)
  obtain ⟨⟨ha₁,hb₁⟩,h₁⟩ := diag_support ht (hd 1)
  have hx : x 0 ≠ x 1 := by
    intro e
    have hn := output_diag ha₀ hb₁ (x := x) (y := y) (by rw [e]; exact h₁)
    exact hn (by simp [h])
  have hy : y 0 ≠ y 1 := by
    intro e
    have hn := output_diag ha₀ hb₁ (x := x) (y := y) (by rw [← e]; exact h₀)
    exact hn (by simp [h])
  have hn : act (op x a) (op y b) (copies 3 2) (0,0) (1,1) ≠ 0 := by simpa [h] using ht
  rw [entry] at hn
  have hc := entries_ne (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
  refine ⟨x 0,x 1,y 0,y 1,hx,hy,support hx ha₀ ha₁,support hy hb₀ hb₁,
    h₀.1,h₀.2,hc.2.1,hc.2.2,?_⟩
  have heq := congrArg Complex.re ((hd 0).trans (hd 1).symm)
  rw [equal_amp h₀, equal_amp h₁] at heq
  simp only [weight_eq, hx, hy, Ne.symm hx, Ne.symm hy, ↓reduceIte, zero_add, add_zero]
  linarith only [heq]

end E17.Grid
