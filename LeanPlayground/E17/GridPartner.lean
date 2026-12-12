module

public import LeanPlayground.E17.GridLeaf
public import LeanPlayground.E17.GridLink

/-!
# Exact branches with two occupied columns on Alice's side

For a fixed Alice label, a column of `K ρ` sees at most one Bob label.
With two possible Alice labels, reshaping that column gives a sum of two
rank-one matrices. Bell support makes the sum scalar, so the two matrices
have equal Frobenius norms. This identifies the partner and the matching
weight even for nonorthogonal Alice columns and unrestricted Bob rows.
-/
@[expose] public noncomputable section
namespace E17.Grid
open Matrix
open scoped ComplexOrder Kronecker

private def copyRow : Bi (Fin 2) :=
  Matrix.of fun p q => if p.1 = p.2 ∧ (0,0) = q then 1 else 0

private theorem copyRow_mul {H : Type} (M : Matrix (Fin 2 × Fin 2) H ℂ)
    (i j : Fin 2) (z : H) :
    (copyRow * M) (i,j) z = if i = j then M (0,0) z else 0 := by
  by_cases h : i = j <;> simp [Matrix.mul_apply, copyRow, h, ite_mul]

private theorem kr_rows {H : Type} [Fintype H] {R : Matrix H H ℂ}
    (hp : R.PosSemidef) (K : Matrix (Fin 2 × Fin 2) H ℂ)
    (he : (K * R * Kᴴ).trace.re * 2 = overlap (K * R * Kᴴ)) :
    ∀ i j z, (K * R) (i,j) z = if i = j then (K * R) (0,0) z else 0 := by
  obtain ⟨t,ht⟩ := bell_factor (hp.mul_mul_conjTranspose_same K) he
  have hs : copyRow * (K * R * Kᴴ) = K * R * Kᴴ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [copyRow_mul, ht, ht]
    split_ifs <;> grind
  have hz : (K - copyRow * K) * R * (K - copyRow * K)ᴴ = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_sub,
      ← Matrix.mul_assoc _ Kᴴ, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc copyRow,
      Matrix.mul_assoc copyRow, hs, sub_self, Matrix.zero_mul, sub_zero]
  intro i j z
  have h := zero_row hp (K - copyRow * K) (i,j) (by rw [hz]; rfl) z
  rwa [Matrix.sub_mul, Matrix.mul_assoc, Matrix.sub_apply, sub_eq_zero, copyRow_mul] at h

private theorem flip_link {u v w z : G} (h : Linked u v w z) : Linked v u z w := by
  unfold Linked Edge at *
  grind

private theorem rho_norm {u v w z : Fin 3} (h : u ≠ w)
    (g : (u = v ∧ w = z) ∨ (u = z ∧ w = v)) :
    ‖rho 3 (u,w) (v,z)‖ = 1/6 := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [rho, wedge, h, Ne.symm h]

private theorem linked_norm {u v w z : G} (h : Linked u v w z) :
    ‖copies 3 2 (site u,site w) (site v,site z)‖ = 1/36 := by
  change ‖rho 3 (u.1,w.1) (v.1,z.1) *
    (rho 3 (u.2,w.2) (v.2,z.2) * trivialPair ((),()) ((),()))‖ = _
  rw [norm_mul, norm_mul, rho_norm h.1.1 h.2.1, rho_norm h.1.2 h.2.2]
  norm_num [trivialPair]

private abbrev Small := Matrix (Fin 2) (Fin 2) ℂ

private def square (M : Small) := ‖M 0 0‖^2 + ‖M 0 1‖^2 + ‖M 1 0‖^2 + ‖M 1 1‖^2

/-- Two rank-at-most-one summands of a scalar matrix have the same
Frobenius norm. Either they cancel, or their diagonals are swapped. -/
private theorem equal_square {M N : Small} (hM : M 0 0 * M 1 1 = M 0 1 * M 1 0)
    (hN : N 0 0 * N 1 1 = N 0 1 * N 1 0)
    (h : ∀ i j, M i j + N i j = if i = j then M 0 0 + N 0 0 else 0) :
    square M = square N := by
  have h₁ : M 0 1 = -N 0 1 := eq_neg_of_add_eq_zero_left (by simpa using h 0 1)
  have h₂ : M 1 0 = -N 1 0 := eq_neg_of_add_eq_zero_left (by simpa using h 1 0)
  have h₃ : M 1 1 + N 1 1 = M 0 0 + N 0 0 := by simpa using h 1 1
  rw [h₁,h₂,neg_mul_neg,← hN] at hM
  have hp : (M 0 0 + N 0 0) * (M 0 0 - N 1 1) = 0 := by
    linear_combination hM - M 0 0 * h₃
  unfold square
  rw [h₁,h₂,norm_neg,norm_neg]
  rcases mul_eq_zero.mp hp with hz|hz
  · have hn := eq_neg_of_add_eq_zero_left (h₃.trans hz)
    rw [eq_neg_of_add_eq_zero_left hz,hn,norm_neg,norm_neg]
  · have hn := sub_eq_zero.mp hz
    have hh : M 1 1 = N 0 0 := by linear_combination h₃ + hz
    rw [hn,hh]
    ring

private theorem weights_norm (A : Matrix (Fin 2) Site ℂ) (u : G) :
    weights A u = ‖A 0 (site u)‖^2 + ‖A 1 (site u)‖^2 := by
  change ((Aᴴ * A) (site u) (site u)).re = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_mul', ← Complex.ofReal_pow]

private def piece (A B : Matrix (Fin 2) Site ℂ) (u w v z : G) : Small :=
  Matrix.of fun i j => A i (site u) * B j (site w) * copies 3 2 (site u, site w) (site v,site z)

private theorem piece_zero (A B : Matrix (Fin 2) Site ℂ) (u w v z : G) :
    let M := piece A B u w v z
    M 0 0 * M 1 1 = M 0 1 * M 1 0 := by
  simp only [piece,Matrix.of_apply]
  ring

private theorem piece_norm (A B : Matrix (Fin 2) Site ℂ) (u w v z : G) :
    square (piece A B u w v z) = weights A u * weights B w *
    ‖copies 3 2 (site u, site w) (site v,site z)‖^2 := by
  simp only [square,piece,Matrix.of_apply,weights_norm,norm_mul,mul_pow]
  ring

private def other (u v w : G) : G :=
  (if u.1 = v.1 then w.1 else u.1, if u.2 = v.2 then w.2 else u.2)

private theorem unique_other {u v w z : G} (h : Linked v u z w) : z = other u v w := by
  unfold Linked Edge at *
  ext <;> simp only [other] <;> split_ifs <;> grind

variable {A B : Matrix (Fin 2) Site ℂ} {u v w : G}

private theorem col_zero (h : weights A u = 0) (i : Fin 2) : A i (site u) = 0 := by
  rw [weights_norm] at h
  rw [← norm_eq_zero]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
  · nlinarith [sq_nonneg ‖A 1 (site u)‖]
  · nlinarith [sq_nonneg ‖A 0 (site u)‖]

/-- The two potential summands at a column. If the second Alice label
does not belong to the two edges, its contribution vanishes. -/
private theorem kr_split (hu : u ≠ v)
    (ha : ∀ z, weights A z ≠ 0 → z = u ∨ z = v) (B : Matrix (Fin 2) Site ℂ) (i j : Fin 2) :
    ((A ⊗ₖ B) * copies 3 2) (i,j) (site u, site w) =
      piece A B u w u w i j + piece A B v (other u v w) u w i j := by
  let e : G ≃ Site := ⟨site, fun p => (p.1,p.2.1), fun _ => rfl, fun _ => rfl⟩
  have hp : ((A ⊗ₖ B) * copies 3 2) (i,j) (site u, site w) =
      ∑ x, ∑ y, piece A B x y u w i j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, ← e.sum_comp]
    apply Finset.sum_congr rfl
    intro x _
    rw [← e.sum_comp]
    rfl
  have ht (x : G) : (∑ y, piece A B x y u w i j) =
      piece A B x (other u x w) u w i j := by
    refine Fintype.sum_eq_single _ ?_
    intro y hy
    unfold piece
    rw [Matrix.of_apply]
    apply mul_eq_zero_of_right
    by_contra hn
    exact hy (unique_other (entries_ne hn))
  rw [hp]
  simp_rw [ht]
  have hh : other u u w = w := by simp [other]
  rw [← Finset.sum_subset (s₁ := {u,v}) (Finset.subset_univ _) ?_]
  · rw [Finset.sum_pair hu, hh]
  · intro z _ hz
    have hw : weights A z = 0 := by
      by_contra hn
      exact hz (by simpa using (ha z hn))
    simp [piece, col_zero hw]

private theorem match_one (hu : u ≠ v)
    (ha : ∀ z, weights A z ≠ 0 → z = u ∨ z = v)
    (he : (act A B (copies 3 2)).trace.re * 2 = overlap (act A B (copies 3 2)))
    (hx : weights A u ≠ 0) (hw : weights B w ≠ 0) (h : Edge u w) :
    weights A v ≠ 0 ∧ ∃ z, Linked u v w z ∧
      weights A u * weights B w = weights A v * weights B z := by
  let z := other u v w
  have hq := kr_rows (copies_state (by decide : 2 ≤ 3) 2).1 (A ⊗ₖ B) he
  have hs := equal_square (M := piece A B u w u w) (N := piece A B v z u w)
    (piece_zero _ _ _ _ _ _) (piece_zero _ _ _ _ _ _) (by
      intro i j
      simpa only [kr_split hu ha] using hq i j (site u, site w))
  have hl : Linked u u w w := ⟨h, Or.inl ⟨rfl,rfl⟩, Or.inl ⟨rfl,rfl⟩⟩
  rw [piece_norm, piece_norm, linked_norm hl] at hs
  have hn : weights A v * weights B z * ‖copies 3 2 (site v, site z) (site u,site w)‖^2 ≠ 0 := by
    rw [← hs]
    exact mul_ne_zero (mul_ne_zero hx hw) (by norm_num)
  obtain ⟨hp,hc⟩ := mul_ne_zero_iff.mp hn
  have hh : Linked v u z w := entries_ne (by intro e; simp [e] at hc)
  refine ⟨(mul_ne_zero_iff.mp hp).1, z, flip_link hh, ?_⟩
  rw [linked_norm hh] at hs
  exact mul_right_cancel₀ (by norm_num) hs

/-- At most two occupied input columns. Their output vectors need not be
orthogonal or linearly independent. -/
def TwoColumns (A : Matrix (Fin 2) (word 3 2) ℂ) : Prop :=
  ∃ u v : G, u ≠ v ∧ ∀ z, weights A z ≠ 0 → z = u ∨ z = v

theorem two_of_sparse (ha : RowSparse A) : TwoColumns A := by
  obtain ⟨x,a,rfl⟩ := decompose ha
  have hn (z : G) (hz : weights (op x a) z ≠ 0) : z = x 0 ∨ z = x 1 := by
    obtain ⟨i,rfl,_⟩ := nz_amp hz
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases h : x 0 = x 1
  · obtain ⟨z,hz⟩ := exists_ne (x 0)
    refine ⟨x 0,z,Ne.symm hz,fun w hw => Or.inl ?_⟩
    exact (hn w hw).elim id (fun he => he.trans h.symm)
  exact ⟨x 0,x 1,h,hn⟩

/-- At a non-null exact branch, the two occupied Alice input labels
match Bob's live labels along common antisymmetric edges. -/
theorem partner_of_two (ha : TwoColumns A)
    (he : (act A B (copies 3 2)).trace.re * 2 = overlap (act A B (copies 3 2))) :
    Null (weights A) (weights B) ∨ Matched (weights A) (weights B) := by
  obtain ⟨u,v,hu,h⟩ := ha
  by_cases hn : Null (weights A) (weights B)
  · exact Or.inl hn
  have hv (z : G) (hz : weights A z ≠ 0) : z = v ∨ z = u := (h z hz).symm
  have hh : weights A u ≠ 0 ∧ weights A v ≠ 0 := by
    unfold Null at hn
    push Not at hn
    obtain ⟨x,y,hx,hy,h₁,h₂⟩ := hn
    rcases h x hx with rfl | rfl
    · exact ⟨hx,(match_one hu h he hx hy ⟨h₁,h₂⟩).1⟩
    · exact ⟨(match_one (Ne.symm hu) hv he hx hy ⟨h₁,h₂⟩).1,hx⟩
  refine Or.inr ⟨u,v,hu,fun z => ⟨h z,?_⟩,?_,?_⟩
  · rintro (rfl | rfl)
    · exact hh.1
    · exact hh.2
  · exact fun _ hw h' => (match_one hu h he hh.1 hw h').2
  · intro z hz h'
    obtain ⟨_,w,hl,hm⟩ := match_one (Ne.symm hu) hv he hh.2 hz h'
    exact ⟨w,flip_link hl,hm.symm⟩

theorem partner {A B : Matrix (Fin 2) (word 3 2) ℂ} (ha : RowSparse A)
    (he : (act A B (copies 3 2)).trace.re * 2 = overlap (act A B (copies 3 2))) :
    Null (weights A) (weights B) ∨ Matched (weights A) (weights B) :=
  partner_of_two (two_of_sparse ha) he

end E17.Grid
