module

public import LeanPlayground.E17.Separable

/-!
# Independent product-Kraus protocols

Splitting each party's input word into two consecutive registers identifies
the input with a tensor product. Pairing the two independent transcripts
then multiplies their unnormalised Bell overlaps.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped Kronecker ComplexOrder

/-- A finite complete product-Kraus family with the given Bell overlap. -/
def SepScore (n k : ℕ) (s : ℝ) : Prop :=
  ∃ (I O : Type) (_ : Fintype I) (_ : Fintype O) (A B : I → Matrix O (word 3 n) ℂ),
    ProductTP A B ∧ Fintype.card O = 2 ^ k ∧ overlap (∑ i, act (A i) (B i) (copies 3 n)) = s

variable {n k m l : ℕ} {s t : ℝ}

theorem SepScore.of_product {I O : Type} [Fintype I] [Fintype O]
    {A B : I → Matrix O (word 3 n) ℂ} (h : ProductTP A B) (ho : Fintype.card O = 2 ^ k) :
    SepScore n k (overlap (∑ i, act (A i) (B i) (copies 3 n))) :=
  ⟨I, O, inferInstance, inferInstance, A, B, h, ho, rfl⟩

theorem SepScore.budget (h : SepScore n k s) : TwoTraces (copies 3 n) k s := by
  classical
  obtain ⟨I, O, instI, instO, A, B, ht, ho, rfl⟩ := h
  exact ht.two_traces ho (copies 3 n)

section Products

variable {H J K L I T : Type} [Fintype I] [Fintype T]

private theorem par_sums (R : I → Bi H) (S : T → Bi J) :
    (∑ x : I × T, par (R x.1) (S x.2)) = par (∑ i, R i) (∑ j, S j) := by
  ext x y
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, par, Matrix.of_apply, Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem par_identity [DecidableEq H] [DecidableEq J] :
    par (1 : Bi H) (1 : Bi J) = 1 := by
  rw [par_eq, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

variable [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]

private theorem par_gram (A B : Matrix K H ℂ) (C D : Matrix L J ℂ) :
    ((A ⊗ₖ C) ⊗ₖ (B ⊗ₖ D))ᴴ * ((A ⊗ₖ C) ⊗ₖ (B ⊗ₖ D)) =
      par ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) ((C ⊗ₖ D)ᴴ * (C ⊗ₖ D)) := by
  have h := act_par Aᴴ Bᴴ Cᴴ Dᴴ 1 1
  rw [par_identity] at h
  simp only [act, Matrix.kronecker, Matrix.mul_one, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose] at h ⊢
  exact h

variable [DecidableEq H] [DecidableEq J]

theorem ProductTP.tensor {A B : I → Matrix K H ℂ} {C D : T → Matrix L J ℂ}
    (h : ProductTP A B) (g : ProductTP C D) :
    ProductTP (fun x : I × T => Matrix.kronecker (A x.1) (C x.2))
      (fun x => Matrix.kronecker (B x.1) (D x.2)) := by
  unfold ProductTP at *
  simp only [Matrix.kronecker, par_gram]
  rw [par_sums (fun i => (A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i))
    (fun j => (C j ⊗ₖ D j)ᴴ * (C j ⊗ₖ D j)), h, g, par_identity]

variable [Fintype H]

omit [DecidableEq K] in
theorem ProductTP.relabelIn {A B : I → Matrix K H ℂ} (h : ProductTP A B) (e : J ≃ H) :
    ProductTP (fun i => A i * relabel e) (fun i => B i * relabel e) := by
  unfold ProductTP at *
  simp only [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    ← Matrix.sum_mul]
  simp only [Matrix.mul_assoc, ← Matrix.mul_sum, h, Matrix.one_mul]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, relabel_complete,
    Matrix.one_kronecker_one]

end Products

private theorem split_entries (d m n : ℕ) :
    ∃ e : word d (m+n) ≃ (word d n × word d m),
      ∀ a b c f : word d n × word d m,
        copies d (m+n) (e.symm a, e.symm b) (e.symm c, e.symm f) =
          copies d n (a.1,b.1) (c.1,f.1) * copies d m (a.2,b.2) (c.2,f.2) := by
  induction n with
  | zero =>
    let e : word d m ≃ Unit × word d m :=
      ⟨fun x => ((), x), Prod.snd, fun _ => rfl, fun _ => rfl⟩
    refine ⟨e, ?_⟩
    rintro ⟨⟨⟩,a⟩ ⟨⟨⟩,b⟩ ⟨⟨⟩,c⟩ ⟨⟨⟩,f⟩
    exact (one_mul _).symm
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    let e' := (Equiv.prodCongr (Equiv.refl (Fin d)) e).trans
      (Equiv.prodAssoc (Fin d) (word d n) (word d m)).symm
    refine ⟨e', ?_⟩
    rintro ⟨⟨i,a⟩,u⟩ ⟨⟨j,b⟩,v⟩ ⟨⟨k,c⟩,w⟩ ⟨⟨l,f⟩,z⟩
    change rho d (i,j) (k,l) * copies d (m+n)
        (e.symm (a,u),e.symm (b,v)) (e.symm (c,w),e.symm (f,z)) =
      rho d (i,j) (k,l) * copies d n (a,b) (c,f) * copies d m (u,v) (w,z)
    rw [he, mul_assoc]

theorem copies_split (d n m : ℕ) :
    ∃ e : word d (n+m) ≃ (word d n × word d m),
      act (relabel e) (relabel e) (copies d (n+m)) = par (copies d n) (copies d m) := by
  rw [Nat.add_comm n m]
  obtain ⟨e, he⟩ := split_entries d m n
  refine ⟨e, ?_⟩
  ext x y
  rw [relabel_act]
  exact he x.1 x.2 y.1 y.2

/-- Run the two families on disjoint blocks and keep both Bell registers. -/
theorem SepScore.mul {n k m l : ℕ} {s t : ℝ}
    (hs : SepScore n k s) (ht : SepScore m l t) : SepScore (n+m) (k+l) (s*t) := by
  classical
  obtain ⟨I, O, instI, instO, A, B, ha, ho, rfl⟩ := hs
  obtain ⟨T, P, instT, instP, C, D, hc, hp, rfl⟩ := ht
  obtain ⟨e, he⟩ := copies_split 3 n m
  refine ⟨I × T, O × P, inferInstance, inferInstance, _, _, (ha.tensor hc).relabelIn e,
    by rw [Fintype.card_prod, ho, hp, pow_add], ?_⟩
  simp only [← act_act, he, act_par]
  have hr : (∑ i, act (A i) (B i) (copies 3 n)).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => (copies_state (d := 3) (by decide) n).1.mul_mul_conjTranspose_same
      (Matrix.kronecker (A i) (B i))
  rw [par_sums (fun i => act (A i) (B i) (copies 3 n))
    (fun j => act (C j) (D j) (copies 3 m)), overlap_par hr.isHermitian]

end E17
