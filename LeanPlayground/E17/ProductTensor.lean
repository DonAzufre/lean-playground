module

public import LeanPlayground.E17.RunProduct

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
def SepScoreAt (d n k : ℕ) (s : ℝ) : Prop :=
  ∃ (I O : Type) (_ : Fintype I) (_ : Fintype O) (A B : I → Matrix O (word d n) ℂ),
    ProductTP A B ∧ Fintype.card O = 2 ^ k ∧ overlap (∑ i, act (A i) (B i) (copies d n)) = s

/-- Specialisation to three-dimensional local inputs. -/
abbrev SepScore := SepScoreAt 3

variable {d n k m l : ℕ} {s t : ℝ}

theorem SepScoreAt.of_product {I O : Type} [Fintype I] [Fintype O]
    {A B : I → Matrix O (word d n) ℂ} (h : ProductTP A B) (ho : Fintype.card O = 2 ^ k) :
    SepScoreAt d n k (overlap (∑ i, act (A i) (B i) (copies d n))) :=
  ⟨I, O, inferInstance, inferInstance, A, B, h, ho, rfl⟩

theorem SepScoreAt.budget (h : SepScoreAt d n k s) : TwoTraces (copies d n) k s := by
  classical
  obtain ⟨I, O, instI, instO, A, B, ht, ho, rfl⟩ := h
  exact ht.two_traces ho (copies d n)

/-- Flatten the finite transcript to a complete product-Kraus family. -/
theorem Run.toSepScoreAt {S : Bi (Out k)} (h : Run (Out k) (copies d n) S) :
    SepScoreAt d n k (overlap S) := by
  obtain ⟨I, inst, A, B, ht, rfl⟩ := h.productTP
  exact SepScoreAt.of_product ht (Fintype.card_fin _)

theorem SepScore.of_product {I O : Type} [Fintype I] [Fintype O]
    {A B : I → Matrix O (word 3 n) ℂ} (h : ProductTP A B) (ho : Fintype.card O = 2 ^ k) :
    SepScore n k (overlap (∑ i, act (A i) (B i) (copies 3 n))) :=
  SepScoreAt.of_product h ho

theorem SepScore.budget (h : SepScore n k s) : TwoTraces (copies 3 n) k s :=
  SepScoreAt.budget h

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
theorem SepScoreAt.mul (hd : 2 ≤ d)
    (hs : SepScoreAt d n k s) (ht : SepScoreAt d m l t) : SepScoreAt d (n+m) (k+l) (s*t) := by
  classical
  obtain ⟨I, O, instI, instO, A, B, ha, ho, rfl⟩ := hs
  obtain ⟨T, P, instT, instP, C, D, hc, hp, rfl⟩ := ht
  obtain ⟨e, he⟩ := copies_split d n m
  refine ⟨I × T, O × P, inferInstance, inferInstance, _, _, (ha.tensor hc).relabelIn e,
    by rw [Fintype.card_prod, ho, hp, pow_add], ?_⟩
  simp only [← act_act, he, act_par]
  have hr : (∑ i, act (A i) (B i) (copies d n)).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => (copies_state hd n).1.mul_mul_conjTranspose_same
      (Matrix.kronecker (A i) (B i))
  rw [par_sums (fun i => act (A i) (B i) (copies d n))
    (fun j => act (C j) (D j) (copies d m)), overlap_par hr.isHermitian]

theorem SepScoreAt.pow (hd : 2 ≤ d) (h : SepScoreAt d n k s) {t : ℕ} (ht : 0 < t) :
    SepScoreAt d (n*t) (k*t) (s^t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hz : t = 0
    · simpa [hz] using h
    rw [Nat.mul_succ, Nat.mul_succ, pow_succ]
    exact (ih (Nat.pos_of_ne_zero hz)).mul hd h

/-- Independent products of a complete product-Kraus family remove any
length-independent prefactor in a two-trace estimate. -/
theorem SepScoreAt.bound_of_budget (hd : 2 ≤ d) (h : SepScoreAt d n k s) {a C : ℝ}
    (ha : 0 < a) (hc : 1 ≤ C)
    (hb : ∀ {m l : ℕ} {z : ℝ}, TwoTraces (copies d m) l z → z ≤ C * a^m) :
    s ≤ a^n := by
  by_contra! hlt
  have hu : 1 < s / a^n := (one_lt_div (by positivity)).mpr hlt
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt C hu
  have ht' : 0 < t := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at ht
    exact ht.not_ge hc
  have hx := hb (h.pow hd ht').budget
  rw [pow_mul] at hx
  rw [div_pow, lt_div_iff₀ (by positivity)] at ht
  exact ht.not_ge hx

theorem SepScore.mul {n k m l : ℕ} {s t : ℝ}
    (hs : SepScore n k s) (ht : SepScore m l t) : SepScore (n+m) (k+l) (s*t) :=
  SepScoreAt.mul (by decide : 2 ≤ 3) hs ht

end E17
