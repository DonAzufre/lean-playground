module

public import LeanPlayground.E17.RefineSquaring

/-!
# Iterating a two-register exchange test

Each auxiliary register participates in exactly one exchange. Contracting
that register against the input vector produces one application of the
same Hermitian matrix on the centre. Repeated Cauchy–Schwarz bounds the
power of the original expectation by this longer test.
-/
@[expose] public noncomputable section
namespace E17.Refine

open Matrix
open scoped ComplexOrder

variable {n m : ℕ} {H : Type}

private def pair (a b : H) : Bool → H := (Equiv.boolArrowEquivProd H).symm (a,b)

private def row (a : H) (x : Fin m → H) : Rep m → H :=
  (Equiv.piOptionEquivProd (β := fun _ : Rep m => H)).symm (a,x)

private theorem sum_pair [Fintype H] (f : (Bool → H) → ℂ) :
    ∑ x, f x = ∑ a, ∑ b, f (pair a b) := by
  rw [← (Equiv.boolArrowEquivProd H).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem sum_row [Fintype H] (f : (Rep m → H) → ℂ) :
    ∑ x, f x = ∑ a, ∑ b, f (row a b) := by
  rw [← (Equiv.piOptionEquivProd (β := fun _ : Rep m => H)).symm.sum_comp f,
    Fintype.sum_prod_type]
  rfl

private theorem pair_hermitian (n : ℕ) : (ampl pairOp n).IsHermitian := by
  have h : pairOp.IsHermitian := by
    ext x y
    have eq : (fun i => y (!i)) = x ↔ (fun i => x (!i)) = y := by
      constructor <;> intro e <;> rw [← e] <;> simp
    simp [pairOp, eq, eq_comm (a := y), apply_ite (star : ℂ → ℂ)]
  exact (ampl_star pairOp n).symm.trans (congrArg (fun A => ampl A n) h.eq)

private def slice (v : word 3 n → ℂ) (d : word 3 n) : Op (word 3 n) :=
  Matrix.of fun a c => ∑ b, ampl pairOp n (pair a d) (pair c b) * v b

private def reduced (v : word 3 n → ℂ) : Op (word 3 n) :=
  ∑ d, star (v d) • slice v d

private theorem reduced_hermitian (v : word 3 n → ℂ) : (reduced v).IsHermitian := by
  ext x y
  simp only [reduced, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, slice, Matrix.of_apply, Finset.mul_sum, star_sum, star_mul', star_star,
    (pair_hermitian n).apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem pair_test (v : word 3 n → ℂ) :
    test pairOp v = (star v ⬝ᵥ (reduced v *ᵥ v)).re := by
  have he (a b : word 3 n) : repVec v (pair a b) = v b * v a := by
    rw [repVec, Fintype.prod_bool]; rfl
  simp only [test, Matrix.mulVec, dotProduct, sum_pair, Pi.star_apply, he, star_mul',
    reduced, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, slice, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => ?_
  ring

private theorem layer_entry (i : Fin m) (a c : Qut) (x y : Fin m → Qut) :
    layer i (row a x) (row c y) =
      if ∀ j, j ≠ i → x j = y j then pairOp (pair a (x i)) (pair c (y i)) else 0 := by
  have h₀ : row a x = row c y ↔
      pair a (x i) = pair c (y i) ∧ ∀ j, j ≠ i → x j = y j := by
    constructor
    · intro h
      have ha : a = c := congrFun h none
      have hx : x = y := funext fun j => congrFun h (some j)
      simp [ha, hx]
    · rintro ⟨h,hxy⟩
      have ha : a = c := congrFun h false
      have hx : x i = y i := congrFun h true
      have hy : x = y := funext fun j => (eq_or_ne j i).elim (by rintro rfl; exact hx) (hxy j)
      rw [ha, hy]
  have h₁ : exch i (row a x) = row c y ↔
      (fun k => pair a (x i) (!k)) = pair c (y i) ∧ ∀ j, j ≠ i → x j = y j := by
    have he : exch i (row a x) none = x i := by simp [exch]; rfl
    have he' : exch i (row a x) (some i) = a := by simp [exch]; rfl
    have hs (j : Fin m) (hj : j ≠ i) : exch i (row a x) (some j) = x j := by
      rw [exch, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa)]
      rfl
    constructor
    · intro h
      have hc : x i = c := he.symm.trans (congrFun h none)
      have hy : a = y i := he'.symm.trans (congrFun h (some i))
      exact ⟨funext fun k => by cases k; exact hc; exact hy,
        fun j hj => (hs j hj).symm.trans (congrFun h (some j))⟩
    · rintro ⟨h,hxy⟩
      funext j
      cases j with
      | none => exact he.trans (congrFun h false)
      | some j =>
        rcases eq_or_ne j i with rfl|hj
        · exact he'.trans (congrFun h true)
        · exact (hs j hj).trans (hxy j hj)
  by_cases h : ∀ j, j ≠ i → x j = y j
  · simp only [layer, pairOp, Matrix.of_apply, h₀, h₁, iff_true_intro h, and_true, ↓reduceIte]
  · simp only [layer, Matrix.of_apply, h₀, h₁, h, and_false, ↓reduceIte, add_zero]

private theorem row_map {J : Type} (f : H → J) (a : H) (x : Fin m → H) :
    (fun k => f (row a x k)) = row (f a) (fun k => f (x k)) := by
  funext k
  cases k <;> rfl

private theorem pair_map {J : Type} (f : H → J) (a b : H) :
    (fun k => f (pair a b k)) = pair (f a) (f b) := by
  funext k
  cases k <;> rfl

private theorem ampl_layer (i : Fin m) (a c : word 3 n) (x y : Fin m → word 3 n) :
    ampl (layer i) n (row a x) (row c y) =
      if ∀ j, j ≠ i → x j = y j then ampl pairOp n (pair a (x i)) (pair c (y i)) else 0 := by
  induction n with
  | zero =>
    have h (j : Fin m) : x j = y j := Subsingleton.elim (α := Unit) _ _
    simp [h, ampl]
  | succ n ih =>
    have hh : (∀ j, j ≠ i → x j = y j) ↔
        (∀ j, j ≠ i → (x j).1 = (y j).1) ∧ (∀ j, j ≠ i → (x j).2 = (y j).2) := by
      exact ⟨fun h => ⟨fun j hj => congrArg Prod.fst (h j hj), fun j hj => congrArg Prod.snd (h j hj)⟩,
        fun h j hj => Prod.ext (h.1 j hj) (h.2 j hj)⟩
    simp only [ampl, Matrix.of_apply]
    erw [row_map Prod.fst a x, row_map Prod.fst c y, row_map Prod.snd a x, row_map Prod.snd c y,
      pair_map Prod.fst a (x i), pair_map Prod.fst c (y i), pair_map Prod.snd a (x i),
      pair_map Prod.snd c (y i)]
    simp only [layer_entry, ih, hh, ite_mul, mul_ite, zero_mul, mul_zero, ← ite_and]
    exact ite_congr (propext and_comm) (fun _ => rfl) (fun _ => rfl)

private theorem sum_update [Fintype H] [DecidableEq H] (i : Fin m) (x : Fin m → H)
    (f : (Fin m → H) → ℂ) :
    ∑ y, (if ∀ j, j ≠ i → x j = y j then f y else 0) =
      ∑ b, f (Function.update x i b) := by
  classical
  let g (y : Fin m → H) (b : H) := if Function.update x i b = y then f y else 0
  have h (y : Fin m → H) : (if ∀ j, j ≠ i → x j = y j then f y else 0) = ∑ b, g y b := by
    rw [Fintype.sum_eq_single (y i)]
    · have e : Function.update x i (y i) = y ↔ ∀ j, j ≠ i → x j = y j := by
        constructor
        · intro h j hj
          simpa only [Function.update_of_ne hj] using congrFun h j
        · intro h
          funext j
          rcases eq_or_ne j i with rfl|hj
          · simp
          · rw [Function.update_of_ne hj, h j hj]
      simp only [g, e]
    · intro b hb
      refine ite_eq_right fun e => hb ?_
      simpa using congrFun e i
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [g]

private def product (g : H → ℂ) (w : Fin m → H → ℂ) (x : Rep m → H) : ℂ :=
  g (x none) * ∏ i, w i (x (some i))

private theorem prod_except (i : Fin m) (w : Fin m → H → ℂ) (x : Fin m → H)
    (v : H → ℂ) (b : H) :
    ∏ j, Function.update w i v j (Function.update x i b j) =
      v b * ∏ j ∈ Finset.univ.erase i, w j (x j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Expand just the outgoing auxiliary register in the standard basis. -/
private theorem layer_action (i : Fin m) (g v : word 3 n → ℂ) (w : Fin m → word 3 n → ℂ)
    (hi : w i = v) :
    ampl (layer i) n *ᵥ product g w =
      ∑ d, product (slice v d *ᵥ g) (Function.update w i (fun b => if d = b then 1 else 0)) := by
  funext z
  obtain ⟨⟨a,x⟩, rfl⟩ := (Equiv.piOptionEquivProd (β := fun _ : Rep m => word 3 n)).symm.surjective z
  change (_ *ᵥ _) (row a x) = (∑ d, product (slice v d *ᵥ g)
    (Function.update w i (fun b => if d = b then 1 else 0))) (row a x)
  have hp (c : word 3 n) (y : Fin m → word 3 n) (w' : Fin m → word 3 n → ℂ) (g' : word 3 n → ℂ) :
      product g' w' (row c y) = g' c * ∏ j, w' j (y j) := rfl
  have he (c b : word 3 n) :
      product g w (row c (Function.update x i b)) =
        g c * (v b * ∏ j ∈ Finset.univ.erase i, w j (x j)) := by
    rw [hp, ← hi]
    simpa using congrArg (g c * ·) (prod_except i w x (w i) b)
  have hd (d : word 3 n) :
      product (slice v d *ᵥ g) (Function.update w i (fun b => if d = b then 1 else 0)) (row a x) =
      (slice v d *ᵥ g) a * ((if d = x i then 1 else 0) * ∏ j ∈ Finset.univ.erase i, w j (x j)) := by
    rw [hp]
    simpa using congrArg ((slice v d *ᵥ g) a * ·)
      (prod_except i w x (fun b => if d = b then 1 else 0) (x i))
  rw [Matrix.mulVec, dotProduct, sum_row, Finset.sum_apply]
  simp only [ampl_layer, ite_mul, zero_mul, sum_update, Function.update_self, he, hd,
    mul_ite, mul_zero, Fintype.sum_ite_eq', one_mul]
  simp only [Matrix.mulVec, dotProduct, slice, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem overlap_product [Fintype H] (v g : H → ℂ) (w : Fin m → H → ℂ) :
    star (repVec v) ⬝ᵥ product g w =
      (star v ⬝ᵥ g) * ∏ j, (star v ⬝ᵥ w j) := by
  have he (a : H) (x : Fin m → H) : repVec v (row a x) = v a * ∏ j, v (x j) := by
    rw [repVec, Fintype.prod_option]; rfl
  have hp (a : H) (x : Fin m → H) : product g w (row a x) = g a * ∏ j, w j (x j) := rfl
  rw [dotProduct, sum_row]
  simp only [he, hp, Pi.star_apply, star_mul', star_prod, dotProduct, Fintype.prod_sum,
    Finset.sum_mul, Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  ring

private theorem normalized [Fintype H] (v : H → ℂ) (hv : sqLen v = 1) :
    star v ⬝ᵥ v = 1 := by
  apply Complex.ext
  · exact hv
  · exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2.symm

private theorem overlap_update [Fintype H] [DecidableEq H] (v : H → ℂ) (hv : sqLen v = 1)
    (w : Fin m → H → ℂ) (i : Fin m) (hi : w i = v) (d : H) :
    ∏ j, (star v ⬝ᵥ Function.update w i (fun b => if d = b then 1 else 0) j) =
      star (v d) * ∏ j, (star v ⬝ᵥ w j) := by
  have he : star v ⬝ᵥ (fun b => if d = b then 1 else 0) = star (v d) := by
    simp [dotProduct, mul_ite]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, he,
    ← Finset.mul_prod_erase Finset.univ (fun j => star v ⬝ᵥ w j) (Finset.mem_univ i), hi,
    normalized v hv, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Contract the distinct leaves of a star. An already processed leaf can
carry an arbitrary vector, so a basis expansion on the last leaf leaves
the induction hypothesis applicable to all remaining layers. -/
private theorem contract (v : word 3 n → ℂ) (hv : sqLen v = 1) (l : List (Fin m))
    (hl : l.Nodup) (g : word 3 n → ℂ) (w : Fin m → word 3 n → ℂ)
    (hw : ∀ j ∈ l, w j = v) :
    star (repVec v) ⬝ᵥ (ampl (l.map layer).prod n *ᵥ product g w) =
      (star v ⬝ᵥ ((reduced v)^l.length *ᵥ g)) * ∏ j, (star v ⬝ᵥ w j) := by
  induction l using List.reverseRecOn generalizing g w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, ampl_one, Matrix.one_mulVec,
      List.length_nil, pow_zero, overlap_product]
  | append_singleton l i ih =>
    have hi := hw i (by simp)
    obtain ⟨hl,_,hne⟩ := List.nodup_append.mp hl
    have hw' (d : word 3 n) (j : Fin m) (hj : j ∈ l) :
        Function.update w i (fun b => if d = b then 1 else 0) j = v := by
      rw [Function.update_of_ne (hne j hj i (by simp))]
      exact hw j (by simp [hj])
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      ampl_mul, ← Matrix.mulVec_mulVec, layer_action i g v w hi, Matrix.mulVec_sum,
      dotProduct_sum, List.length_append, List.length_singleton, pow_succ]
    simp_rw [fun d => ih hl (slice v d *ᵥ g)
      (Function.update w i (fun b => if d = b then 1 else 0)) (hw' d), overlap_update v hv w i hi]
    simp only [reduced, Matrix.sum_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring

private theorem mixer_test (v : word 3 n → ℂ) (hv : sqLen v = 1) (m : ℕ) :
    test (mixer m) v = (star v ⬝ᵥ ((reduced v)^m *ᵥ v)).re := by
  have h := contract v hv (List.finRange m) (List.nodup_finRange m) v
    (fun _ => v) (fun _ _ => rfl)
  have he : product v (fun _ : Fin m => v) = repVec v := by
    funext x
    rw [repVec, Fintype.prod_option]; rfl
  rw [he, List.length_finRange] at h
  simpa only [test, mixer, normalized v hv, Finset.prod_const_one, mul_one] using
    congrArg Complex.re h

/-- Repeated Cauchy–Schwarz amplifies a pair test to a star of distinct
auxiliaries without assuming positivity of the reduced matrix. -/
theorem amplify_test (p : ℕ) {n : ℕ} (v : word 3 n → ℂ) (hv : sqLen v = 1) :
    (test pairOp v) ^ (2^p : ℕ) ≤ test (mixer (2^p)) v := by
  rw [pair_test, mixer_test v hv]
  exact expectation_iterate v hv (reduced_hermitian v) p

end E17.Refine
