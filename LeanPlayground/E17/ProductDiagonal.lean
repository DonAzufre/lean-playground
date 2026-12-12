module

public import LeanPlayground.E17.Sparse

/-!
# A diagonal bound for a product row against an arbitrary row

On separating the first input pair, the swap term contracts Alice's first
factor into Bob's row. Its expectation against the remaining copies is
nonnegative. Only Alice's row needs to factor over the copies.
-/

@[expose] public noncomputable section
namespace E17.ProductRows
open Matrix
open scoped ComplexOrder

variable {d n : ℕ}

def Factor {d : ℕ} : (n : ℕ) → (word d n → ℂ) → Prop
  | 0, _ => True
  | n+1, a => ∃ (u : Fin d → ℂ) (v : word d n → ℂ),
      Factor n v ∧ ∀ x, a x = u x.1 * v x.2

theorem Factor.one (a : word d 1 → ℂ) : Factor 1 a := by
  refine ⟨fun i => a (i,()), fun _ => 1, trivial, ?_⟩
  rintro ⟨i,⟨⟩⟩
  exact (mul_one _).symm

variable {H : Type} [Fintype H]

private def quad (R : Bi H) (a b : H → ℂ) : ℂ :=
  ∑ x : H × H, ∑ y : H × H, (a x.1 * b x.2) * R x y * star (a y.1 * b y.2)

private theorem quad_nonneg {R : Bi H} (hp : R.PosSemidef) (a b : H → ℂ) :
    0 ≤ (quad R a b).re := by
  have h := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg
    (fun x => star (a x.1 * b x.2)))).1
  simpa only [quad, dotProduct, Matrix.mulVec, Pi.star_apply, star_star,
    Finset.mul_sum, mul_assoc] using h

private theorem sum_pairs (g : (Fin d × H) × (Fin d × H) → ℂ) :
    ∑ x, g x = ∑ z : H × H, ∑ i : Fin d × Fin d, g ((i.1,z.1),(i.2,z.2)) := by
  rw [← (Equiv.prodProdProdComm (Fin d) H (Fin d) H).symm.sum_comp g,
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem head_pair (hd : 2 ≤ d) (i j : Fin d) (f : Fin d × Fin d → ℂ) :
    (d:ℂ) * (d-1) * (∑ y, rho d (i,j) y * f y) = f (i,j) - f (j,i) := by
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h' : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  simp only [rho, Matrix.smul_apply, smul_eq_mul, mul_assoc _ (wedge d _ _),
    ← Finset.mul_sum, mul_inv_cancel_left₀ (mul_ne_zero h h')]
  simp only [wedge, Matrix.of_apply, Fintype.sum_prod_type, sub_mul, ite_mul, one_mul,
    zero_mul, ite_and, Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Fintype.sum_ite_eq]

private def row (u : Fin d → ℂ) (v : H → ℂ) (b : Fin d × H → ℂ)
    (x : H × H) (i : Fin d × Fin d) : ℂ := u i.1 * v x.1 * b (i.2,x.2)

private theorem quad_step (hd : 2 ≤ d) (R : Bi H)
    (u : Fin d → ℂ) (v : H → ℂ) (b : Fin d × H → ℂ) :
    (d:ℂ) * (d-1) * quad (par (rho d) R) (fun x => u x.1 * v x.2) b =
      ((∑ i, ‖u i‖^2 : ℝ) : ℂ) * (∑ j : Fin d, quad R v (fun x => b (j,x))) -
        quad R v (fun x => ∑ i, star (u i) * b (i,x)) := by
  let t (x y : H × H) (i j : Fin d × Fin d) :=
    row u v b x i * R x y * star (row u v b y j)
  have e : quad (par (rho d) R) (fun x => u x.1 * v x.2) b =
      ∑ x, ∑ y, ∑ i, ∑ j, rho d i j * t x y i j := by
    simp only [quad, sum_pairs]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    simp only [par, Matrix.of_apply, t, row]
    ring
  have e' : (d:ℂ) * (d-1) * quad (par (rho d) R) (fun x => u x.1 * v x.2) b =
      ∑ x, ∑ y, ∑ i : Fin d, ∑ j : Fin d, (t x y (i,j) (i,j) - t x y (i,j) (j,i)) := by
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => head_pair hd i j _
  rw [e']
  simp only [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm_cycle, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm_cycle, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [quad, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [t, row, star_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      Complex.star_def]
    ring
  · simp only [quad, star_mul, star_sum, star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [t, row, star_mul]
    ring

/-- The largest diagonal entry after contracting against an arbitrary row
on Bob's side is controlled by the row norms if Alice's row factors. -/
theorem diagonal (hd : 2 ≤ d) {a b : word d n → ℂ} (ha : Factor n a) :
    volume d n * (∑ x : word d n × word d n, ∑ y : word d n × word d n,
      (a x.1 * b x.2) * copies d n x y * star (a y.1 * b y.2)).re ≤
      (∑ i, ‖a i‖^2) * (∑ i, ‖b i‖^2) := by
  change volume d n * (quad (copies d n) a b).re ≤ _
  induction n with
  | zero =>
    change volume d 0 * (quad trivialPair (a : Unit → ℂ) b).re ≤
      (∑ i : Unit, ‖a i‖^2) * (∑ i : Unit, ‖b i‖^2)
    simp only [volume, pow_zero, one_mul, quad, Fintype.sum_prod_type, Fintype.sum_unique, trivialPair,
      Matrix.one_apply_eq, mul_one, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, norm_mul, mul_pow, le_refl]
  | succ n ih =>
    obtain ⟨u,v,hv,h⟩ := ha
    change volume d (n+1) * (quad (par (rho d) (copies d n))
      (a : Fin d × word d n → ℂ) b).re ≤
      (∑ i : Fin d × word d n, ‖a i‖^2) * (∑ i : Fin d × word d n, ‖b i‖^2)
    rw [show a = fun x : Fin d × word d n => u x.1 * v x.2 from funext h]
    have he := congrArg Complex.re (quad_step hd (copies d n) u v b)
    have ec : (d:ℂ)*(d-1) = (((d:ℝ)*(d-1):ℝ):ℂ) := by push_cast; rfl
    rw [ec, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum] at he
    have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
    have hvol : 0 ≤ volume d n := pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) _
    rw [show volume d (n+1) = volume d n * ((d:ℝ)*(d-1)) from pow_succ _ _,
      mul_assoc, he]
    refine (mul_le_mul_of_nonneg_left
      (sub_le_self _ (quad_nonneg (copies_state hd n).1 _ _)) hvol).trans ?_
    simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [mul_left_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => ih (b := fun x => b (j,x)) hv

end E17.ProductRows
