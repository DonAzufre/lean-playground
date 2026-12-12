module

public import LeanPlayground.E17.Instrument
public import LeanPlayground.E17.Transport
public import LeanPlayground.E17.Discard
public import LeanPlayground.E17.Tensor

/-!
# Adaptive two-way protocols

A node consists of a local instrument on Alice's register, its public label,
a local instrument chosen by Bob after hearing the label, and his public reply.
The continuation may depend on both labels. Single-outcome identity operations
allow either party to act alone. All scores use unnormalised input matrices:
the probability of a branch is already in its trace. The score at the root
divided by 2^k is a lower bound on the squared fidelity with k Bell pairs.
-/
@[expose] public noncomputable section

namespace E17
open Matrix
open scoped ComplexOrder

inductive Score (k : ℕ) :
    {H : Type} → [Fintype H] → [DecidableEq H] → Bi H → ℝ → Prop where
  | done {H : Type} [Fintype H] [DecidableEq H] (R : Bi H)
      (size : Fintype.card H = 2 ^ k) : Score k R (overlap R)
  | giveUp {H : Type} [Fintype H] [DecidableEq H] (R : Bi H) : Score k R 0
  | round {H J I L : Type} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
      [Fintype I] [Fintype L] {R : Bi H} {A : I → Matrix J H ℂ}
      {B : I → L → Matrix J H ℂ} {s : I → L → ℝ}
      (ha : Complete A) (hb : ∀ i, Complete (B i))
      (next : ∀ i j, Score k (act (A i) (B i j) R) (s i j)) :
      Score k R (∑ i, ∑ j, s i j)

variable {H J : Type} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
  {R : Bi H} {s : ℝ} {k : ℕ}

/-- Every round is a sum of unnormalised branches. -/
theorem Score.scale (h : Score k R s) (c : ℝ) : Score k (c • R) (c * s) := by
  induction h with
  | done R size => rw [← overlap_smul]; exact .done _ size
  | giveUp => rw [mul_zero]; exact .giveUp _
  | @round _ _ I L _ _ _ _ _ _ R A B f ha hb _ ih =>
    simp only [Finset.mul_sum]
    apply Score.round (A := A) (B := B) (s := fun i j => c * f i j) ha hb
    intro i j
    simpa only [act, Matrix.mul_smul, Matrix.smul_mul] using ih i j

theorem Score.localMap {A B : Matrix J H ℂ} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (h : Score k (act A B R) s) : Score k R s := by
  simpa using Score.round (R := R) (s := fun (_ _ : Unit) => s) (B := fun _ _ => B)
    ((complete_single A).mpr ha) (fun _ => (complete_single B).mpr hb) (fun _ _ => h)

theorem Score.reindex (e : H ≃ J) {T : Bi J}
    (he : ∀ x y : J × J, R (e.symm x.1,e.symm x.2) (e.symm y.1,e.symm y.2) = T x y)
    (h : Score k T s) : Score k R s := by
  apply Score.localMap (relabel_complete e) (relabel_complete e)
  have eq : act (relabel e) (relabel e) R = T := by
    ext x y
    rw [relabel_act, he]
  rwa [eq]

theorem Score.discard (h : Score k R s) (T : Bi J) (ht : T.IsHermitian) :
    Score k (par T R) (T.trace.re * s) := by
  have hs : T.trace.re * s = ∑ i : J, ∑ j : J, (T (i,j) (i,j)).re * s := by
    simp only [trace, diag_apply, Fintype.sum_prod_type, Complex.re_sum, Finset.sum_mul]
  rw [hs]
  apply Score.round (A := dropLeft H) (B := fun _ => dropLeft H)
    (s := fun i j => (T (i,j) (i,j)).re * s) (drop_complete J H) (fun _ => drop_complete J H)
  intro i j
  rw [drop_act]
  have he : ((T (i,j) (i,j)).re : ℂ) = T (i,j) (i,j) := by
    have hz := congrArg Complex.im (ht.apply (i,j) (i,j))
    simp only [Complex.star_def, Complex.conj_im] at hz
    apply Complex.ext <;> simp
    linarith
  simpa only [← Complex.coe_smul, he] using h.scale (T (i,j) (i,j)).re

/-- A positive-minus-positive decomposition of the partial transpose supplies
a budget that is preserved on average through every internal node. -/
theorem Score.bound (h : Score k R s) {P N : Bi H}
    (hp : P.PosSemidef) (hn : N.PosSemidef) (he : pt R = P - N) :
    s ≤ P.trace.re + N.trace.re := by
  induction h with
  | done => exact overlap_le hp hn he
  | giveUp =>
    exact add_nonneg (Complex.nonneg_iff.mp hp.trace_nonneg).1
      (Complex.nonneg_iff.mp hn.trace_nonneg).1
  | @round H J I L _ _ _ _ _ _ R A B f ha hb _ ih =>
    let C := fun i j => (B i j).map (star : ℂ → ℂ)
    have hc : ∀ i, Complete (C i) := fun i => (hb i).conj
    have eq (i : I) (j : L) :
        pt (act (A i) (B i j) R) = act (A i) (C i j) P - act (A i) (C i j) N := by
      rw [pt_act, he]
      simp only [act, C, Matrix.mul_sub, Matrix.sub_mul]
    have hbnd (i : I) (j : L) := ih i j
      (hp.mul_mul_conjTranspose_same (Matrix.kronecker (A i) (C i j)))
      (hn.mul_mul_conjTranspose_same (Matrix.kronecker (A i) (C i j))) (eq i j)
    rw [← sum_trace_act ha hc P, ← sum_trace_act ha hc N]
    simp only [Complex.re_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbnd i j

end E17
