module

public import LeanPlayground.E17.BoxBasic

/-!
# A complete one-site box instrument

Alice selects one of the cyclic translates of the first c symbols,
weighted so that the effects sum to the identity. Bob projects onto that
translate and reports success, or reports a single excluded coordinate.
On success the pair is exactly the c-dimensional antisymmetric state.
-/

@[expose] public noncomputable section
namespace E17.Box

open Matrix
open scoped Classical ComplexOrder

variable {d c : ℕ}

private def shifted [NeZero d] (hd : c ≤ d) (i : Fin d) : Fin c ↪ Fin d :=
  (Fin.castLEEmb hd).trans (Equiv.addRight i).toEmbedding

private def projection (f : Fin c ↪ Fin d) : Matrix (Fin c) (Fin d) ℂ :=
  Matrix.of fun a x => if f a = x then 1 else 0

private theorem sum_projections [NeZero d] (hd : c ≤ d) :
    ∑ i, (projection (shifted hd i))ᴴ * projection (shifted hd i) =
      (c : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext x y
  have he (a : Fin c) :
      ∑ i, star (projection (shifted hd i) a x) * projection (shifted hd i) a y =
        if x = y then 1 else 0 := by
    have e := Equiv.sum_comp (Equiv.addLeft (Fin.castLE hd a)) (fun z =>
      star (if z = x then (1 : ℂ) else 0) * (if z = y then 1 else 0))
    refine e.trans ?_
    simp [apply_ite (star : ℂ → ℂ), eq_comm (a := y) (b := x)]
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp only [he]
  simp [Complex.real_smul]

private def respond (hc : 2 ≤ c) (f : Fin c ↪ Fin d) :
    Option (Fin d) → Matrix (Fin c) (Fin d) ℂ
  | none => projection f
  | some z => Matrix.of fun a x =>
    if z = x then if x ∈ Set.range f then 0 else if a = ⟨0, by omega⟩ then 1 else 0 else 0

private theorem respond_complete (hc : 2 ≤ c) (f : Fin c ↪ Fin d) :
    Complete (respond hc f) := by
  unfold Complete
  rw [Fintype.sum_option]
  ext x y
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply]
  by_cases hx : x ∈ Set.range f
  · obtain ⟨a, ha⟩ := hx
    subst x
    simp [Matrix.mul_apply, respond, projection, apply_ite (star : ℂ → ℂ)]
    rw [Fintype.sum_eq_single a]
    · simp
    · intro b hb; simp [hb]
  · have hne (a : Fin c) : f a ≠ x := fun e => hx ⟨a,e⟩
    simp [Matrix.mul_apply, respond, projection, hne, apply_ite (star : ℂ → ℂ), mul_ite]
    by_cases hxy : x = y
    · subst y
      simp [hne]
    · simp [hxy, Ne.symm hxy]

private theorem success (hc : 2 ≤ c) (hd : c ≤ d) (f : Fin c ↪ Fin d) :
    act (Real.sqrt (c:ℝ)⁻¹ • projection f) (projection f) (rho d) =
      ((((c:ℝ)-1)/(d-1))/d) • rho c := by
  have hr : Real.sqrt (c:ℝ)⁻¹ * Real.sqrt (c:ℝ)⁻¹ = (c:ℝ)⁻¹ :=
    Real.mul_self_sqrt (by positivity)
  have he (x y : Fin c × Fin c) : act (projection f) (projection f) (rho d) x y =
      rho d (f x.1, f x.2) (f y.1, f y.2) := by
    simp [act, Matrix.mul_apply, Fintype.sum_prod_type, projection,
      mul_ite, ite_mul, apply_ite (star : ℂ → ℂ)]
  have hc' : (2:ℝ) ≤ c := by exact_mod_cast hc
  have hd' : (c:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : 0 < (c:ℝ) := by linarith
  have h₂ : 0 < (d:ℝ) := by linarith
  have h₃ : 0 < (c:ℝ)-1 := by linarith
  have h₄ : 0 < (d:ℝ)-1 := by linarith
  have ht : (c:ℝ)⁻¹ * ((d:ℝ)*(d-1))⁻¹ = (((c:ℝ)-1)/(d-1)/d) * ((c:ℝ)*(c-1))⁻¹ := by
    field_simp
  have hh : act (Real.sqrt (c:ℝ)⁻¹ • projection f) (projection f) (rho d) =
      (c:ℝ)⁻¹ • act (projection f) (projection f) (rho d) := by
    simp only [act, Matrix.kronecker, Matrix.smul_kronecker, Matrix.conjTranspose_smul,
      star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr]
  ext x y
  rw [hh, Matrix.smul_apply, he]
  have ht' := congrArg Complex.ofReal ht
  push_cast at ht'
  simp only [rho, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc, wedge, Matrix.of_apply,
    EmbeddingLike.apply_eq_iff_eq]
  push_cast
  rw [ht']

theorem single_raw (hc : 2 ≤ c) (hd : c ≤ d) :
    ∃ (A : Fin d → Matrix (Fin c) (Fin d) ℂ)
      (B : Fin d → Option (Fin d) → Matrix (Fin c) (Fin d) ℂ),
      Complete A ∧ (∀ i, Complete (B i)) ∧
      (∀ i, ∃ f : Fin c ↪ Fin d, ∀ a x, x ∉ Set.range f → A i a x = 0) ∧
      ∀ i, act (A i) (B i none) (rho d) = ((((c:ℝ)-1)/(d-1))/d) • rho c := by
  have : NeZero d := ⟨by omega⟩
  let r := Real.sqrt (c:ℝ)⁻¹
  refine ⟨fun i => r • projection (shifted hd i), fun i => respond hc (shifted hd i),
    ?_, fun i => respond_complete hc _, fun i => ⟨shifted hd i, ?_⟩, fun i => success hc hd _⟩
  · have hr : r*r = (c:ℝ)⁻¹ := Real.mul_self_sqrt (by positivity)
    have hn : (c:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Complete, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hr, ← Finset.smul_sum, sum_projections, inv_mul_cancel₀ hn,
      one_smul]
  · intro a x hx
    have hn : shifted hd i a ≠ x := fun h => hx ⟨a,h⟩
    simp [projection, hn]

/-- Both branches may use the untouched register T. The continuation on
success sees an exact c-dimensional pair. Every failure discards the site. -/
theorem single (hc : 2 ≤ c) (hd : c < d) :
    ∃ (I L : Type) (_ : Fintype I) (_ : Fintype L) (A : I → Matrix (Fin c) (Fin d) ℂ)
      (B : I → L → Matrix (Fin c) (Fin d) ℂ),
      Complete A ∧ (∀ i, Complete (B i)) ∧
      (∀ i, ∃ f : Fin c ↪ Fin d, ∀ a x, x ∉ Set.range f → A i a x = 0) ∧
      ∀ {H : Type} [Fintype H] [DecidableEq H] {T : Bi H} {k : ℕ} {u v : ℝ},
        Score k (par (rho c) T) u → Score k T v → ∃ t : I → L → ℝ,
        (∀ i j, Score k (par (act (A i) (B i j) (rho d)) T) (t i j)) ∧
        (∑ i, ∑ j, t i j) = ((c:ℝ)-1)/(d-1) * u + (1 - ((c:ℝ)-1)/(d-1)) * v := by
  obtain ⟨A, B, ha, hb, hbox, hgood⟩ := single_raw hc hd.le
  refine ⟨Fin d, Option (Fin d), inferInstance, inferInstance, A, B, ha, hb, hbox, ?_⟩
  intro H _ _ T k u v hu hv
  let p := ((c:ℝ)-1)/(d-1)
  let t (i : Fin d) (j : Option (Fin d)) :=
    (act (A i) (B i j) (rho d)).trace.re * v + if j = none then p/d*(u-v) else 0
  refine ⟨t, ?_, ?_⟩
  · intro i j
    cases j with
    | none =>
      have he (a : ℝ) : par (a • rho c) T = a • par (rho c) T := by
        ext x y
        simp only [par, Matrix.of_apply, Matrix.smul_apply, smul_mul_assoc]
      simp only [t, hgood, he, Matrix.trace_smul, trace_rho hc, Complex.smul_re,
        Complex.one_re, smul_eq_mul, ↓reduceIte]
      convert hu.scale (p/d) using 1
      ring
    | some j =>
      simp only [t, reduceCtorEq, ↓reduceIte, add_zero]
      exact hv.discard _ ((rho_psd (d := d) (by omega)).mul_mul_conjTranspose_same
        (Matrix.kronecker (A i) (B i (some j)))).isHermitian
  · have htr := congrArg Complex.re (sum_trace_act ha hb (rho d))
    simp only [Complex.re_sum, trace_rho (show 2 ≤ d by omega), Complex.one_re] at htr
    have hn : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [t, Finset.sum_add_distrib, ← Finset.sum_mul, htr, Fintype.sum_ite_eq',
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn]
    unfold p
    ring

end E17.Box
