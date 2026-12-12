module

public import LeanPlayground.A36.Balance

/-!
# Preserving all valuation levels

For residue characteristic zero, each closed valuation ball about zero
is a rational vector space. Average a projection onto the ball over
the group of roots of unity. The resulting map commutes with the
Fourier matrix, and its quotient by the input detects membership in
the ball after reduction. Applying the reciprocal pairing shows that
the two valuation distributions agree.
-/

@[expose] public section

namespace A36.Balance

open IsLocalRing Finset

variable (V : ValuationSubring ℂ) [CharZero (ResidueField V)]

private theorem rat_le (q : ℚ) : V.valuation (q : ℂ) ≤ 1 := by
  have hd : IsUnit (q.den : V) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast]
    exact Nat.cast_ne_zero.mpr q.den_ne_zero
  have he : V.valuation (q.den : ℂ) = 1 := (V.valuation_eq_one_iff _).mp hd
  rw [Rat.cast_def, Valuation.map_div, he, div_one]
  exact V.valuation_le_one (q.num : V)

private theorem ball_projection (x : ℂ) :
    ∃ s : ℂ →+ ℂ, (∀ a, V.valuation (s a) ≤ V.valuation x) ∧
      ∀ a, V.valuation a ≤ V.valuation x → s a = a := by
  let S : Submodule ℚ ℂ :=
    { carrier := {a | V.valuation a ≤ V.valuation x}
      zero_mem' := by
        change V.valuation (0 : ℂ) ≤ V.valuation x
        rw [map_zero]
        exact zero_le
      add_mem' := by
        intro a b ha hb
        change V.valuation (a + b) ≤ V.valuation x
        exact (V.valuation.map_add a b).trans (max_le ha hb)
      smul_mem' := by
        intro q a ha
        change V.valuation (q • a) ≤ V.valuation x
        rw [Rat.smul_def, map_mul]
        exact (mul_le_mul_of_nonneg_right (rat_le V q) zero_le).trans (by rwa [one_mul]) }
  obtain ⟨T, h⟩ := S.exists_isCompl
  exact ⟨(S.projection T h).toAddMonoidHom, Submodule.projection_apply_mem h,
    fun _ ha => Submodule.projection_apply_of_mem_left h ha⟩

/-- Summing the conjugates of a projection multiplies it by the group
order on the ball and makes the result equivariant under each root. -/
private theorem ball_average (x : ℂ) (n : ℕ) (hn : 0 < n) :
    ∃ (c : ℕ) (L : ℂ →+ ℂ), c ≠ 0 ∧
      (∀ a, V.valuation (L a) ≤ V.valuation x) ∧
      (∀ a, V.valuation a ≤ V.valuation x → L a = (c : ℂ) * a) ∧
      ∀ a : ℂ, a ^ n = 1 → ∀ t, L (a * t) = a * L t := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let G := rootsOfUnity n ℂ
  let _ : Fintype G := Fintype.ofFinite _
  have hroot (u : G) : V.valuation (↑u.val : ℂ) = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hn.ne').mp
    rw [← map_pow, (mem_rootsOfUnity' n _).mp u.prop, map_one]
  obtain ⟨s, hs, hs'⟩ := ball_projection V x
  let L : ℂ →+ ℂ :=
    { toFun := fun a => ∑ u : G, (↑u.val⁻¹ : ℂ) * s (u.val * a)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib] }
  have hL (a) : L a = ∑ u : G, (↑u.val⁻¹ : ℂ) * s (u.val * a) := rfl
  refine ⟨Fintype.card G, L, Fintype.card_pos.ne', fun a => ?_, fun a ha => ?_, ?_⟩
  · rw [hL]
    refine V.valuation.map_sum_le fun u _ => ?_
    have hi : V.valuation (↑u.val⁻¹ : ℂ) = 1 := hroot u⁻¹
    rw [map_mul, hi, one_mul]
    exact hs _
  · have h (u : G) : (↑u.val⁻¹ : ℂ) * s (u.val * a) = a := by
      have hu : V.valuation ((↑u.val : ℂ) * a) ≤ V.valuation x := by
        rwa [map_mul, hroot, one_mul]
      rw [hs' _ hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hL, sum_congr rfl (fun u _ => h u), sum_const, card_univ, nsmul_eq_mul]
  · intro a ha t
    let b : G := rootsOfUnity.mkOfPowEq a ha
    rw [hL, hL, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight b) _ _ fun u => ?_
    have he : (↑b.val : ℂ) = a := rfl
    change (↑u.val⁻¹ : ℂ) * s (u.val * (a * t)) =
      a * ((↑(u.val * b.val)⁻¹ : ℂ) * s ((↑(u.val * b.val) : ℂ) * t))
    rw [← he, ← mul_assoc, ← Units.val_mul, ← mul_assoc, mul_inv_rev,
      Units.val_mul b.val⁻¹ u.val⁻¹, ← mul_assoc, Units.mul_inv, one_mul]

omit [CharZero (ResidueField V)] in
private theorem count_ball {ι : Type*} [Fintype ι] (x : ℂ) (c : ℕ) (L : ℂ →+ ℂ)
    (hle : ∀ a, V.valuation (L a) ≤ V.valuation x)
    (hid : ∀ a, V.valuation a ≤ V.valuation x → L a = (c : ℂ) * a)
    (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) :
    ∃ t : V, (t : ℂ) = ∑ i, L (z i) / z i ∧
      residue V t = (#{i | V.valuation (z i) ≤ V.valuation x} : ResidueField V) * c := by
  have aux (a : ℂ) (ha : a ≠ 0) :
      ∃ t : V, (t : ℂ) = L a / a ∧
        residue V t = if V.valuation a ≤ V.valuation x then (c : ResidueField V) else 0 := by
    by_cases h : V.valuation a ≤ V.valuation x
    · refine ⟨c, ?_, ?_⟩
      · rw [hid _ h, mul_div_cancel_right₀ _ ha, SubringClass.coe_natCast]
      · rw [ite_eq_left h, map_natCast]
    · have hlt : V.valuation (L a / a) < 1 := by
        rw [Valuation.map_div, div_lt_one₀ (V.valuation.pos_iff.mpr ha)]
        exact (hle a).trans_lt (lt_of_not_ge h)
      refine ⟨⟨_, (V.valuation_le_one_iff _).mp hlt.le⟩, rfl, ?_⟩
      rw [ite_eq_right h, residue_eq_zero_iff, V.valuation_lt_one_iff]
      exact hlt
  choose t ht hr using fun i => aux (z i) (hz i)
  refine ⟨∑ i, t i, ?_, ?_⟩
  · change V.subtype _ = _
    rw [map_sum]
    exact sum_congr rfl fun i _ => ht i
  · rw [map_sum]
    simp_rw [hr]
    rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- With a characteristic-zero residue field, the reciprocal pairing
forces the input and output vectors to have the same number of entries
in each closed ball about zero. -/
theorem allLevels {ι : Type*} [Fintype ι] (V : ValuationSubring ℂ)
    [CharZero (ResidueField V)] (z : ι → ℂ) (hz : ∀ i, z i ≠ 0)
    (M : ι → ι → ℂ) (n : ℕ) (hn : 0 < n) (hm : ∀ i j, M i j ^ n = 1)
    (hw : ∀ i, (∑ j, M i j * z j) ≠ 0)
    (hpair : ∀ v : ι → ℂ, ∑ i, v i / z i =
      ∑ i, (∑ j, M i j * v j) / (∑ j, M i j * z j)) (x : ℂ) :
    #{i | V.valuation (z i) ≤ V.valuation x} =
      #{i | V.valuation (∑ j, M i j * z j) ≤ V.valuation x} := by
  obtain ⟨c, L, hc, hle, hid, hM⟩ := ball_average V x n hn
  let w := fun i => ∑ j, M i j * z j
  have hwL (i) : L (w i) = ∑ j, M i j * L (z j) := by
    dsimp only [w]
    rw [map_sum]
    exact sum_congr rfl fun j _ => hM _ (hm i j) _
  obtain ⟨a, ha, hca⟩ := count_ball V x c L hle hid z hz
  obtain ⟨b, hb, hcb⟩ := count_ball V x c L hle hid w hw
  have hab : a = b := by
    apply V.subtype_injective
    change (a : ℂ) = (b : ℂ)
    rw [ha, hb, hpair]
    exact sum_congr rfl fun i _ => congrArg (· / w i) (hwL i).symm
  rw [hab, hcb] at hca
  exact Nat.cast_injective (R := ResidueField V)
    (mul_right_cancel₀ (Nat.cast_ne_zero.mpr hc) hca.symm)

end A36.Balance
