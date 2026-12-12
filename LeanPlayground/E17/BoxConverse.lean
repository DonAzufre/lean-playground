module

public import LeanPlayground.E17.BoxFilter
public import LeanPlayground.E17.BoxAverage
public import LeanPlayground.E17.BoxStep
public import LeanPlayground.E17.BoxReindex

/-!
# Any continuation bound lifts to a binomial average

Reorder the retained pairs to the right after each split. The unrestricted
bound on those pairs enters only in the zero case. No structure on the
joint first filter beyond its column support is used.
-/
@[expose] public noncomputable section
namespace E17.Box

private theorem aux {c d k : ℕ} (hc : 2 ≤ c) (hd : c ≤ d) {v : ℕ → ℝ}
    (hv : ∀ j, Bound k (copies c j) (fun _ => True) (v j))
    (n j : ℕ) (f : BoxLabels d c n) :
    Bound k (par (copies d n) (copies c j)) (fun x => inside n f x.1)
      (average (((c:ℝ)-1)/(d-1)) v n j) := by
  induction n generalizing j with
  | zero =>
    rw [average]
    let e : word c j ≃ (Unit × word c j) :=
      ⟨fun x => ((),x), Prod.snd, fun _ => rfl, fun _ => rfl⟩
    refine fun {_ _} [_] [_] [_] => Bound.reindex (S := par (copies d 0) (copies c j))
      (T' := fun _ => True) (hv j) e ?_ (fun _ => Iff.rfl)
    intro x y
    exact (one_mul _).symm
  | succ n ih =>
    let u : Fin c ↪ Fin d := f.1
    let g : BoxLabels d c n := f.2
    let e : (word d n × Fin c × word c j) ≃ (Fin c × word d n × word c j) :=
      ⟨fun x => (x.2.1,x.1,x.2.2), fun x => (x.2.1,x.1,x.2.2), fun _ => rfl, fun _ => rfl⟩
    have yes : Bound k (par (rho c) (par (copies d n) (copies c j)))
        (fun x => inside n g x.2.1) (average (((c:ℝ)-1)/(d-1)) v n (j+1)) := by
      refine fun {_ _} [_] [_] [_] => Bound.reindex (S := par (rho c) (par (copies d n) (copies c j)))
        (T' := fun x => inside n g x.2.1) (ih (j+1) g) e ?_ (fun _ => Iff.rfl)
      intro x y
      exact mul_left_comm _ _ _
    rw [average]
    refine fun {_ _} [_] [_] [_] => Bound.reindex (S := par (copies d (n+1)) (copies c j))
      (T' := fun x => inside (n+1) f x.1) (Bound.step hc hd u yes (ih j g))
      (Equiv.prodAssoc (Fin d) (word d n) (word c j)).symm ?_ (fun _ => Iff.rfl)
    intro x y
    exact (mul_assoc _ _ _).symm

/-- A bound for one first outcome with Bob's entire response tree.
The other outcomes need not obey the support restriction. -/
theorem filter_average {d c n k : ℕ} (hc : 2 ≤ c) (hd : c ≤ d) {v : ℕ → ℝ}
    (hv : ∀ j, Bound k (copies c j) (fun _ => True) (v j)) (f : BoxLabels d c n) :
    Bound k (copies d n) (inside n f) (average (((c:ℝ)-1)/(d-1)) v n 0) := by
  let e : (word d n × Unit) ≃ word d n :=
    ⟨Prod.fst, fun x => (x,()), fun _ => rfl, fun _ => rfl⟩
  refine fun {_ _} [_] [_] [_] => Bound.reindex (S := copies d n) (T' := inside n f)
    (aux hc hd hv n 0 f) e ?_ (fun _ => Iff.rfl)
  intro x y
  exact mul_one _

theorem Front.average_bound {d c n k : ℕ} (hc : 2 ≤ c) (hd : c ≤ d)
    {s : ℝ} (h : Front d c n k s) {v : ℕ → ℝ}
    (hv : ∀ j, Bound k (copies c j) (fun _ => True) (v j)) :
    s ≤ average (((c:ℝ)-1)/(d-1)) v n 0 := by
  obtain ⟨J,I,L,_,_,_,_,A,B,t,ha,hb,hf,ht,rfl⟩ := h
  let b := average (((c:ℝ)-1)/(d-1)) v n 0
  have hx (i : I) : ∑ l, t i l ≤ b * hs2 (A i) / (Fintype.card (word d n) : ℝ) := by
    obtain ⟨f,hf⟩ := hf i
    exact filter_average hc hd hv f (A i) (B i) hf (hb i) _ (ht i)
  apply le_trans (Finset.sum_le_sum fun i _ => hx i)
  have hp : 0 < d := by omega
  have hn : (Fintype.card (word d n) : ℝ) ≠ 0 := by rw [word_card]; positivity
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, total_hs2 ha,
    mul_assoc b, mul_inv_cancel₀ hn, mul_one]
  exact le_rfl

theorem Front.average_le {d c n k : ℕ} (hc : 2 ≤ c) (hd : c ≤ d)
    {s : ℝ} (h : Front d c n k s) {v : ℕ → ℝ}
    (hv : ∀ j t, Score k (copies c j) t → t ≤ v j) :
    s ≤ average (((c:ℝ)-1)/(d-1)) v n 0 := by
  apply Front.average_bound hc hd h
  intro j J L _ _ _ A B _ hb t ht
  rw [word_card, Nat.cast_pow]
  exact filter_bound hc (hv j) A B hb t ht

end E17.Box
