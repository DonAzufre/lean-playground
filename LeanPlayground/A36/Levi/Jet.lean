module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Second derivatives on a pair of real curves

A jet records the first and second derivatives at zero. For a pair of
curves we will only use the sum of the second derivatives. This gives
the trace condition at a minimum without constructing a complex chart.
-/

@[expose] public noncomputable section

namespace A36.Levi

open Filter Topology Finset

def Jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (v w : E) : Prop :=
  ∃ g : ℝ → E, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t) ∧ g 0 = v ∧ HasDerivAt g w 0

namespace Jet

theorem nonneg {f : ℝ → ℝ} {v w : ℝ} (h : Jet f v w) (hm : IsLocalMin f 0) : 0 ≤ w := by
  obtain ⟨g,hg,_,hg'⟩ := h
  have hd : deriv f =ᶠ[𝓝 (0:ℝ)] g := hg.mono fun _ ht => ht.deriv
  have he : deriv (deriv f) 0 = w := hd.deriv_eq.trans hg'.deriv
  by_contra! hn
  have hM := isLocalMax_of_deriv_deriv_neg (he.trans_lt hn) hm.deriv_eq_zero
    hg.self_of_nhds.continuousAt
  have hc : f =ᶠ[𝓝 (0:ℝ)] (fun _ => f 0) :=
    (hm.and hM).mono fun _ ht => le_antisymm ht.2 ht.1
  rw [hc.deriv.deriv_eq] at he
  simp at he
  exact hn.ne he.symm

variable {f g : ℝ → ℝ} {a b c d : ℝ}

theorem add (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => f t + g t) (a+c) (b+d) := by
  obtain ⟨p,hp,rfl,hp'⟩ := hf
  obtain ⟨q,hq,rfl,hq'⟩ := hg
  exact ⟨p+q,(hp.and hq).mono fun _ ht => ht.1.add ht.2,rfl,hp'.add hq'⟩

theorem sub (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => f t - g t) (a-c) (b-d) := by
  obtain ⟨p,hp,rfl,hp'⟩ := hf
  obtain ⟨q,hq,rfl,hq'⟩ := hg
  exact ⟨p-q,(hp.and hq).mono fun _ ht => ht.1.sub ht.2,rfl,hp'.sub hq'⟩

theorem scale (hf : Jet f a b) (k : ℝ) :
    Jet (fun t => k*f t) (k*a) (k*b) := by
  obtain ⟨p,hp,rfl,hp'⟩ := hf
  exact ⟨fun t => k*p t,hp.mono fun _ ht => ht.const_mul k,rfl,hp'.const_mul k⟩

theorem sq (hf : Jet f a b) :
    Jet (fun t => f t ^ 2) (2*f 0*a) (2*a^2+2*f 0*b) := by
  obtain ⟨p,hp,rfl,hp'⟩ := hf
  refine ⟨fun t => 2*f t*p t, ?_, rfl, ?_⟩
  · filter_upwards [hp] with t ht
    simp only [pow_two]
    convert ht.fun_mul ht using 1
    ring
  · convert (hp.self_of_nhds.const_mul 2).fun_mul hp' using 1
    ring

theorem sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} {a b : ι → ℝ}
    (hf : ∀ i, Jet (f i) (a i) (b i)) :
    Jet (fun t => ∑ i, f i t) (∑ i, a i) (∑ i, b i) := by
  unfold Jet at hf
  choose g hg h0 hd using hf
  refine ⟨fun t => ∑ i, g i t, ?_,sum_congr rfl (fun i _ => h0 i),
    HasDerivAt.fun_sum fun i _ => hd i⟩
  filter_upwards [eventually_all.mpr hg] with t ht
  exact HasDerivAt.fun_sum fun i _ => ht i

end Jet

/-- The real velocities on the two curves are the real parts of `v` and `I*v`.
The sum of the accelerations is zero. -/
def HarmonicPair (f g : ℝ → ℝ) (v : ℂ) : Prop :=
  ∃ b : ℝ, Jet f v.re b ∧ Jet g (-v.im) (-b)

/-- Only the sum of the two second derivatives is prescribed. -/
def Trace (f g : ℝ → ℝ) (k : ℝ) : Prop :=
  ∃ a b c d, Jet f a b ∧ Jet g c d ∧ b + d = k

namespace Trace

variable {f g p q : ℝ → ℝ} {a b : ℝ}

theorem nonneg (h : Trace f g a) (hf : IsLocalMin f 0) (hg : IsLocalMin g 0) : 0 ≤ a := by
  obtain ⟨_,_,_,_,h₁,h₂,rfl⟩ := h
  exact add_nonneg (h₁.nonneg hf) (h₂.nonneg hg)

theorem add (h : Trace f g a) (h' : Trace p q b) :
    Trace (fun t => f t + p t) (fun t => g t + q t) (a+b) := by
  obtain ⟨_,_,_,_,h₁,h₂,rfl⟩ := h
  obtain ⟨_,_,_,_,h₃,h₄,rfl⟩ := h'
  exact ⟨_,_,_,_,h₁.add h₃,h₂.add h₄,by ring⟩

theorem scale (h : Trace f g a) (k : ℝ) :
    Trace (fun t => k*f t) (fun t => k*g t) (k*a) := by
  obtain ⟨_,_,_,_,h₁,h₂,rfl⟩ := h
  exact ⟨_,_,_,_,h₁.scale k,h₂.scale k,by ring⟩

theorem sum {ι : Type} [Fintype ι] {f g : ι → ℝ → ℝ} {k : ι → ℝ}
    (h : ∀ i, Trace (f i) (g i) (k i)) :
    Trace (fun t => ∑ i, f i t) (fun t => ∑ i, g i t) (∑ i, k i) := by
  unfold Trace at h
  choose a b c d hf hg he using h
  exact ⟨_,_,_,_,Jet.sum hf,Jet.sum hg,by rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => he i⟩

end Trace

namespace HarmonicPair

variable {f g p q : ℝ → ℝ} {v w : ℂ}

theorem sub (h : HarmonicPair f g v) (h' : HarmonicPair p q w) :
    HarmonicPair (fun t => f t - p t) (fun t => g t - q t) (v-w) := by
  obtain ⟨b,h₁,h₂⟩ := h
  obtain ⟨d,h₃,h₄⟩ := h'
  exact ⟨b-d,h₁.sub h₃,by simpa only [Complex.sub_im, neg_sub', sub_neg_eq_add, add_comm] using h₂.sub h₄⟩

theorem scale (h : HarmonicPair f g v) (k : ℝ) :
    HarmonicPair (fun t => k*f t) (fun t => k*g t) (k*v) := by
  obtain ⟨b,h₁,h₂⟩ := h
  exact ⟨k*b,by simpa using h₁.scale k,by simpa using h₂.scale k⟩

theorem trace (h : HarmonicPair f g v) : Trace f g 0 := by
  obtain ⟨_,hf,hg⟩ := h
  exact ⟨_,_,_,_,hf,hg,add_neg_cancel _⟩

theorem square (h : HarmonicPair f g v) (he : f 0 = g 0) :
    Trace (fun t => f t ^ 2) (fun t => g t ^ 2) (2*‖v‖^2) := by
  obtain ⟨b,hf,hg⟩ := h
  refine ⟨_,_,_,_,hf.sq,hg.sq,?_⟩
  rw [he, Complex.sq_norm, Complex.normSq_apply]
  ring

end HarmonicPair

end A36.Levi
