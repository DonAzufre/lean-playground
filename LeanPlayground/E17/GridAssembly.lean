module

public import LeanPlayground.E17.GridFrame
public import LeanPlayground.E17.GridFusion

/-!
# Obstruction for trees assembled from regular square nodes

Each starting node is a genuine exact continuation with effects diagonal
in some common product basis. The bases may differ at different nodes.
Local summation holds the regular side fixed. Once the other side has
all its symbols, it may become the fixed party at the next step.

This theorem does not assert that arbitrary LOCC trees admit this
decomposition.
-/
@[expose] public noncomputable section
namespace E17.Grid
open Matrix

inductive Assembly : GridForm → GridForm → Prop where
  | square {H : Type} [Fintype H] [DecidableEq H]
      {A B : Matrix H Site ℂ} {S : Bi (Fin 2)} {U V : SymbolMatrix} {p q : W}
      {i j : Fin 3} (h : Run (Fin 2) (act A B (copies 3 2)) S)
      (he : S.trace.re * 2 = overlap S)
      (hu : IsUnit U) (hv : IsUnit V)
      (ha : congrForm U V (effect A) = form p)
      (hb : congrForm U V (effect B) = form q)
      (hp : Regular p) (hq : ∀ z, q z ≠ 0 ↔ z.1 ≠ i ∧ z.2 ≠ j) :
      Assembly (effect A) (effect B)
  | merge {X Y Z : GridForm} (h : Assembly X Y) (g : Assembly X Z) :
      Assembly X (Y+Z)
  | swap {X Y : GridForm} (h : Assembly X Y) (hy : FullSymbols Y) :
      Assembly Y X

theorem Assembly.diagonal {X Y : GridForm} (h : Assembly X Y) : DiagonalPlan X Y := by
  induction h with
  | @square _ _ _ _ _ _ U V p q i j hr he hu hv ha hb hp hq =>
    obtain ⟨a,hi⟩ := exists_ne i
    obtain ⟨b,hj⟩ := exists_ne j
    have nz := (hq (a,b)).mpr ⟨hi,hj⟩
    exact ⟨U,V,p,q,hu,hv,ha,hb,frame_square hr he ha hb hq,hp,fun h => nz (congrFun h _)⟩
  | merge _ _ ih ig => exact ih.merge ig
  | swap _ hy ih => exact (ih.regularPair hy).swap.diagonalPlan

theorem no_assembly : ¬ Assembly 1 1 :=
  fun h => h.diagonal.not_both_units isUnit_one isUnit_one

end E17.Grid
