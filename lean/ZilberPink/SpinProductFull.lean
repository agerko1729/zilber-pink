import ZilberPink.SpinProductAxes
import ZilberPink.SpinProductRational

/-! Ternary moving ideals and full monodromy on external products. -/

namespace ZilberPink.Coordinates.SpinProduct

open Fuchsian.SpinSquare.Dimension Fuchsian.SpinSquare.Product Set WeightedVariation
noncomputable section

variable {A B : ModelObj} {r s : ℕ} {V : Variation A.M r} {W : Variation B.M s}

theorem external_ternary {x : A.X} {y : B.X} {hw : W.weight = V.weight} {u : (A.product B).X}
    {D : V.MonodromySplit A.smooth x} {E : W.MonodromySplit B.smooth y}
    (hd : TernaryIdeals D) (he : TernaryIdeals E)
    (K : (V.productSum W hw).MonodromySplit (A.product B).smooth u) :
    TernaryIdeals (A:=A.product B) K := by
  obtain ⟨D'⟩ := V.exists_monodromySplit_smooth A.smooth u.fst
  obtain ⟨E'⟩ := W.exists_monodromySplit_smooth B.smooth u.snd
  exact ternary_of_axes (leftAxis D' E' K) (rightAxis D' E' K) (axes_span D' E' K)
    (he.change_mark E') (hd.change_mark D')

def FullTernary (V : Variation A.M r) : Prop :=
  ∃ (x : A.X) (D : V.MonodromySplit A.smooth x), TernaryIdeals D ∧ V.FullMonodromyLie A.smooth x

theorem FullTernary.external (hv : FullTernary V) (hw : FullTernary W) (he : W.weight = V.weight) :
    FullTernary (A:=A.product B) (V.productSum W he) := by
  obtain ⟨x,D,hd,hv⟩ := hv
  obtain ⟨y,E,he',hw⟩ := hw
  let u : (A.product B).X := ⟨x,y⟩
  obtain ⟨K⟩ := (V.productSum W he).exists_monodromySplit_smooth (A.product B).smooth u
  exact ⟨u,K,external_ternary hd he' K,V.productSum_fullMonodromyLie W he hv hw u⟩

theorem FullTernary.pullback_of_finite_index (hv : FullTernary V) {f : B.X → A.X}
    (hf : B.M.RegularInCharts A.M f) (x : B.X)
    (hi : ((V.pullback hf).monodromyGroup x).relIndex (V.monodromyGroup (f x)) ≠ 0) :
    FullTernary (V.pullback hf) := by
  obtain ⟨y,D,hd,hv⟩ := hv
  obtain ⟨E⟩ := (V.pullback hf).exists_monodromySplit_smooth B.smooth x
  exact ⟨x,E,(TernaryIdeals.iff_of_finite_index hf hi E).mp hd,hv.pullback_of_finite_index hf x hi⟩

end
end ZilberPink.Coordinates.SpinProduct
