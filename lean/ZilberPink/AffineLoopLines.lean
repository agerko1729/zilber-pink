import ZilberPink.AffineLoopVertical
import ZilberPink.AffineLoopCompare
import ZilberPink.AffineLoopMoments

/-!
# A comparison along a family of ordered planar presentations
-/

namespace ZilberPink.PathCover

open Set Function Coordinates Topology PolynomialOpen Path.Homotopic.Quotient
open RiemannCover.Moments
noncomputable section

variable {X Ω : Type} [TopologicalSpace X] [TopologicalSpace Ω]
    {k d n m : ℕ} {p : Poly (k+1)} (L : LineRegion p)

def LineRegion.horizontal : C(PolyRegion L.q,PolyRegion p) where
  toFun x := ⟨Fin.cons L.family.w x.val,(L.mem x _).mp (L.family.avoids x)⟩
  continuous_toFun := by fun_prop

def LineRegion.vertical (x : PolyRegion L.q) : C(punctured (L.family.P x),PolyRegion p) where
  toFun t := ⟨Fin.cons t.val x.val,(L.mem x _).mp t.property⟩
  continuous_toFun := by fun_prop

theorem LineRegion.embedding_horizontal : IsEmbedding L.horizontal :=
  IsEmbedding.of_comp L.horizontal.continuous
    (show Continuous (fun y : PolyRegion p => Fin.tail y.val) from
      continuous_pi fun j => (continuous_apply j.succ).comp continuous_subtype_val)
    IsEmbedding.subtypeVal

theorem LineRegion.embedding_vertical (x : PolyRegion L.q) : IsEmbedding (L.vertical x) :=
  IsEmbedding.of_comp (L.vertical x).continuous
    (show Continuous (fun y : PolyRegion p => y.val 0) from
      (continuous_apply _).comp continuous_subtype_val) IsEmbedding.subtypeVal

variable (u : C(X,PolyRegion L.q))

def LineRegion.over : PlaneFamily X where
  P := L.family.P ∘ u
  w := L.family.w
  avoids x := L.family.avoids (u x)
  motion v := L.family.motion (u.comp v)

def LineRegion.mapOver : C((L.over u).Total,PolyRegion p) where
  toFun t := ⟨Fin.cons t.val.2 (u t.val.1).val,(L.mem _ _).mp t.property⟩
  continuous_toFun := by fun_prop

theorem LineRegion.ordered_returns [T2Space X] [PathConnectedSpace X]
    (a : C(X,Param n m)) (v : C(X,Rows d n ℂ))
    (hg : ∀ x, a x ∈ Good d (L.family.P (u x))) (hv : ∀ x, Presents (a x) L.family.w (v x))
    {π : Ω → PolyRegion p} (hπ : IsCoveringMap π) (x : X)
    (hs : ∀ β : Path x x, Returns hπ (Path.Homotopic.Quotient.mk (β.map (L.horizontal.comp u).continuous)))
    (hx : Matches hπ (L.vertical (u x)) (L.family.zero (u x)) ⟨a x,hg x⟩)
    {z : (L.over u).Total} (γ : Path z z) (w : unitInterval → Rows d n ℂ)
    (hw : Continuous w) (he : w 1 = w 0)
    (hp : ∀ t, Presents (a (γ t).val.1) (γ t).val.2 (w t)) :
    Returns hπ (Path.Homotopic.Quotient.mk (γ.map (L.mapOver u).continuous)) := by
  let D := L.over u
  let A : Family D.Total d n m :=
    { u := ⟨fun t => (a t.val.1,t.val.2),by fun_prop⟩
      valid t := hg t.val.1 _ t.property }
  refine D.compare (L.mapOver u) hπ A.cover x ?_ ?_ γ (A.returns_of_rows γ w hw he hp)
  · intro β
    have he' : (v ∘ β) 1 = (v ∘ β) 0 := by rw [comp_apply,comp_apply,β.target,β.source]
    exact ⟨A.returns_of_rows _ (v ∘ β) (v.continuous.comp β.continuous) he' (fun t => hv (β t)),hs β⟩
  intro α hα
  exact hx α (A.returns_plane _ (D.line x) (fun t => rfl) α hα)

end
end ZilberPink.PathCover
