import ZilberPink.AACSmooth
import ZilberPink.AACCover
import ZilberPink.AAANormalization

/-!
# Finite generation via the complement of a hypersurface

Pass up a finite covering and then from a dense open to
the original smooth base. Conjugation by a path permits
any base point, including points outside the chosen open.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} (M : ProjectiveModel X n)

theorem fg_of_polynomial (hs : M.Smooth)
    (h : ∀ (d : ℕ) (p : MvPolynomial (Fin d) ℂ) (w : {t : Vec d // MvPolynomial.eval t p ≠ 0}),
      Group.FG (FundamentalGroup _ w)) (x : M.Points) : Group.FG (FundamentalGroup _ x) := by
  obtain ⟨U,d,p,f,ho,⟨y,hy⟩,_,hc,_,hf⟩ := M.exists_finite_covering_projection
  let z : M.value ⁻¹' U := ⟨M.point y, hy⟩
  haveI : Group.FG (FundamentalGroup _ (f z)) := h d p (f z)
  haveI : Group.FG (FundamentalGroup _ z) := PathCover.fg_of_finite_cover hc z (hf _)
  haveI : Group.FG (FundamentalGroup _ (M.point y)) :=
    Group.fg_of_surjective (M.open_fundamental_surjective ho hs z)
  haveI : PathConnectedSpace M.Points := hs.2.pathConnected_points M.classicallyConnected
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (M.point y) x)
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

end ZilberPink.Coordinates.ProjectiveModel
