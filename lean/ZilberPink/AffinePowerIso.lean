import ZilberPink.SPPower
import ZilberPink.CoverFiberInjection
import ZilberPink.MVPullback
import ZilberPink.OrbitBoundProjection

/-!
# Regular isomorphisms and the open orbit bound
-/

namespace ZilberPink.Coordinates.ModelObj

open Set
noncomputable section

structure RegularIso (A B : ModelObj) where
  map : A.X ≃ B.X
  regular : A.M.RegularInCharts B.M map
  inverse : B.M.RegularInCharts A.M map.symm

namespace RegularIso

variable {A B C D : ModelObj} (F : RegularIso A B)

def refl (A : ModelObj) : RegularIso A A := ⟨Equiv.refl _,A.M.regular_id,A.M.regular_id⟩

def symm : RegularIso B A := ⟨F.map.symm,F.inverse,F.regular⟩

def trans (G : RegularIso B C) : RegularIso A C :=
  ⟨F.map.trans G.map,G.regular.comp F.regular,F.inverse.comp G.inverse⟩

def product (G : RegularIso C D) : RegularIso (A.product C) (B.product D) where
  map := {
    toFun := fun x => ⟨F.map x.fst,G.map x.snd⟩
    invFun := fun y => ⟨F.map.symm y.fst,G.map.symm y.snd⟩
    left_inv := fun _ => ProjectiveModel.Product.ext (F.map.symm_apply_apply _) (G.map.symm_apply_apply _)
    right_inv := fun _ => ProjectiveModel.Product.ext (F.map.apply_symm_apply _) (G.map.apply_symm_apply _) }
  regular := (F.regular.comp (A.M.regular_fst C.M)).segreMk (G.regular.comp (A.M.regular_snd C.M))
  inverse := (F.inverse.comp (B.M.regular_fst D.M)).segreMk (G.inverse.comp (B.M.regular_snd D.M))

def points : A.M.Points ≃ₜ B.M.Points where
  toFun := F.regular.onPoints
  invFun := F.inverse.onPoints
  left_inv x := congrArg A.M.point (F.map.symm_apply_apply (A.M.value x))
  right_inv x := congrArg B.M.point (F.map.apply_symm_apply (B.M.value x))
  continuous_toFun := F.regular.onPoints.continuous
  continuous_invFun := F.inverse.onPoints.continuous

theorem covering : IsCoveringMap F.regular.onPoints :=
  PathCover.covering_clopen F.points.isEmbedding (F.points.surjective.range_eq ▸ isClopen_univ)

theorem finite (x : B.X) : (F.map ⁻¹' {x}).Finite := (finite_singleton x).preimage F.map.injective.injOn

include F in
theorem dimension : sdim (whole A.X) = sdim (whole B.X) := by
  rw [← F.regular.sdim_imageClosure_eq_of_injOn _ F.map.injective.injOn,
    F.regular.imageClosure_whole F.map.surjective.denseRange]

theorem openOrbitBound {w : ℤ} {W : WeightedVariation B.M w}
    (h : (WeightedVariation.pullback F.regular W).V.OpenOrbitBound) : W.V.OpenOrbitBound := by
  have he : WeightedVariation.pullback F.inverse (WeightedVariation.pullback F.regular W) =
      WeightedVariation.pullback B.M.regular_id W :=
    WeightedVariation.pullback_eq_of_comp F.inverse F.regular B.M.regular_id W
      (funext F.map.apply_symm_apply)
  have hh := h.pullback_finite F.inverse F.map.symm.surjective F.symm.finite
  change (WeightedVariation.pullback F.inverse (WeightedVariation.pullback F.regular W)).V.OpenOrbitBound at hh
  rw [he] at hh
  exact hh

end RegularIso
end
end ZilberPink.Coordinates.ModelObj
