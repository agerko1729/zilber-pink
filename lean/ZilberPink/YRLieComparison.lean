import ZilberPink.YRMoving

/-!
# Uniqueness of a flat Lie comparison

The target bracket and the actions matched with each
source loop can be given on any complex vector space.
It suffices to identify the actions of a finite-index
subgroup of the moving monodromy.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

theorem unique_lie_comparison {F : Type*} [AddCommGroup F] [Module ℂ F] (b : F → F → F)
    {f g : Vec D.s ≃ₗ[ℂ] F}
    (hf : ∀ x y, f (D.E.br ℂ x y) = b (f x) (f y))
    (hg : ∀ x y, g (D.E.br ℂ x y) = b (g x) (g y))
    {Δ : Subgroup (RationalChange D.s)} (hi : Δ.relIndex (D.moving.variation.monodromyGroup z) ≠ 0)
    (h : ∀ A ∈ Δ, ∃ T : F → F, (∀ v, f (A.l.mulVec v) = T (f v)) ∧ (∀ v, g (A.l.mulVec v) = T (g v))) :
    f = g := by
  let e := f.trans g.symm
  let S := LinearMap.toMatrix' e.toLinearMap
  have he (x : Vec D.s) : S.mulVec x = e x := LinearMap.toMatrix'_mulVec _ _
  have hu (x : Vec D.s) : g (S.mulVec x) = f x := by rw [he]; exact g.apply_symm_apply _
  have hd : S.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp
      (show Function.Injective S.mulVec from fun x y hxy => e.injective ((he x).symm.trans (hxy.trans (he y)))))).ne_zero
  have hb : D.E.PreservesBracket S := by
    intro x y
    apply g.injective
    rw [hu, hf, hg, hu, hu]
  have hm : S = 1 := by
    refine D.eq_one_of_commute_finiteIndex hd hb hi fun A hA => ?_
    obtain ⟨T,h₁,h₂⟩ := h A hA
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    apply g.injective
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h₂, hu, hu, h₁]
  exact LinearEquiv.ext fun x => by rw [← hu,hm,Matrix.one_mulVec]

end ZilberPink.Coordinates.Variation.MonodromySplit
