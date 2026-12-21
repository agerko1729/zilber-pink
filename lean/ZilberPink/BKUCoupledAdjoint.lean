import ZilberPink.BKUDualComparison
import ZilberPink.ARSurjective
import ZilberPink.MJCenter

/-!
# The adjoint action at an arbitrary mark

The coordinate inclusion of the moving system identifies the
monodromy algebra with a faithful adjoint representation. On
that algebra the inclusion and the adjoint action reflect the
parabolic condition.
-/

namespace ZilberPink.Coordinates.CoupledLie

open Set Function EndHodge Matrix
noncomputable section

variable {A : ModelObj} {r n : ℕ} (V : Variation A.M r) (W : Variation A.M n)
    (x : A.X) (E : IntegralEmbedding (r*r) n)

structure Adjoint : Prop where
  weight : W.weight = 0
  space : E.space = subspace (lieSpace (V.rational_algebraicMonodromy x))
  compatible : ∀ y ∈ W.patch x, WeightZeroMap E.A W.label (W.H x y) (label V.label) (action (V.H x y))

theorem exists_adjoint {z : A.X} (D : V.MonodromySplit A.smooth z) :
    ∃ E, Adjoint V D.moving.variation x E := by
  obtain ⟨F,hF,hc,_⟩ := D.exists_original_monodromy
  exact ⟨F x,D.moving.weighted.weight,hF x,hc x⟩

namespace Adjoint

variable {V W x E} (h : Adjoint V W x E)
include h

theorem torus {y : A.X} (hy : y ∈ V.patch x) (hw : y ∈ W.patch x) {t : ℂ} (ht : t ≠ 0) :
    E.A * torusOperator 0 W.label (W.H x y) t =
      action (torusOperator V.weight V.label (V.H x y) t) * E.A := by
  rw [action_torusOperator _ _ (V.polarized _ _ hy).basis ht]
  exact h.compatible y hw t ht

theorem maps_lie {X : Mat r} (hx : X ∈ lieSpace (V.rational_algebraicMonodromy x)) :
    E.ad X ∈ lieSpace (W.rational_genericGroup A.smooth x) := by
  have hG := V.rational_genericGroup A.smooth x
  have hH := V.rational_algebraicMonodromy x
  have hn : V.genericGroup x ⊆ normalizer (lieSpace hH) :=
    fun _ ht => hH.groupNormalizer_le (V.normalMonodromy_smooth A.smooth x ht)
  have hr := IntegralEmbedding.regularHom_Ad h.space hG hn
  have hh : MapsTo E.Ad (V.genericGroup x) (W.genericGroup x) := by
    have hv := (W.exists_genericGroup_near A.smooth (W.openPatch x x (W.covers x))).1
    obtain ⟨_,y,hy,hi,he⟩ := V.exists_genericGroup_near A.smooth hv
    obtain ⟨hj,hj'⟩ := hy (mem_univ y)
    have ht (t : ℂ) (ht : t ≠ 0) : E.Ad (torusOperator V.weight V.label (V.H x y) t) =
        torusOperator W.weight W.label (W.H x y) t := by
      rw [h.weight,E.Ad_apply,Matrix.mul_assoc,←h.torus hi hj ht,←Matrix.mul_assoc,E.LA,Matrix.one_mul]
    change pointGroup V.weight V.label (V.H x y) = V.genericGroup x at he
    have hf : RegularHom (pointGroup V.weight V.label (V.H x y)) E.Ad := he.symm ▸ hr
    rw [←he]
    exact fun _ hu => hj' ((hf.image_pointGroup (V.polarized _ _ hi).basis
      (W.polarized _ _ hj).basis ht).le (mem_image_of_mem _ hu))
  rw [←E.fderiv_Ad]
  exact hr.maps_lie_of_mapsTo hh (V.lie_algebraicMonodromy_le A.smooth x hx)

theorem ad_injective : Function.Injective (E.ad.comp E.basisMap) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  let X := E.basisMap v
  have hx := IntegralEmbedding.basisMap_mem h.space v
  have hc : X ∈ V.monodromyCentralizer x := fun _ ht =>
    (IntegralEmbedding.commute_of_ad_eq_zero h.space
      (fun _ hu => (V.rational_algebraicMonodromy x).commutator_mem_lie hx hu) hv ht).symm
  have hz : X = 0 := Submodule.disjoint_def.mp
    (V.disjoint_monodromyCentralizer x A.smooth (A.M.fixedPart A.smooth)) _ hx hc
  exact E.basisMap_injective (hz.trans (map_zero _).symm)

theorem parabolic_iff (v : Vec n) :
    E.ad (E.basisMap v) ∈ parabolicSpace W.label (W.H x x) ↔
      E.basisMap v ∈ parabolicSpace V.label (V.H x x) := by
  have hb := (V.polarized _ _ (V.covers x)).basis
  have hc := (W.polarized _ _ (W.covers x)).basis
  have hd : WeightZeroMap E.bracketMatrix W.label (W.H x x) (label W.label) (action (W.H x x)) := by
    intro z hz
    rw [←action_torusOperator 0 _ hc hz]
    exact IntegralEmbedding.bracketMatrix_intertwine h.space
      (fun _ ha _ ha' => (V.rational_algebraicMonodromy x).commutator_mem_lie ha ha')
      (torus_invertible _ _ _ hb (torusOperator_mem _ _ _ hb hz))
      (torus_invertible _ _ _ hc (torusOperator_mem _ _ _ hc hz))
      (h.torus (V.covers x) (W.covers x) hz)
  have hi : Function.Injective E.bracketMatrix.mulVec := by
    intro a b he
    rw [E.bracketMatrix_mulVec,E.bracketMatrix_mulVec] at he
    exact h.ad_injective (by simpa only [unpack_pack,LinearMap.comp_apply] using congrArg unpack he)
  have he := (hd.injective_step_iff hc (action_det_ne hc) hi 0 v).trans
    ((h.compatible _ (W.covers x)).injective_step_iff hc (action_det_ne hb) E.injective 0 v).symm
  rw [step_iff hc,step_iff hb,endFiltration_zero,endFiltration_zero,E.bracketMatrix_mulVec,unpack_pack] at he
  exact he

end Adjoint
end
end ZilberPink.Coordinates.CoupledLie
