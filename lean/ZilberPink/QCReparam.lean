import ZilberPink.QCJacobian
import ZilberPink.RegularDerivative
import ZilberPink.RegularMatrix
import ZilberPink.FlagRank
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Regular coordinates on an immersed leaf

Select independent rows of the tangent frame at the center.
In the resulting coordinates the derivative of the leaf
parametrization is the frame times the inverse of those rows.
-/

namespace ZilberPink.Separation.Curve

open Filter Function Coordinates
open scoped Topology

variable {d n : ℕ} {g : Point d → Point n}

/-- Near the origin the derivative takes values in the span
of d regular vector fields along the tuple. -/
def TangentFrame (g : Point d → Point n) : Prop :=
  Injective (fderiv ℂ g 0) ∧ ∃ V : Point d → Matrix (Fin n) (Fin d) ℂ,
    (∀ i j, RegularOverAlgebraics g (fun t => V t i j)) ∧
    ∀ᶠ t in 𝓝 0, (fderiv ℂ g t).toLinearMap.range ≤ (V t).mulVecLin.range

theorem regular_comp {f : Point d → ℂ} (hf : RegularOverAlgebraics g f)
    {L : Point d → Point d} (hL : Tendsto L (𝓝 0) (𝓝 0)) :
    RegularOverAlgebraics (g ∘ L) (f ∘ L) := by
  obtain ⟨p,q,h⟩ := hf
  exact ⟨p,q,hL.eventually h⟩

private noncomputable def proj (r : Fin d → Fin n) : Point n →L[ℂ] Point d :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (r i)

private theorem select_rows {A : Point d →L[ℂ] Point n} (hi : Injective A)
    (V : Matrix (Fin n) (Fin d) ℂ) (hV : A.toLinearMap.range ≤ V.mulVecLin.range) :
    ∃ r : Fin d → Fin n, (V.submatrix r id).det ≠ 0 ∧ Injective ((proj r).comp A) := by
  have hr : d ≤ V.rank := by
    have h := Submodule.finrank_mono hV
    rw [LinearMap.finrank_range_of_inj (f := A.toLinearMap) hi,Module.finrank_pi,Fintype.card_fin] at h
    exact h
  obtain ⟨r,hr⟩ := FlagRank.independent_rows V hr
  have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hr
  refine ⟨r,((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero,fun a b he => ?_⟩
  obtain ⟨u,hu'⟩ := hV ⟨a,rfl⟩
  obtain ⟨v,hv'⟩ := hV ⟨b,rfl⟩
  change V.mulVec u = A a at hu'
  change V.mulVec v = A b at hv'
  change proj r (A a) = proj r (A b) at he
  rw [← hu',← hv'] at he
  have huv : u = v := Matrix.mulVec_injective_of_isUnit hu he
  exact hi (hu'.symm.trans (huv ▸ hv'))

private theorem coordinates {π : Point n →L[ℂ] Point d} (hg : AnalyticAt ℂ g 0)
    (hi : Injective (π.comp (fderiv ℂ g 0))) :
    ∃ L J : Point d → Point d, AnalyticAt ℂ L 0 ∧ L 0 = 0 ∧ Tendsto J (𝓝 0) (𝓝 0) ∧
      (∀ᶠ t in 𝓝 0, L (J t) = t) ∧ (π ∘ (g ∘ L)) =ᶠ[𝓝 0] fun t => t + π (g 0) := by
  let J := fun t => π (g t) - π (g 0)
  have hj : J 0 = 0 := sub_self _
  have ha : AnalyticAt ℂ J 0 := ((π.analyticAt _).comp hg).sub analyticAt_const
  let D := π.comp (fderiv ℂ g 0)
  have hd : Injective D.toLinearMap := hi
  let E := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hd,LinearMap.injective_iff_surjective.mp hd⟩).toContinuousLinearEquiv
  have he : HasStrictFDerivAt J E.toContinuousLinearMap 0 :=
    (π.hasStrictFDerivAt.comp 0 hg.hasStrictFDerivAt).sub_const _
  let L := he.localInverse J E 0
  have hL : AnalyticAt ℂ L (J 0) :=
    (he.toOpenPartialHomeomorph J).analyticAt_symm' he.mem_toOpenPartialHomeomorph_source
      ha he.hasFDerivAt.fderiv
  have h₀ : L (J 0) = 0 := he.localInverse_apply_image
  have ht := he.eventually_right_inverse
  rw [hj] at hL h₀ ht
  exact ⟨L,J,hL,h₀,by simpa only [hj] using ha.continuousAt.tendsto,he.eventually_left_inverse,
    ht.mono fun _ h => sub_eq_iff_eq_add.mp h⟩

theorem TangentFrame.regular_coordinates (h : TangentFrame g) (hg : AnalyticAt ℂ g 0) :
    ∃ L J : Point d → Point d, AnalyticAt ℂ L 0 ∧ L 0 = 0 ∧ Tendsto J (𝓝 0) (𝓝 0) ∧
      (∀ᶠ t in 𝓝 0, L (J t) = t) ∧ RegularJacobian (g ∘ L) := by
  obtain ⟨hi,V,hV,ht⟩ := h
  obtain ⟨r,hd,hi⟩ := select_rows hi (V 0) ht.self_of_nhds
  obtain ⟨L,J,hL,h₀,hj,hleft,he⟩ := coordinates hg hi
  refine ⟨L,J,hL,h₀,hj,hleft,?_⟩
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [h₀] using hL.continuousAt.tendsto
  have ha : AnalyticAt ℂ (g ∘ L) 0 := hg.comp_of_eq hL h₀
  let W := fun t => (V (L t)).submatrix r id
  have hw (i j) : RegularOverAlgebraics (g ∘ L) (fun t => W t i j) :=
    regular_comp (hV (r i) j) hl
  have hd' : (W 0).det ≠ 0 := by simpa only [W,h₀] using hd
  have hu := ((RegularOverAlgebraics.matrix_det hw).analyticAt ha).continuousAt.eventually_ne hd'
  have hv := RegularOverAlgebraics.matrix_inv hw ha.continuousAt hd'
  intro i j
  apply (RegularOverAlgebraics.sum Finset.univ fun k =>
    (regular_comp (hV i k) hl).mul (hv k j)).congr
  filter_upwards [hl.eventually ht,hl.eventually hg.eventually_analyticAt,hL.eventually_analyticAt,
    he.eventuallyEq_nhds,hu] with t ht hgt hLt he hu
  have hcomp := fderiv_comp t hgt.differentiableAt hLt.differentiableAt
  let z : Point d := Pi.single j 1
  let v := fderiv ℂ (g ∘ L) t z
  have hm : v ∈ (V (L t)).mulVecLin.range := by
    apply ht
    exact ⟨fderiv ℂ L t z, by unfold v; rw [hcomp]; rfl⟩
  obtain ⟨u,hm⟩ := hm
  change (V (L t)).mulVec u = v at hm
  have hr : proj r v = z := by
    have hh := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ (proj r).differentiableAt (hgt.differentiableAt.comp t hLt.differentiableAt),
      ContinuousLinearMap.fderiv,fderiv_add_const,fderiv_fun_id] at hh
    exact DFunLike.congr_fun hh z
  have hw' : (W t).mulVec u = z := by
    change proj r ((V (L t)).mulVec u) = z
    rwa [hm]
  have heq : (W t)⁻¹.mulVec z = u := by
    rw [← hw',Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu),Matrix.one_mulVec]
  rw [show z = Pi.single j 1 from rfl,Matrix.mulVec_single_one] at heq
  rw [← heq] at hm
  exact congrFun hm i

end ZilberPink.Separation.Curve
