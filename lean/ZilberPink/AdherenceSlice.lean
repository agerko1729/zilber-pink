import ZilberPink.AdherenceShift
import ZilberPink.AAEVelocity
import ZilberPink.AAEJacobian
import ZilberPink.TupleSpecialization

/-!
# Nearby regular points isolated by fixing algebraic coordinate values
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

open Precision Precision.Locus

variable {d : ℕ} {S U : Set (Vec d)} {x : Vec d}

/-- A coordinate slice through y has algebraic constants and isolates y
in the analytic set. The empty coordinate list is allowed. -/
def IsolatedBySlice (S : Set (Vec d)) (y : Vec d) : Prop :=
  ∃ (k : ℕ) (i : Fin k → Fin d), (∀ j, IsAlgebraic ℚ (y (i j))) ∧
    ∀ᶠ z in 𝓝 y, z ∈ S → z ∘ i = y ∘ i → z = y

namespace AttachedChart
variable (L : AttachedChart S x U)

theorem immersion : Injective (fderiv ℂ L.g 0) := by
  have he : L.q ∘ L.g =ᶠ[𝓝 0] fun t => t := L.lands.mono fun _ h => h.2
  have hi : Injective (fderiv ℂ (L.q ∘ L.g) 0) := by
    rw [he.fderiv_eq, fderiv_fun_id]
    exact injective_id
  rw [fderiv_comp _ L.inverse.differentiableAt L.analytic.differentiableAt] at hi
  exact fun _ _ h => hi (congrArg (fderiv ℂ L.q (L.g 0)) h)

private theorem projection :
    ∃ (i : Fin L.k → Fin d) (E : Vec L.k ≃L[ℂ] Vec L.k),
      HasStrictFDerivAt (fun t => L.g t ∘ i) E.toContinuousLinearMap 0 := by
  let H := fderiv ℂ L.g 0
  let A := LinearMap.toMatrix' H.toLinearMap
  have hi : LinearIndependent ℂ A.col := by
    apply Matrix.mulVec_injective_iff.mp
    intro u v he
    apply L.immersion
    simpa only [A,LinearMap.toMatrix'_mulVec] using he
  obtain ⟨i,hd,_⟩ := exists_bounded_columns A hi
  let D := (selectMap i).comp H
  have he (v) : (A.submatrix i id).mulVec v = D v := by
    change selectMap i (A.mulVec v) = _
    rw [show A = LinearMap.toMatrix' H.toLinearMap from rfl,LinearMap.toMatrix'_mulVec]
    rfl
  have hj : Injective D.toLinearMap := by
    intro u v h
    exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hd)) ((he u).trans (h.trans (he v).symm))
  let E := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩).toContinuousLinearEquiv
  exact ⟨i,E,(selectMap i).hasStrictFDerivAt.comp 0 L.analytic.hasStrictFDerivAt⟩

theorem frequently_slice : ∃ᶠ t in 𝓝 0, IsolatedBySlice S (L.g t) := by
  obtain ⟨i,E,he⟩ := L.projection
  let F := fun t => L.g t ∘ i
  let J := he.localInverse F E 0
  have ht : ∃ᶠ t in 𝓝 0, ∀ j, IsAlgebraic ℚ (F t j) := by
    have hy := mem_closure_iff_frequently.mp (Specialization.algebraic_dense (F 0))
    rw [← he.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr E.surjective)] at hy
    exact hy.mono (fun _ h => h.1)
  have hq := L.analytic.continuousAt.eventually (L.inverse.eventually_analyticAt.and L.covers.eventually_nhds)
  have hJ : ∀ᶠ s in 𝓝 0, J (F s) = s := he.eventually_left_inverse
  refine (ht.and_eventually (L.lands.and (hq.and hJ.eventually_nhds))).mono ?_
  rintro t ⟨ha,⟨_,h₀⟩,⟨hq,hc⟩,hJ⟩
  refine ⟨L.k,i,ha,?_⟩
  have hq' : Tendsto L.q (𝓝 (L.g t)) (𝓝 t) := by simpa only [h₀] using hq.continuousAt.tendsto
  filter_upwards [hc,hq'.eventually hJ] with z hz hj hs he
  have hh : F (L.q z) = F t := by unfold F; rwa [hz hs]
  exact (hz hs).symm.trans (congrArg L.g (hj.symm.trans ((congrArg J hh).trans hJ.self_of_nhds)))

end AttachedChart
end
end ZilberPink.ComplexGerms
