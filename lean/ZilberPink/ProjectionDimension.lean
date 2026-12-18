import ZilberPink.ProjectedDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension bound for the projection of a holomorphic germ

A linear section of the range of the derivative gives a parameter
slice whose dimension is the rank. Projection followed by the given
immersed chart is again immersed on this slice.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Module
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] {n s u : ℕ}
    (M : ProjectiveModel X n)

theorem projection_rank_le (hfin : Order.height (whole X) < ⊤)
    {Y : Subvariety X} {p : Vec u → Vec s} {f : Vec s → X} {j : Fin n}
    (hp : AnalyticAt ℂ p 0) (hp0 : p 0 = 0)
    (hj : ∀ᶠ v in 𝓝 0, M.rep (f v) j ≠ 0) (hf : AnalyticAt ℂ (M.chart j ∘ f) 0)
    (hi : Function.Injective (fderiv ℂ (M.chart j ∘ f) 0))
    (hland : ∀ᶠ v in 𝓝 0, f (p v) ∈ (Y : Set X)) :
    (finrank ℂ (fderiv ℂ p 0).toLinearMap.range : ℤ) ≤ sdim Y := by
  let D := (fderiv ℂ p 0).toLinearMap
  obtain ⟨b, hb⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  let e := (finBasis ℂ D.range).equivFun.symm
  let L : Vec (finrank ℂ D.range) →L[ℂ] Vec u :=
    LinearMap.toContinuousLinearMap (b.comp e.toLinearMap)
  have hL : Function.Injective (fun v => D (L v)) := by
    intro v w hw
    have he : (D.rangeRestrict.comp b) (e v) = (D.rangeRestrict.comp b) (e w) := Subtype.ext hw
    rw [hb] at he
    exact e.injective he
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using L.continuous.tendsto 0
  have ht' : Tendsto p (𝓝 0) (𝓝 0) := hp0 ▸ hp.continuousAt
  have hF := hf.comp_of_eq hp hp0
  apply M.immersion_dim_le hfin (f := (f ∘ p) ∘ L) (j := j) (ht.eventually hland)
    (ht.eventually (ht'.eventually hj)) (hF.comp_of_eq (L.analyticAt 0) L.map_zero)
  change Function.Injective (fderiv ℂ (((M.chart j ∘ f) ∘ p) ∘ L) 0)
  rw [fderiv_comp 0 (L.map_zero.symm ▸ hF.differentiableAt) L.differentiableAt,
    L.fderiv, map_zero, fderiv_comp 0 (hp0.symm ▸ hf.differentiableAt) hp.differentiableAt, hp0]
  exact hi.comp hL

end ZilberPink.Coordinates.ProjectiveModel
