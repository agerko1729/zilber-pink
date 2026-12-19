import ZilberPink.ABEMatrix
import ZilberPink.AAYVelocity

/-!
# Locally maximal rank of the marking on a representative prime

The inverse comparison frame is analytic. Its differential
on the chart admits an injective factorization into low
polynomial rows, including at the center.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative

open Filter Precision Module MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} {D : V.ArithmeticPatch L}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}
    (P : D.Representative I u g y z)

private theorem rank_factor {s b : ℕ} (D : Vec s →L[ℂ] Mat r) (A : Vec s →ₗ[ℂ] Vec b)
    (R : Mat r →L[ℂ] Vec b) (hi : Function.Injective R) (he : ∀ v, R (D v) = A v) :
    finrank ℂ D.toLinearMap.range = finrank ℂ A.range := by
  have hk : D.toLinearMap.ker = A.ker := by
    ext v
    change D v = 0 ↔ A v = 0
    rw [← he,map_eq_zero_iff R hi]
  have h := D.toLinearMap.finrank_range_add_finrank_ker
  rw [hk] at h
  exact Nat.add_right_cancel (h.trans A.finrank_range_add_finrank_ker.symm)

theorem chart_rank (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) :
    ∀ᶠ a in (I : Filter ℕ),
      let φ := D.marking ∘ (P.N.chart a).c
      AnalyticAt ℂ φ 0 ∧
      finrank ℂ (fderiv ℂ φ 0).toLinearMap.range =
        finrank ℂ ((PrimeChart.zariskiTangent (P.N.prime a) (z a)).map (derivativeAt D.marking (z a))) ∧
      ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ φ t).toLinearMap.range ≤ finrank ℂ (fderiv ℂ φ 0).toLinearMap.range := by
  obtain ⟨A,hA,he⟩ := P.chart_factor hM hu hy
  filter_upwards [P.N.system.zero,(P.limit hu hy).eventually D.marking_analytic.eventually_analyticAt,
    P.N.rank_on_chart hu.2 hA,he] with a hz ha hr he
  let C := P.N.chart a
  let φ := D.marking ∘ C.c
  have hc : HasFDerivAt D.marking (fderiv ℂ D.marking (z a)) (C.c 0) := by
    rw [C.center]
    exact ha.differentiableAt.hasFDerivAt
  have h : (fderiv ℂ φ 0).toLinearMap.range =
      (PrimeChart.zariskiTangent (P.N.prime a) (z a)).map (derivativeAt D.marking (z a)) := by
    rw [show fderiv ℂ φ 0 = _ from (hc.comp _ C.analytic.differentiableAt.hasFDerivAt).fderiv]
    change ((fderiv ℂ D.marking (z a)).toLinearMap.comp (fderiv ℂ C.c 0).toLinearMap).range = _
    rw [LinearMap.range_comp,fderiv_matrix ha.differentiableAt,← C.zariskiTangent_eq hz]
    rfl
  refine ⟨ha.comp_of_eq C.analytic C.center,congrArg (fun S : Submodule ℂ (Mat r) => finrank ℂ S) h,?_⟩
  let H := fun t => ((A a).map (eval (C.c t))).mulVecLin.comp (fderiv ℂ C.c t).toLinearMap
  have h' : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ φ t).toLinearMap.range = finrank ℂ (H t).range := by
    filter_upwards [he] with t he
    obtain ⟨R,hi,h⟩ := he
    exact rank_factor _ _ R hi h
  filter_upwards [hr,h'] with t hr h
  exact (h.trans (hr.trans h'.self_of_nhds.symm)).le

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative
