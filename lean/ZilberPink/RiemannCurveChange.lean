import ZilberPink.RiemannRegular
import ZilberPink.RiemannArithmeticCurve

/-!
# Algebraic change of model for a finite projection with algebraic punctures
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Coordinates
variable {P : Finset ℂ} {A B : ModelObj} (C : A.M.CurveProjection P) (D : B.M.CurveProjection P)

def underlying (e : A.M.Points ≃ₜ B.M.Points) : A.X ≃ B.X where
  toFun := B.M.value ∘ e ∘ A.M.point
  invFun := A.M.value ∘ e.symm ∘ B.M.point
  left_inv x := congrArg A.M.value (e.symm_apply_apply (A.M.point x))
  right_inv y := congrArg B.M.value (e.apply_symm_apply (B.M.point y))

theorem regular_equivalence (e : A.M.Points ≃ₜ B.M.Points)
    (he : ∀ x, D.regular.onPoints (e x) = C.regular.onPoints x) :
    A.M.RegularInCharts B.M (underlying e) ∧ B.M.RegularInCharts A.M (underlying e).symm ∧
      ∀ x, D.f (underlying e x) = C.f x := by
  have ht (x) : project D (e x) = project C x := congrArg _ (he x)
  have hu (y) : project C (e.symm y) = project D y := by rw [← ht,e.apply_symm_apply]
  exact ⟨regular_of_continuous C D e.continuous ht,regular_of_continuous D C e.symm.continuous hu,
    fun x => congrArg (AffineLine.model P).value (he (A.M.point x))⟩

theorem exists_arithmetic_model (h : ∀ z ∈ P, IsAlgebraic ℚ z) :
    ∃ (B : ModelObj) (D : B.M.CurveProjection P) (f : A.X ≃ B.X), D.Arithmetic ∧
      A.M.RegularInCharts B.M f ∧ B.M.RegularInCharts A.M f.symm ∧ ∀ x, D.f (f x) = C.f x := by
  letI := A.smooth.2.pathConnected_points A.M.classicallyConnected
  obtain ⟨S⟩ := exists_curve_sheets C
  let t := project C (A.M.point (Classical.arbitrary A.X))
  obtain ⟨B,D,e,hD,_,he⟩ := exists_arithmetic_curve S.cover t (S.size t).1 h
  refine ⟨B,D,underlying e,hD,regular_equivalence C D e ?_⟩
  exact fun x => (he x).trans ((AffineLine.classicalLine P).apply_symm_apply _)

end
end ZilberPink.RiemannCover
