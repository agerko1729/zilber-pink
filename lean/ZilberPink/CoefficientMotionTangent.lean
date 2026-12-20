import ZilberPink.CoefficientMotionBasis
import ZilberPink.CoefficientMotionDerivative
import ZilberPink.AAEJacobian

/-!
# Every relation tangent is the restriction of a derivation of the complex numbers
-/

namespace ZilberPink.ArithmeticDerivation

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

open Specialization
variable {n k : ℕ} {x : Vec n}

theorem independent_surjective {a : Vec k} (h : AlgebraicIndependent ℚ a) :
    Surjective (evaluate a) := by
  choose δ hδ using independent_partial h
  intro v
  refine ⟨∑ i : Fin k, v i • δ i,?_⟩
  funext j
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ i : Fin k, v i * δ i (a j)) = v j
  simp [hδ]

theorem chart_projection (C : Chart x k) (v : Vec k) : (fderiv ℂ C.g 0 v) ∘ C.idx = v := by
  let L := Precision.Locus.selectMap C.idx
  have hh : L ∘ C.g =ᶠ[𝓝 0] fun t => x ∘ C.idx + t := C.coords
  have ht := hh.fderiv_eq (𝕜:=ℂ)
  have h : HasFDerivAt (fun t : Vec k => x ∘ C.idx + t) (ContinuousLinearMap.id ℂ _) 0 :=
    (hasFDerivAt_id (𝕜:=ℂ) (0 : Vec k)).const_add _
  rw [fderiv_comp _ L.differentiableAt C.analytic.differentiableAt,L.fderiv,h.fderiv] at ht
  exact DFunLike.congr_fun ht v

theorem project_injective (C : Chart x k) :
    InjOn (fun v : Vec n => v ∘ C.idx) (relationTangent x : Set (Vec n)) := by
  rw [← C.tangent_range]
  rintro v ⟨a,rfl⟩ w ⟨b,rfl⟩ he
  change (fderiv ℂ C.g 0 a) ∘ C.idx = (fderiv ℂ C.g 0 b) ∘ C.idx at he
  rw [chart_projection,chart_projection] at he
  rw [he]

/-- These are abstract field derivations. No continuity is assumed. -/
theorem range_evaluate (x : Vec n) : (evaluate x).range = relationTangent x := by
  apply le_antisymm
  · rintro _ ⟨δ,rfl⟩;exact lies_in_tangent x δ
  obtain ⟨k,⟨C⟩⟩ := exists_chart x
  intro v hv
  obtain ⟨δ,he⟩ := independent_surjective (TubeModel.independent_chart C) (v ∘ C.idx)
  exact ⟨δ,project_injective C (lies_in_tangent x δ) hv he⟩
end
end ZilberPink.ArithmeticDerivation
