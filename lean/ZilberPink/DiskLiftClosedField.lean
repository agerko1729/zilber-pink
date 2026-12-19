import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Field.Instances

/-!
# A nonarchimedean absolute value extends to an algebraically closed field
-/

namespace ZilberPink.Precision.DiskMoments.FieldCover
open scoped Classical
noncomputable section

variable {k : Type} [Field k]

private theorem trivial_nonarch (k : Type) [Field k] :
    IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue k ℝ) := by
  intro a b
  by_cases ha : a = 0
  · simp [ha]
  by_cases hab : a+b = 0
  · rw [hab,map_zero,AbsoluteValue.trivial_apply ha]
    exact zero_le_one.trans (le_max_left _ _)
  rw [AbsoluteValue.trivial_apply ha,AbsoluteValue.trivial_apply hab]
  exact le_max_left _ _

theorem exists_closedField (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) :
    ∃ (H : Type) (_ : Field H) (_ : IsAlgClosed H) (φ : k →+* H) (w : AbsoluteValue H ℝ),
      IsNonarchimedean w ∧ ∀ a, w (φ a) = v a := by
  by_cases h : v.IsNontrivial
  swap
  · let H := AlgebraicClosure k
    refine ⟨H,inferInstance,inferInstance,algebraMap k H,AbsoluteValue.trivial,trivial_nonarch _,fun a => ?_⟩
    rcases eq_or_ne a 0 with rfl|ha
    · simp
    rw [AbsoluteValue.not_isNontrivial_apply h ha,AbsoluteValue.trivial_apply ((map_ne_zero (algebraMap k H)).mpr ha)]
  letI : NontriviallyNormedField k := { v.toNormedField with non_trivial := h.exists_abv_gt_one }
  letI : IsUltrametricDist k := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hv
  let F := UniformSpace.Completion k
  have hφ (x : k) : ‖algebraMap k F x‖ = v x := UniformSpace.Completion.norm_coe _
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := by
        obtain ⟨x,hx⟩ := h.exists_abv_gt_one
        exact ⟨algebraMap k F x, by rwa [hφ]⟩ }
  letI : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra k
  let H := AlgebraicClosure F
  letI : NormedField H := spectralNorm.normedField F H
  refine ⟨H,inferInstance,inferInstance,(algebraMap F H).comp (algebraMap k F),NormedField.toAbsoluteValue H,
    isNonarchimedean_spectralNorm,fun a => ?_⟩
  change spectralNorm F H (algebraMap F H (algebraMap k F a)) = _
  rw [spectralNorm_extends,hφ]

end
end ZilberPink.Precision.DiskMoments.FieldCover
