import ZilberPink.MovingTestOpposite
import ZilberPink.ACZBelow

/-! # Upper semicontinuity of the dimensions in a fixed weight filtration -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Module Filter
open scoped Matrix.Norms.Elementwise Topology

noncomputable section

variable {r : ℕ} {N : Mat r} (D : Chains N) (a : Fin r → ℤ)

private theorem rank_lower (A : Vec r →L[ℂ] Vec r) :
    ∀ᶠ L in 𝓝 A, finrank ℂ A.toLinearMap.range ≤ finrank ℂ L.toLinearMap.range := by
  let R := A.toLinearMap.range
  obtain ⟨S,hS⟩ := A.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective A.toLinearMap.range_rangeRestrict
  let T : R →L[ℂ] Vec r := S.toContinuousLinearMap
  let B := fun L : Vec r →L[ℂ] Vec r => L.comp T
  have hB : B A = R.subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg Subtype.val (LinearMap.congr_fun hS x)
  have hi : Function.Injective (B A) := by rw [hB]; exact Subtype.val_injective
  have hc : Continuous B := continuous_id.clm_comp continuous_const
  filter_upwards [(hc.tendsto A).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hi)] with L hL
  have hh : (B L).toLinearMap.range ≤ L.toLinearMap.range := by rintro _ ⟨x,rfl⟩;exact ⟨T x,rfl⟩
  rw [← LinearMap.finrank_range_of_inj (show Function.Injective (B L).toLinearMap from hL)]
  exact Submodule.finrank_mono hh

def stepDim (T : Mat r) (p k : ℤ) : ℤ := finrank ℂ ↥(stepSpace a T p ⊓ D.level k)

theorem stepDim_upper {L : Mat r} (hd : L.det ≠ 0) (p k : ℤ) :
    ∀ᶠ T in 𝓝 L, D.stepDim a T p k ≤ D.stepDim a L p k := by
  let J := (D.cutoff k).mulVecLin
  let A := fun T => J.toContinuousLinearMap.comp (projectStep a p T)
  have hc : ContinuousAt A L := continuousAt_const.clm_comp (analytic_projectStep a p hd).continuousAt
  have hh (B : Mat r) (hB : B.det ≠ 0) :
      (finrank ℂ (A B).toLinearMap.range : ℤ) = finrank ℂ (stepSpace a L p) - D.stepDim a B p k := by
    have h := rank_projectStep a p hB J
    unfold Filtered.rank at h
    rw [finrank_step_eq a p hB hd] at h
    exact h
  filter_upwards [hc.eventually (rank_lower (A L)),continuous_id.matrix_det.continuousAt.eventually_ne hd] with T ht hd'
  have hr := Int.ofNat_le.mpr ht
  rw [hh L hd,hh T hd'] at hr
  omega

end
end ZilberPink.Coordinates.WeightEstimate.Chains
