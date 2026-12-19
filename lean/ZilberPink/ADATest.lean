import ZilberPink.ACDTest
import ZilberPink.ACHBranch
import ZilberPink.EAInverse

/-! # Analytic equations testing membership in a filtration step -/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix HodgeMinors
open scoped Matrix.Norms.Elementwise

noncomputable section

variable {r : ℕ} (a : Fin r → ℤ) (p : ℤ)

def testMatrix (B : Mat r) : Mat r := fun i j => if p ≤ a i then 0 else B⁻¹ i j

def test (B : Mat r) : Vec r →L[ℂ] Vec r := (testMatrix a p B).mulVecLin.toContinuousLinearMap

theorem test_apply (B : Mat r) (v : Vec r) (i : Fin r) :
    test a p B v i = if p ≤ a i then 0 else B⁻¹.mulVec v i := by
  change (testMatrix a p B).mulVec v i = _
  split <;> simp [mulVec,dotProduct,testMatrix, *]

theorem test_zero {B : Mat r} (hd : B.det ≠ 0) (v : Vec r) :
    test a p B v = 0 ↔ v ∈ step a B p := by
  rw [mem_step_iff a B (isUnit_iff_ne_zero.mpr hd)]
  constructor
  · intro h i hi
    simpa only [test_apply,if_neg hi,Pi.zero_apply] using congrFun h i
  intro h
  funext i
  rw [test_apply]
  split
  · rfl
  exact h i ‹_›

theorem analytic_test {A : ℂ → Mat r} (ha : AnalyticAt ℂ A 0) (hd : (A 0).det ≠ 0) :
    AnalyticAt ℂ (fun t => test a p (A t)) 0 := by
  have hi := (analytic_inv_frame_at hd).comp ha
  have hT : AnalyticAt ℂ (fun t => testMatrix a p (A t)) 0 := by
    refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
    unfold testMatrix
    split
    · exact analyticAt_const
    exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hi i) j
  let L : Mat r →ₗ[ℂ] (Vec r →L[ℂ] Vec r) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
  exact (L.toContinuousLinearMap.analyticAt _).comp hT

theorem untwist_test {N A : Mat r} (hA : A.det ≠ 0) {z : ℂ} {u : Vec r}
    (h : u ∈ step a (phase N z * A) p) : test a p A ((phase N (-z)).mulVec u) = 0 := by
  rw [step,columnSpace_mul] at h
  obtain ⟨v,hv,rfl⟩ := h
  rw [mulVec_mulVec,phase_neg_mul,one_mulVec,test_zero _ _ hA]
  exact hv

end
end ZilberPink.Coordinates.WeightEstimate
