import ZilberPink.PlaneBundleDegrees
import ZilberPink.PlaneBundleOperations
import ZilberPink.PlaneBundleRepair

/-!
# Raising a frame degree when the columns are dependent at infinity
-/

namespace ZilberPink.Coordinates.PlaneBundle

open Function Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ}

theorem mul_updateCol (A B : Mat r) (k : Fin r) (v : Vec r) :
    A * B.updateCol k v = (A * B).updateCol k (A.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.updateCol_apply,Matrix.mulVec,dotProduct]
  split <;> simp_all

namespace Atlas.Frame

variable {A : Atlas r} {E : A.Frame} {a : Fin r → ℤ} {K : ℂ → Mat r}

theorem degrees.extract (h : E.degrees a K) (hz : (K 0).det = 0) :
    ∃ (G : A.Frame) (b : Fin r → ℤ) (T : ℂ → Mat r) (c : ℂ),
      G.degrees b T ∧ c ≠ 0 ∧ ∀ z, z * (T z).det = c * (K z).det := by
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨k,hk,hm⟩ := min_nonzero a hv
  let U := fun z => (E.F z).updateCol k ((E.F z).mulVec (mix a k v z))
  have hu : A.RegularMatrix U := E.regular.update (E.regular.mixed a k v) k
  have hi (z : ℂ) : (U z).det ≠ 0 := by
    unfold U
    rw [RegularMatrix.update_mulVec,mix_self]
    exact mul_ne_zero hk (E.basis z)
  obtain ⟨s,hs,ht⟩ := factor_mulVec v h.1 he
  let T := fun z => (K z).updateCol k (s z)
  have hf : AnalyticAt ℂ T 0 := by
    refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
    simp only [Matrix.updateCol_apply]
    by_cases hj : j = k
    · simp only [if_pos hj]; exact analyticAt_pi_iff.mp hs i
    · simp only [if_neg hj]; exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h.1 i) j
  refine ⟨hu.frame hi,update a k (a k + 1),T,v k,⟨hf,?_⟩,hk,fun z => ?_⟩
  · filter_upwards [h.2,self_mem_nhdsWithin] with t hd hn i j
    change ((A.B A.last t⁻¹)⁻¹ * U t⁻¹) i j = _
    simp only [U,T,mul_updateCol,Matrix.updateCol_apply,Matrix.mulVec_mulVec]
    by_cases hj : j = k
    · subst j
      simp only [↓reduceIte,update_self,mix_mulVec a k v hm hn hd,← ht t,Pi.smul_apply,smul_eq_mul]
      rw [zpow_add₀ hn,zpow_one,mul_assoc]
    · simp only [if_neg hj,update_of_ne hj,hd]
  unfold T
  rw [← Matrix.det_updateCol_smul,ht,RegularMatrix.update_mulVec]

end Atlas.Frame
end
end ZilberPink.Coordinates.PlaneBundle
