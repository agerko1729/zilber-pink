import ZilberPink.PlaneBundleColumns

/-!
# Polynomial column combinations balancing different orders at infinity
-/

namespace ZilberPink.Coordinates.PlaneBundle

open Function Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} (a : Fin r → ℤ) (k : Fin r) (v : Vec r)

def mix (z : ℂ) : Vec r := fun j => z ^ (a j - a k).toNat * v j

theorem mix_self (z : ℂ) : mix a k v z k = v k := by simp [mix]

theorem mix_inv (hm : ∀ j, v j ≠ 0 → a k ≤ a j) {z : ℂ} (hz : z ≠ 0) (i : Fin r) :
    z ^ (a i) * mix a k v z⁻¹ i = z ^ (a k) * v i := by
  by_cases hi : v i = 0
  · simp [mix,hi]
  have he : a i = a k + ((a i - a k).toNat : ℤ) := by have := hm i hi; omega
  unfold mix
  nth_rewrite 1 [he]
  rw [zpow_add₀ hz,zpow_natCast,inv_pow,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ hz)]

theorem Atlas.RegularMatrix.mixed {A : Atlas r} {F : ℂ → Mat r} (h : A.RegularMatrix F) :
    A.RegularSection (fun z => (F z).mulVec (mix a k v z)) := by
  have he (i : A.ι) (t : ℂ) : A.coord i (fun z => (F z).mulVec (mix a k v z)) t =
      ((A.B i t)⁻¹ * F t).mulVec (mix a k v t) := Matrix.mulVec_mulVec ..
  constructor
  · intro i t ht
    apply analyticAt_pi_iff.mpr
    intro j
    simp_rw [he,Matrix.mulVec,dotProduct,mix]
    exact Finset.analyticAt_fun_sum _ fun l _ =>
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (h.analytic ht) j) l).mul
        ((analyticAt_id.pow _).mul analyticAt_const)
  intro j
  simp_rw [he,Matrix.mulVec,dotProduct,mix]
  exact MeromorphicAt.fun_sum fun l _ => (h.mero j l).mul
    (((MeromorphicAt.id 0).inv.pow _).mul (MeromorphicAt.const _ _))

theorem mix_mulVec (hm : ∀ j, v j ≠ 0 → a k ≤ a j) {z : ℂ} (hz : z ≠ 0) {M K : Mat r}
    (h : ∀ i j, M i j = z ^ (a j) * K i j) : M.mulVec (mix a k v z⁻¹) = z ^ (a k) • K.mulVec v := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h,mul_right_comm,mix_inv a k v hm hz]
  ring

theorem factor_mulVec {K : ℂ → Mat r} (ha : AnalyticAt ℂ K 0) (hv : (K 0).mulVec v = 0) :
    ∃ b : ℂ → Vec r, AnalyticAt ℂ b 0 ∧ ∀ z, z • b z = (K z).mulVec v := by
  let f := fun z => (K z).mulVec v
  have hf : AnalyticAt ℂ f 0 := by
    apply analyticAt_pi_iff.mpr
    intro j
    simp only [Matrix.mulVec,dotProduct]
    exact Finset.analyticAt_fun_sum _ fun l _ =>
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha j) l).mul analyticAt_const
  obtain ⟨_,hh⟩ := hf
  exact ⟨dslope f 0,⟨_,hh.has_fpower_series_dslope_fslope⟩,fun z => by
    simpa only [sub_zero,show f 0 = 0 from hv] using sub_smul_dslope f 0 z⟩

end
end ZilberPink.Coordinates.PlaneBundle
