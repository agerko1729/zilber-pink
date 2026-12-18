import ZilberPink.ChosenQuotient
import ZilberPink.FlagSlice

/-!
# Differential rank in a lowering slice
-/

namespace ZilberPink.Coordinates

open Filter Set Module
open scoped Topology Matrix.Norms.Elementwise

variable {r d : ℕ} {a : Fin r → ℤ} {C : Mat r} {R : Vec d → Mat r}

private theorem fderiv_matrix (hr : AnalyticAt ℂ R 0) (v : Vec d) :
    fderiv ℂ R 0 v = tangent R v := by
  change AnalyticAt ℂ (fun t i j => R t i j) 0 at hr
  ext i j
  have hi := (analyticAt_pi_iff.mp hr i).differentiableAt
  have h := DFunLike.congr_fun (fderiv_apply hr.differentiableAt i) v
  exact (congrFun h.symm j).trans (DFunLike.congr_fun (fderiv_apply hi j) v).symm

theorem LowerGauge.rank_slice (hC : C.det ≠ 0) (hr : AnalyticAt ℂ R 0)
    (hm : ∀ᶠ t in 𝓝 0, (R t).det ≠ 0 ∧ ∀ i j, a j ≤ a i → R t i j = (1 : Mat r) i j) :
    finrank ℂ (fderiv ℂ R 0).toLinearMap.range = flagRank a (fun t => C * R t) := by
  let B := fun t => C * R t
  have hR : ∀ i j, AnalyticAt ℂ (fun t => R t i j) 0 :=
    fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hr i)
  have hu := isUnit_iff_ne_zero.mpr hm.self_of_nhds.1
  have hB : IsUnit (B 0).det := by
    rw [show B 0 = C * R 0 from rfl, Matrix.det_mul]
    exact (isUnit_iff_ne_zero.mpr hC).mul hu
  have hl := LowerGauge.inv_lower hu.ne_zero hm.self_of_nhds.2
  have hk : (flagDerivative a B).ker = (fderiv ℂ R 0).toLinearMap.ker := by
    ext v
    have htv : tangent B v = C * tangent R v := by
      have hz : tangent (fun _ => C) v = 0 := by ext i j; simp [tangent]
      rw [show B = fun t => C * R t from rfl,
        tangent_mul_frame (A := fun _ => C) (fun _ _ => analyticAt_const) hR, hz, zero_mul, add_zero]
    change flagDerivative a B v = 0 ↔ fderiv ℂ R 0 v = 0
    rw [flagDerivative_eq_zero_iff hB.ne_zero, fderiv_matrix hr]
    let W := (R 0)⁻¹ * tangent R v
    have hW : (B 0)⁻¹ * tangent B v = W := by
      rw [htv, show B 0 = C * R 0 from rfl, Matrix.mul_inv_rev, mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hC)]
    constructor
    · intro hv
      have hw : W = 0 := by
        ext i j
        change W i j = 0
        by_cases hij : a i < a j
        · rw [← hW]
          exact (mem_step_iff a _ hB _ _).mp (hv j) i hij.not_ge
        change (∑ l, (R 0)⁻¹ i l * tangent R v l j) = 0
        apply Finset.sum_eq_zero
        intro l _
        by_cases hlj : a j ≤ a l
        · have he : (fun t => R t l j) =ᶠ[𝓝 0] (fun _ => (1 : Mat r) l j) :=
            hm.mono fun _ ht => ht.2 l j hlj
          have hz : tangent R v l j = 0 := by
            unfold tangent
            rw [he.fderiv_eq]
            simp
          rw [hz, mul_zero]
        · have hil : i ≠ l := by rintro rfl; omega
          rw [hl i l (by omega), Matrix.one_apply, if_neg hil, zero_mul]
      have he := congrArg (fun T : Mat r => R 0 * T) hw
      simpa only [W, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul, mul_zero] using he
    · intro hv j
      apply (mem_step_iff a _ hB _ _).mpr
      intro i _
      change ((B 0)⁻¹ * tangent B v) i j = 0
      rw [htv, hv, mul_zero, mul_zero, Matrix.zero_apply]
  have h := (flagDerivative a B).finrank_range_add_finrank_ker
  rw [hk] at h
  exact Nat.add_right_cancel ((fderiv ℂ R 0).toLinearMap.finrank_range_add_finrank_ker.trans h.symm)

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ) (Y : Subvariety X)

theorem rank_slice_le (hC : C.det ≠ 0) (hr : AnalyticAt ℂ R 0)
    (hm : ∀ᶠ t in 𝓝 0, R t ∈ flagSlice V.label (V.chosenImage hΓ Y) C) :
    (finrank ℂ (fderiv ℂ R 0).toLinearMap.range : ℤ) ≤ V.data.p Y := by
  rw [LowerGauge.rank_slice hC hr (hm.mono fun _ h => ⟨h.1, h.2.1⟩)]
  apply (V.chosenImage_isGreatest hΓ Y).2
  refine ⟨d, fun t => C * R t, ?_, hm.mono (fun _ h => h.2.2), rfl⟩
  exact analytic_mul_frame (A := fun _ => C) (fun _ _ => analyticAt_const)
    (fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hr i))

theorem eventually_rank_slice_le (hC : C.det ≠ 0) (hr : AnalyticAt ℂ R 0)
    (hm : ∀ᶠ t in 𝓝 0, R t ∈ flagSlice V.label (V.chosenImage hΓ Y) C) :
    ∀ᶠ t in 𝓝 0, (finrank ℂ (fderiv ℂ R t).toLinearMap.range : ℤ) ≤ V.data.p Y := by
  filter_upwards [hr.eventually_analyticAt, hm.eventually_nhds] with t ha h
  have ht : AnalyticAt ℂ (fun u => t + u) 0 := analyticAt_const.add analyticAt_id
  have h' : Tendsto (fun u => t + u) (𝓝 0) (𝓝 t) := by simpa using ht.continuousAt.tendsto
  have hb := V.rank_slice_le hΓ Y hC (ha.comp_of_eq ht (add_zero t)) (h'.eventually h)
  have he : fderiv ℂ (fun u => R (t + u)) 0 = fderiv ℂ R t := by
    exact (fderiv_comp_add_left (𝕜 := ℂ) (f := R) (x := 0) t).trans
      (congrArg (fderiv ℂ R) (add_zero t))
  rw [← he]
  exact hb

end Variation
end ZilberPink.Coordinates