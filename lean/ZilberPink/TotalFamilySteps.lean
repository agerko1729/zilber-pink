import ZilberPink.TotalFamilyVelocity

/-! Independence of the infinitesimal displacement of the flag
from its representative modulo filtration-preserving maps. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
    {a : Fin r → ℤ} {B C : E → Mat r} {x : E}

theorem endFiltration_eq {X Y : Mat r} (h : ∀ p, step a X p = step a Y p) (m : ℤ) :
    endFiltration a X m = endFiltration a Y m := by simp only [endFiltration,h]

theorem mem_conjugate {X Y T : Mat r} {m : ℤ} (hd : X.det ≠ 0) (h : T ∈ endFiltration a Y m) :
    X*T*X⁻¹ ∈ endFiltration a (X*Y) m := by
  intro p v hv
  rw [step,columnSpace_mul] at hv ⊢
  obtain ⟨u,hu,rfl⟩ := hv
  refine ⟨_,h p hu,?_⟩
  rw [mulVec_mulVec,mulVec_mulVec,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),mul_one]

theorem mem_sum {Y T S : Mat r} {m : ℤ} (hd : Y.det ≠ 0)
    (h : T ∈ endFiltration a Y m) (k : S ∈ endFiltration a Y m) :
    T+S ∈ endFiltration a Y m := by
  rw [mem_endFiltration_iff hd] at h k ⊢
  exact fun i j hij => by rw [map_add, Matrix.add_apply,h i j hij,k i j hij,zero_add]

theorem mem_scale {Y T : Mat r} {m : ℤ} (hd : Y.det ≠ 0) (k : T ∈ endFiltration a Y m) (c : ℂ) :
    c • T ∈ endFiltration a Y m := by
  rw [mem_endFiltration_iff hd] at k ⊢
  exact fun i j hij => by rw [map_smul,Matrix.smul_apply,k i j hij,smul_zero]

theorem velocity_sub (hB : AnalyticAt ℂ B x) (hC : AnalyticAt ℂ C x)
    (hb : (B x).det ≠ 0) (hc : (C x).det ≠ 0) (v : E)
    (hh : ∀ᶠ y in 𝓝 x, ∀ p, step a (B y) p = step a (C y) p) :
    velocity C v x - velocity B v x ∈ endFiltration a (B x) (-1) := by
  let G := fun y => (B y)⁻¹ * C y
  have hg : AnalyticAt ℂ G x := (analytic_inv_family hB hb).fun_mul hC
  have h : (B x)⁻¹ * (velocity C v x - velocity B v x) * C x = fderiv ℂ G x v := by
    unfold G
    rw [directional_mul (analytic_inv_family hB hb).differentiableAt hC.differentiableAt,directional_inv hB hb]
    simp only [velocity,neg_mul,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc),mul_one,
      sub_eq_add_neg,mul_add,add_mul,mul_neg]
  have he (i j) (hij : a i < a j) : fderiv ℂ G x v i j = 0 := by
    have hz : (fun y => G y i j) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hh,(continuous_id.matrix_det.continuousAt.comp hB.continuousAt).eventually_ne hb] with z hs hd
      have hu := column_mem_step a (C z) j
      rw [←hs] at hu
      exact (mem_step_iff a (B z) (isUnit_iff_ne_zero.mpr hd) _ _).mp hu _ (not_le_of_gt hij)
    rw [directional_entry hg.differentiableAt,hz.fderiv_eq,fderiv_const_apply]
    rfl
  intro p u hu
  rw [hh.self_of_nhds] at hu
  obtain ⟨w,hw,rfl⟩ := hu
  apply (mem_step_iff a (B x) (isUnit_iff_ne_zero.mpr hb) _ _).mpr
  intro i hi
  rw [mulVec_mulVec,mulVec_mulVec,h]
  change ∑ j, (fderiv ℂ G x v) i j * w j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : p ≤ a j
  · exact mul_eq_zero_of_left (he _ _ (by omega)) _
  · exact mul_eq_zero_of_right _ (hw j hj)

end
end ZilberPink.Fuchsian.TotalFamily
