import ZilberPink.GraphDifferential
import ZilberPink.GraphTangents
import ZilberPink.OrbitRank

/-!
# Differentiating a holomorphic lift of a flag

A group-valued lift through the identity supplies a Lie direction
along every complex line. The difference from the frame derivative
preserves the filtration. No horizontality condition is needed.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r d : ℕ} {a : Fin r → ℤ} {G : Set (Mat r)} {A F : Vec d → Mat r}

theorem tangent_mem_lie (hA : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0)
    (hA₀ : A 0 = 1) (hg : ∀ᶠ t in 𝓝 0, A t ∈ G) (v : Vec d) : tangent A v ∈ lie G := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z • v) 0 := analyticAt_id.smul analyticAt_const
  have hd : HasDerivAt (fun z : ℂ => z • v) v 0 := by
    simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℂ)).smul_const v
  have ht : Tendsto (fun z : ℂ => z • v) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using ha.continuousAt.tendsto
  refine ⟨fun z => A (z • v), by simp [hA₀], ht.eventually hg, fun i j => ?_⟩
  exact ⟨(hA i j).comp_of_eq ha (zero_smul ℂ v),
    ((hA i j).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (zero_smul ℂ v).symm).deriv⟩

theorem frameDerivative_sub_mem_parabolic
    (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hF₀ : (F 0).det ≠ 0)
    (hA : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hA₀ : A 0 = 1)
    (he : ∀ᶠ t in 𝓝 0, ∀ i j, a i < a j → ((A t * F 0)⁻¹ * F t) i j = 0)
    (v : Vec d) : frameDerivative F v - tangent A v ∈ parabolicSpace a (F 0) := by
  let C := fun t => (A t)⁻¹ * F t
  let B := (F 0)⁻¹
  have hc := analytic_mul_frame (analytic_inverse_frame hA (by simp [hA₀])) hF
  have hm : tangent (fun t => B * C t) v = B * tangent C v := by
    rw [tangent_mul_frame (A := fun _ => B) (B := C) (fun _ _ => analyticAt_const) hc v]
    have hz : tangent (fun _ : Vec d => B) v = 0 := by ext i j; simp [tangent]
    rw [hz, zero_mul, add_zero]
  have hu := isUnit_iff_ne_zero.mpr hF₀
  rw [frameDerivative_apply, ← tangent_moving_frame hF hF₀ hA hA₀]
  apply (lowerCoordinates_eq_zero_iff a (F 0) _ hu).mp
  funext ij
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  have hz : (fun t => (B * C t) i j) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [he] with t ht
    simpa only [B, C, Matrix.mul_inv_rev, mul_assoc] using ht i j (Finset.mem_filter.mp hij).2
  change (B * (tangent C v * (F 0)⁻¹) * F 0) i j = 0
  rw [mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ hu, ← hm]
  unfold tangent
  rw [hz.fderiv_eq]
  simp

theorem rank_frameDerivative_le_of_triangular_lift (hG : RationalGroup G)
    (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hF₀ : (F 0).det ≠ 0)
    (hA : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hA₀ : A 0 = 1)
    (hg : ∀ᶠ t in 𝓝 0, A t ∈ G)
    (he : ∀ᶠ t in 𝓝 0, ∀ i j, a i < a j → ((A t * F 0)⁻¹ * F t) i j = 0) :
    Filtered.rank (parabolicSpace a (F 0)) (frameDerivative F).range ≤
      Filtered.rank (parabolicSpace a (F 0)) (lieSpace hG) := by
  let P := parabolicSpace a (F 0)
  have hs : (frameDerivative F).range.map P.mkQ ≤ (lieSpace hG).map P.mkQ := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨tangent A v, tangent_mem_lie hA hA₀ hg v, ?_⟩
    have h : P.mkQ (frameDerivative F v - tangent A v) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact frameDerivative_sub_mem_parabolic hF hF₀ hA hA₀ he v
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  rw [GraphTangent.rank_eq_finrank_map, GraphTangent.rank_eq_finrank_map]
  exact Int.ofNat_le.mpr (Submodule.finrank_mono hs)

/-- The frame and the translated center give the same filtration. -/
theorem rank_frameDerivative_le_of_lift (hG : RationalGroup G)
    (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hF₀ : (F 0).det ≠ 0)
    (hA : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hA₀ : A 0 = 1)
    (hg : ∀ᶠ t in 𝓝 0, A t ∈ G)
    (he : ∀ᶠ t in 𝓝 0, ∀ p, step a (F t) p = step a (A t * F 0) p) :
    Filtered.rank (parabolicSpace a (F 0)) (frameDerivative F).range ≤
      Filtered.rank (parabolicSpace a (F 0)) (lieSpace hG) := by
  apply rank_frameDerivative_le_of_triangular_lift hG hF hF₀ hA hA₀ hg
  have ha : (A 0).det ≠ 0 := by simp [hA₀]
  filter_upwards [he, (analytic_det_frame hA).continuousAt.eventually_ne ha] with t ht hd i j hij
  have hm := column_mem_step a (F t) j
  rw [ht] at hm
  have hu : IsUnit (A t * F 0).det := by
    rw [Matrix.det_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hd hF₀)
  exact (mem_step_iff a _ hu _ _).mp hm i hij.not_ge

end ZilberPink.Coordinates
