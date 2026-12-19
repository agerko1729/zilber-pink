import ZilberPink.ACBDisk
import ZilberPink.FlagSlice

/-!
# Holomorphic normalization of a horizontal disk

In the central marking, the normalized frame has strictly
lowering variable part. Its relative derivative at every
nearby point lowers the filtration by at most one.
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Filter Matrix PuncturedLine LowerGauge
open scoped Matrix.Norms.Elementwise Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H F : ℂ → Mat r} {x : ℂ}

theorem analytic_left (B : Mat r) (hf : AnalyticAt ℂ F x) : AnalyticAt ℂ (fun t => B * F t) x := by
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  refine Finset.analyticAt_fun_sum _ fun l _ => ?_
  exact analyticAt_const.fun_mul (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf l) j)

private theorem relative_deriv (h : HorizontalAt w a Q H x) (hf : AnalyticAt ℂ F x)
    (he : ∀ᶠ t in 𝓝 x, (F t).det ≠ 0 ∧ ∀ p, step a (F t) p = step a (H t) p)
    (i j : Fin r) (hi : a i < a j - 1) : deriv (fun t => ((F x)⁻¹ * F t) i j) x = 0 := by
  obtain ⟨_,B,hB⟩ := h
  have hc : AnalyticAt ℂ (F ∘ center x) 0 := hf.comp_of_eq (analytic_center x) (center_zero x)
  have hF : HorizontalFrame a (H ∘ center x) (F ∘ center x) :=
    hB.change_frame (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hc i) j) ((tendsto_center x).eventually he)
  have hd (l) : deriv (fun t => F t l j) x = tangent (F ∘ center x) (deriv (offset x) x) l j := by
    have hh := (hF.analytic l j).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq x
      (analytic_offset x).differentiableAt.hasDerivAt (offset_self x).symm
    simpa only [Function.comp_def,center_offset,tangent] using hh.deriv
  have ht := hF.horizontal (deriv (offset x) x) j
  simp only [Function.comp_apply,center_zero] at ht
  have hu := (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr he.self_of_nhds.1) _ _).mp ht i hi.not_ge
  have ha (l) := (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf l) j).differentiableAt
  change deriv (fun z => ∑ l, (F x)⁻¹ i l * F z l j) x = 0
  rw [deriv_fun_sum (fun l _ => (ha l).const_mul _)]
  simpa only [deriv_const_mul _ (ha _),hd,mulVec,dotProduct] using hu

theorem exists_normal (h : ∀ᶠ t in 𝓝 x, HorizontalAt w a Q H t) :
    ∃ R : ℂ → Mat r, AnalyticAt ℂ R x ∧ R x = 1 ∧ ∀ᶠ t in 𝓝 x,
      (R t).det ≠ 0 ∧ (∀ i j, a j ≤ a i → R t i j = (1 : Mat r) i j) ∧
      (∀ p, step a (H x * R t) p = step a (H t) p) ∧
      (∀ i j, a i < a j-1 → deriv (fun z => ((R t)⁻¹ * R z) i j) t = 0) := by
  obtain ⟨B,hB,h₀,_⟩ := disk_frame h
  let T := B ∘ offset x
  have he : T x = H x := by simp [T,h₀]
  have hc : AnalyticAt ℂ B 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hB.analytic i)
  have ht : AnalyticAt ℂ T x := hc.comp_of_eq (analytic_offset x) (offset_self x)
  let R := sliceCoordinates a (H x) ∘ T
  have hd := h.self_of_nhds.1.basis
  have hR : AnalyticAt ℂ R x := (analytic_sliceCoordinates a hd).comp_of_eq ht he
  have hRx : R x = 1 := by simp only [R,Function.comp_apply,he,sliceCoordinates_self a hd]
  have ht' : Filter.Tendsto T (𝓝 x) (𝓝 (H x)) := by rw [← he]; exact ht.continuousAt
  have hu := ht'.eventually (eventually_sliceCoordinates a hd)
  let F := fun t => H x * R t
  have hF : ∀ᶠ t in 𝓝 x, (F t).det ≠ 0 ∧ ∀ p, step a (F t) p = step a (H t) p := by
    filter_upwards [hu,(tendsto_offset x).eventually hB.flags] with t hr hb
    refine ⟨by rw [show F t = H x * R t from rfl,det_mul]; exact mul_ne_zero hd hr.1,fun p => ?_⟩
    exact (hr.2.2 p).trans (by simpa only [T,Function.comp_apply,center_offset] using hb.2 p)
  refine ⟨R,hR,hRx,?_⟩
  filter_upwards [h,hu,hF.eventually_nhds,hR.eventually_analyticAt] with t hp ht hf ha
  refine ⟨ht.1,ht.2.1,hf.self_of_nhds.2,fun i j hi => ?_⟩
  have hh := relative_deriv hp (analytic_left _ ha) hf i j hi
  have he' (z) : (F t)⁻¹ * F z = (R t)⁻¹ * R z := by
    unfold F
    rw [Matrix.mul_inv_rev,mul_assoc,← mul_assoc (H x)⁻¹,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mul]
  change deriv (fun z => ((F t)⁻¹ * F z) i j) t = 0 at hh
  simpa only [he'] using hh

end ZilberPink.Coordinates.HodgeMinors
