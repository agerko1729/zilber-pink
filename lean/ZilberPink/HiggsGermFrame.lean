import ZilberPink.ACHNormal
import ZilberPink.FiltrationSections
import ZilberPink.EAInverse
import ZilberPink.FAProjector

/-!
# Lifting and projecting a section modulo a higher step

The moving upper columns and the central lower columns
give an analytic frame for the local splitting.
-/

namespace ZilberPink.Coordinates.HiggsGerm

open Set Matrix Filter SplitAnalytic FixedPart PuncturedLine HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {F H : ℂ → Mat r} {x : ℂ} {v : ℂ → Vec r}

theorem derivative (hb : HorizontalAt w a Q H x) (hv : AnalyticAt ℂ v x)
    (he : ∀ᶠ z in 𝓝 x, v z ∈ step a (H z) p) : deriv v x ∈ step a (H x) (p-1) := by
  obtain ⟨_,B,hB⟩ := hb
  have hc := hv.comp_of_eq (analytic_center x) (center_zero x)
  have hd := hB.sections p (v ∘ center x) hc ((tendsto_center x).eventually he) (deriv (offset x) x)
  have hh := hc.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq x
    (analytic_offset x).differentiableAt.hasDerivAt (offset_self x).symm
  rw [← hh.deriv] at hd
  simpa only [Function.comp_def,center_offset,center_zero] using hd

theorem exists_frame (hb : ∀ᶠ z in 𝓝 x, HorizontalAt w a Q H z) :
    ∃ F : ℂ → Mat r, AnalyticAt ℂ F x ∧ F x = H x ∧
      ∀ᶠ z in 𝓝 x, (F z).det ≠ 0 ∧ ∀ p, step a (F z) p = step a (H z) p := by
  obtain ⟨R,hr,h₀,he⟩ := exists_normal hb
  refine ⟨fun z => H x * R z,analytic_left _ hr,by simp [h₀],?_⟩
  filter_upwards [he] with z hz
  rw [det_mul]
  exact ⟨mul_ne_zero hb.self_of_nhds.1.basis hz.1,hz.2.2.1⟩

theorem analytic_mulVec (h : AnalyticAt ℂ F x) (hv : AnalyticAt ℂ v x) :
    AnalyticAt ℂ (fun z => (F z).mulVec (v z)) x :=
  analyticAt_pi_iff.mpr fun i => Finset.analyticAt_fun_sum Finset.univ fun j _ =>
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h i) j).fun_mul (analyticAt_pi_iff.mp hv j)

theorem analytic_projection (h : AnalyticAt ℂ F x) (hd : (F x).det ≠ 0) (hv : AnalyticAt ℂ v x) :
    AnalyticAt ℂ (fun z => (projector a (F z) p).mulVec (v z)) x := by
  simp only [projector,op,← mulVec_mulVec]
  exact analytic_mulVec h (analytic_mulVec analyticAt_const (analytic_mulVec ((analytic_inv_frame_at hd).comp h) hv))

private theorem columns_incl {B C : Mat r} {S : Set (Fin r)} (he : ∀ i j, j ∈ S → C i j = B i j) :
    columnSpace B S ⊆ columnSpace C S := by
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨u,hu,funext fun i => ?_⟩
  change (∑ j, C i j * u j) = ∑ j, B i j * u j
  refine Finset.sum_congr rfl fun j _ => ?_
  change C i j * u j = B i j * u j
  by_cases hj : j ∈ S
  · rw [he i j hj]
  rw [hu j hj,mul_zero,mul_zero]

theorem exists_cut (p : ℤ) (hb : ∀ᶠ z in 𝓝 x, HorizontalAt w a Q H z) (hv : AnalyticAt ℂ v x) :
    ∃ f : ℂ → Vec r, AnalyticAt ℂ f x ∧ f x = (projector a (H x) p).mulVec (v x) ∧
      ∀ᶠ z in 𝓝 x, f z ∈ step a (H z) p ∧ v z - f z ∈ columnSpace (H x) {i | a i < p} ∧
        deriv f z ∈ step a (H z) (p-1) := by
  obtain ⟨F,hF,h₀,he⟩ := exists_frame hb
  let B : ℂ → Mat r := fun t i j => if p ≤ a j then F t i j else H x i j
  have ha : AnalyticAt ℂ B x := by
    refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
    by_cases hj : p ≤ a j
    · simpa only [B,if_pos hj] using analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF i) j
    simp only [if_neg hj]
    exact analyticAt_const
  have hB : B x = H x := by ext i j; simp [B,h₀]
  have hd := hb.self_of_nhds.1.basis
  let f := fun z => (projector a (B z) p).mulVec (v z)
  have hf : AnalyticAt ℂ f x := analytic_projection ha (hB.symm ▸ hd) hv
  have hu : ∀ᶠ z in 𝓝 x, f z ∈ step a (H z) p := by
    filter_upwards [he] with z hz
    rw [← hz.2 p]
    exact columns_incl (fun _ _ hj => (if_pos hj).symm) (projection_mem a (B z) p (v z))
  refine ⟨f,hf,by simp only [f,hB],?_⟩
  have hne := (continuous_id.matrix_det.continuousAt.comp ha.continuousAt).eventually_ne (hB.symm ▸ hd)
  filter_upwards [hb,hu.eventually_nhds,hf.eventually_analyticAt,hne] with z hb hu hf hz
  exact ⟨hu.self_of_nhds,columns_incl (fun _ _ hj => (if_neg (not_le.mpr hj)).symm)
    (projection_residual hz a p (v z)),derivative hb hf hu⟩

end
end ZilberPink.Coordinates.HiggsGerm
