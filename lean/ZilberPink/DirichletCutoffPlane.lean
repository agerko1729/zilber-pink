import ZilberPink.DirichletCutoffRadial

/-!
# Smooth cutoffs of vanishing energy on any finitely punctured plane
-/

namespace ZilberPink.Energy.Dirichlet

open Function Set Filter
open MeasureTheory
open scoped Topology ContDiff
noncomputable section

open Metric
namespace LogCutoff

variable (P : Finset ℂ) {t : ℝ} (ht : 0 < t) {z : ℂ}

include ht in
theorem compact : HasCompactSupport (all P t) := by
  apply (isCompact_closedBall (0:ℂ) (Real.exp (2*t))).of_isClosed_subset (isClosed_tsupport _)
  intro u hu
  rw [mem_closedBall_zero_iff]
  by_contra! h
  have he := outer (show t < 2*t by linarith only [ht]) h
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hu
  filter_upwards [he] with v hv
  simp [all,outside,hv]

include ht in
theorem inside : tsupport (all P t) ⊆ (P : Set ℂ)ᶜ := by
  intro p hp hn
  have he := inner (show -2*t < -t by linarith only [ht]) (z := p-p) (by simp [Real.exp_pos])
  have hd : Continuous (fun u : ℂ => u-p) := continuous_id.sub continuous_const
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hp
  filter_upwards [(hd.tendsto p).eventually he] with u hu
  have hg : (∏ v ∈ P, innerStep t v u) = 0 := Finset.prod_eq_zero hn hu
  simp [all,hg]

theorem one (hz : z ∉ P) : ∀ᶠ t : ℝ in atTop, all P t =ᶠ[𝓝 z] fun _ => 1 := by
  have hf (p : (P : Set ℂ)) : ∀ᶠ t : ℝ in atTop, Real.exp (-t) < ‖z-p.val‖ := by
    have he : z ≠ p.val := fun h => hz (h.symm ▸ p.property)
    exact (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually
      (eventually_lt_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr he)))
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_exp_atTop.eventually (eventually_gt_atTop ‖z‖),
    eventually_all.mpr hf] with t ht h₀ h₁
  have ha := inner (show t < 2*t by linarith only [ht]) h₀
  have hb (p : (P : Set ℂ)) : ∀ᶠ u in 𝓝 z, innerStep t p u = 1 :=
    ((continuous_id.sub continuous_const).tendsto z).eventually
      (outer (show -2*t < -t by linarith only [ht]) (h₁ p))
  filter_upwards [ha,eventually_all.mpr hb] with u hu hv
  have he : (∏ p ∈ P, innerStep t p u) = 1 := Finset.prod_eq_one fun p hp => hv ⟨p,hp⟩
  simp [all,he,outside,hu]

end LogCutoff

theorem exists_cutoffSequence (P : Finset ℂ) : Nonempty (CutoffSequence (P : Set ℂ)ᶜ) := by
  let t := fun n : ℕ => (n:ℝ)+1
  have hp (n) : 0 < t n := by unfold t; positivity
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun _ : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨C,hC⟩ := LogCutoff.all_cost P
  let ψ := fun n => LogCutoff.all P (t n)
  have hc (n) := hC (t n) (hp n)
  refine ⟨⟨ψ,fun n => (hc n).smooth,fun n => (hc n).bounded,fun n => LogCutoff.compact P (hp n),
    fun n => LogCutoff.inside P (hp n),fun z hz => ht.eventually (LogCutoff.one P hz),?_⟩⟩
  have h : Tendsto (fun n => C/t n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  refine squeeze_zero (fun _ => integral_nonneg fun z => sq_nonneg _) (fun n => ?_) h
  exact (setIntegral_le_integral (hc n).integrable (.of_forall fun _ => sq_nonneg _)).trans (hc n).upper

end
end ZilberPink.Energy.Dirichlet
