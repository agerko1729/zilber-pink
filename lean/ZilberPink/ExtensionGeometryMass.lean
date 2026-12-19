import ZilberPink.ExtensionGeometryDisk
import ZilberPink.PeriodRank

/-!
# Comparing Hodge masses along translated disks

In a single marking, a polarized limit along one generic
line bounds every cluster mass in several parameters.
-/

namespace ZilberPink.Coordinates.HorizontalExtension

open PuncturedLine Set Filter Metric ComplexGerms FixedPart
open scoped Topology Matrix.Norms.Elementwise

variable {r d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec d → Mat r} {x : Vec d}

def MarkedAt (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : Vec d → Mat r) (x : Vec d) : Prop :=
  Polarized w a Q (H x) ∧ ∃ F, HorizontalFrame a (fun t => H (x+t)) F

theorem continuousAt_parts (h : ∀ᶠ y in 𝓝 x, MarkedAt w a Q H y) :
    ContinuousAt (fun y => parts a (H y)) x := by
  obtain ⟨_,F,hF⟩ := h.self_of_nhds
  have ht : Tendsto (fun y : Vec d => y-x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (show Continuous (fun y : Vec d => y-x) by fun_prop).tendsto x
  have hc : ContinuousAt F 0 := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hF.analytic i j).continuousAt
  have he : ∀ᶠ y in 𝓝 x, (F (y-x)).det ≠ 0 ∧ ∀ p, step a (F (y-x)) p = step a (H y) p := by
    simpa only [add_sub_cancel] using ht.eventually hF.flags
  have hg := continuousAt_projector (hc.comp_of_eq (continuousAt_id.sub continuousAt_const) (sub_self x))
    he (h.mono fun _ hh => hh.1)
  exact continuousAt_pi.mpr fun p => (hg p).sub (hg (p+1))

theorem MarkedAt.line {v : Vec d} {z : ℂ} (h : MarkedAt w a Q H (x + z • v)) :
    HorizontalAt w a Q (fun t => H (x+t • v)) z := by
  obtain ⟨hb,F,hF⟩ := h
  let L : Vec 1 →L[ℂ] Vec d := (ContinuousLinearMap.proj 0).smulRight v
  have he : (fun t => H (x+t • v)) ∘ center z = (fun t => H (x + z • v + t)) ∘ L := by
    funext t
    change H (x + (z + t 0) • v) = H ((x + z • v) + t 0 • v)
    rw [add_smul,add_assoc]
  exact ⟨hb,F ∘ L,he.symm ▸ hF.comp_linear L⟩

private theorem line_mem {v y : Vec d} {R : ℝ} (hv : ‖v‖ < R/2)
    (hy : y ∈ ball x (R/2)) {z : ℂ} (hz : ‖z‖ ≤ 1) : y + z • v ∈ ball x R := by
  have hb : ‖z • v‖ ≤ ‖v‖ := by
    rw [norm_smul]
    simpa using mul_le_mul_of_nonneg_right hz (norm_nonneg v)
  rw [mem_ball,dist_eq_norm] at hy ⊢
  rw [show y + z • v - x = (y-x) + z • v by abel]
  linarith only [hy,hv,hb,norm_add_le (y-x) (z • v)]

theorem exists_mass_upper (h : ∀ᶠ y in generic x, MarkedAt w a Q H y) :
    ∃ B : Mat r, Polarized w a Q B ∧ ∀ (v : Vec r) (p : ℤ) (m : ℝ),
      mass w a Q B v p < m → ∀ᶠ y in generic x, mass w a Q (H y) v p ≤ m := by
  obtain ⟨e,he,hn,hh⟩ := h
  obtain ⟨R,hR,hreg⟩ := Metric.mem_nhds_iff.mp (he.eventually_analyticAt.and hh)
  obtain ⟨b,hb,hb'⟩ := (hn.and_eventually (ball_mem_nhds x (half_pos hR))).exists
  let L := fun y (z : ℂ) => y + z • (b-x)
  have hL (y) (z) : AnalyticAt ℂ (L y) z := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hb'' : ‖b-x‖ < R/2 := by simpa [dist_eq_norm] using hb'
  have hm {y} (hy : y ∈ ball x (R/2)) {z : ℂ} (hz : ‖z‖ ≤ 1) : L y z ∈ ball x R := line_mem hb'' hy hz
  have hx : x ∈ ball x (R/2) := mem_ball_self (half_pos hR)
  have ha {y} (hy : y ∈ ball x (R/2)) : AnalyticOnNhd ℂ (e ∘ L y) (closedBall 0 1) :=
    fun z hz => (hreg (hm hy (by simpa using hz))).1.comp (hL y z)
  have ht : ∀ᶠ z in 𝓝[≠] (0 : ℂ), e (L x z) ≠ 0 := by
    apply (ha hx 0 (by simp)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro hz
    have hb' := (ha hx).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
      (mem_closedBall_self zero_le_one) hz (show (1 : ℂ) ∈ closedBall 0 1 by simp)
    exact hb (by simpa [L] using hb')
  have hreg' {y} (hy : y ∈ ball x (R/2)) (z : ℂ) (hz : z ∈ ball 0 1) (hne : e (L y z) ≠ 0) :
      HorizontalAt w a Q (H ∘ L y) z :=
    ((hreg (hm hy (by simpa using ball_subset_closedBall hz))).2 hne).line
  have hD : HorizontalDisk w a Q (H ∘ L x) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ zero_lt_one),ht] with z hz ht
    exact hreg' hx z hz ht
  obtain ⟨B,hB,ht'⟩ := hD.exists_limiting_frame
  refine ⟨B,hB,fun v p m hlt => ?_⟩
  let u := fun y => mass w a Q (H y) v p
  have ht'' : Tendsto (u ∘ L x) (𝓝[≠] 0) (𝓝 (mass w a Q B v p)) := by
    simpa only [Function.comp_def,componentMass_parts] using (continuous_componentMass w Q p v).continuousAt.tendsto.comp ht'
  obtain ⟨t,ht₀,hbnd⟩ := puncturedRadius (ht.and (ht''.eventually_lt_const hlt))
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min ht₀ zero_lt_one)
  have hs₁ := hs'.trans_le (min_le_right _ _)
  have hc : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere (0 : ℂ) s, e (L y z) ≠ 0 ∧ u (L y z) ≤ m := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro z hz
    have heq : ‖z‖ = s := by simpa using hz
    obtain ⟨hne,hlt⟩ := hbnd z (norm_pos_iff.mp (heq.symm ▸ hs)) (heq.le.trans (hs'.le.trans (min_le_left _ _)))
    have hx' := hm hx (heq.le.trans hs₁.le)
    have hne' := (hreg hx').1.continuousAt.eventually_ne hne
    have hu : ContinuousAt u (L x z) := by
      have hparts := continuousAt_parts (((isOpen_ball.eventually_mem hx').and hne').mono fun _ h => (hreg h.1).2 h.2)
      simpa only [Function.comp_def,componentMass_parts] using (continuous_componentMass w Q p v).continuousAt.comp hparts
    have hl : ContinuousAt (fun t : Vec d × ℂ => L t.1 t.2) (x,z) := by unfold L; fun_prop
    exact hl.tendsto.eventually (hne'.and ((hu.eventually_lt continuousAt_const hlt).mono fun _ h => h.le))
  refine ⟨e,he,hn,?_⟩
  filter_upwards [hc,ball_mem_nhds _ (half_pos hR)] with y hy hy' hne
  simpa only [Function.comp_apply,L,zero_smul,add_zero] using
    disk_mass_le ((ha hy').mono ball_subset_closedBall) (by simpa [L] using hne) (hreg' hy') v p hs hs₁
      (fun z hz => hy z (by simpa using hz))

end ZilberPink.Coordinates.HorizontalExtension
