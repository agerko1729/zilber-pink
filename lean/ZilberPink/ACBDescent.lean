import ZilberPink.ACBPower
import ZilberPink.CurveParameter

/-!
# Descent from the ramified disk

Continuity and analyticity at the center descend
through the finite power substitution.
-/

namespace ZilberPink.Energy.Hermitian.EndCover

open Filter
open scoped Topology

variable {p : ℂ} {r : ℝ} {m : ℕ}

theorem powerDisk_zero (hm : 0 < m) : powerDisk p r m 0 = p := by
  simp [powerDisk,hm.ne']

theorem powerDisk_ne (hr : 0 < r) {t : ℂ} (ht : t ≠ 0) : powerDisk p r m t ≠ p := by
  simp [powerDisk,hr.ne',ht]

theorem map_nhds_powerDisk (hr : 0 < r) (hm : 0 < m) :
    map (powerDisk p r m) (𝓝 0) = 𝓝 p := by
  have h := analytic_powerDisk p r m 0
  refine le_antisymm (by simpa only [powerDisk_zero hm] using h.continuousAt.tendsto) ?_
  rcases h.eventually_constant_or_nhds_le_map_nhds with h | h
  · obtain ⟨z,hz,he⟩ := (eventually_mem_nhdsWithin.and (h.filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0))).exists
    exact (powerDisk_ne hr hz (he.trans (powerDisk_zero hm))).elim
  · simpa only [powerDisk_zero hm] using h

theorem continuousAt_of_powerDisk {Y : Type*} [TopologicalSpace Y] {f : ℂ → Y}
    (hr : 0 < r) (hm : 0 < m) (h : ContinuousAt (f ∘ powerDisk p r m) 0) : ContinuousAt f p := by
  change map f (𝓝 p) ≤ 𝓝 (f p)
  rw [← map_nhds_powerDisk hr hm,map_map]
  simpa only [Function.comp_apply,powerDisk_zero hm] using h.tendsto

theorem analyticAt_of_powerDisk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hr : 0 < r) (hm : 0 < m) (h : AnalyticAt ℂ (f ∘ powerDisk p r m) 0) : AnalyticAt ℂ f p := by
  let c := (r : ℂ) * Complex.I
  have hc : c ≠ 0 := by simp [c,hr.ne']
  have ha : AnalyticAt ℂ (fun z => f (p+c*z)) 0 := ComplexGerms.analyticAt_of_comp_pow hm h
  have hb : AnalyticAt ℂ (fun z => (z-p)/c) p := (analyticAt_id.sub analyticAt_const).div analyticAt_const hc
  apply (ha.comp_of_eq hb (by simp)).congr
  exact .of_forall fun z => by simp [mul_div_cancel₀ _ hc]

end ZilberPink.Energy.Hermitian.EndCover
