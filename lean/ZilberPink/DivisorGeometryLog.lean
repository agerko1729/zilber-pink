import ZilberPink.DivisorGeometryCube

/-!
# Local logarithms for the ramified product of disks
-/

namespace ZilberPink.Coordinates.PuncturedCube

open Set Filter
open scoped Topology

variable {d m : ℕ}

noncomputable def log (t : Vec d) : Vec d := fun i => Complex.log (t i)

theorem exp_log {t : Vec d} (ht : t ∈ region d) : exp (log t) = t :=
  funext fun i => Complex.exp_log (ht i).1

noncomputable def cut (t : Vec d) : logRegion d := by
  classical
  exact if h : t ∈ logRegion d then ⟨t,h⟩ else base d

theorem val_cut {t : Vec d} (ht : t ∈ logRegion d) : (cut t).val = t := by
  rw [cut,dif_pos ht]

theorem continuousAt_cut {t : Vec d} (ht : t ∈ logRegion d) : ContinuousAt cut t := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  exact continuousAt_id.congr_of_eventuallyEq ((isOpen_logRegion.eventually_mem ht).mono fun _ h => val_cut h)

noncomputable def logScale (m : ℕ) (t : Vec d) : logRegion d := cut (scale m (log t))

theorem scale_mem (hm : 0 < m) {u : Vec d} (hu : exp u ∈ region d) : scale m u ∈ logRegion d :=
  exp_mem.mp (by rw [exp_scale]; exact power_mem hm hu)

theorem exp_logScale (hm : 0 < m) {t : Vec d} (ht : t ∈ region d) : exp (logScale m t).val = power m t := by
  rw [logScale,val_cut (scale_mem hm (by rwa [exp_log ht])),exp_scale,exp_log ht]

theorem local_logScale (hm : 0 < m) {z : Vec d} (hz : z ∈ region d) :
    ∃ g : Vec d → logRegion d, ContinuousAt g z ∧ g z = logScale m z ∧
      ∀ᶠ t in 𝓝 z, exp (g t).val = power m t ∧ ∃ a : Fin d → ℤ, g t = shift (m • a) (logScale m t) := by
  let b := fun (t : Vec d) i => Complex.log (t i / z i) + Complex.log (z i)
  have hb : AnalyticAt ℂ b z := by
    apply analyticAt_pi_iff.mpr
    intro i
    have h : AnalyticAt ℂ (fun t : Vec d => t i / z i) z :=
      (analyticAt_pi_iff.mp analyticAt_id i).div analyticAt_const (hz i).1
    exact ((analyticAt_clog Complex.one_mem_slitPlane).comp_of_eq h (div_self (hz i).1)).add analyticAt_const
  have he : b z = log z := by ext i; simp [b,log,(hz i).1]
  have hex {t : Vec d} (ht : t ∈ region d) : exp (b t) = t := by
    ext i
    change Complex.exp (Complex.log (t i / z i) + Complex.log (z i)) = t i
    rw [Complex.exp_add,Complex.exp_log (div_ne_zero (ht i).1 (hz i).1),Complex.exp_log (hz i).1,
      div_mul_cancel₀ _ (hz i).1]
  let g := cut ∘ scale m ∘ b
  have hc : Continuous (scale (d := d) m) := continuous_pi fun i => continuous_const.mul (continuous_apply i)
  have hg (t : Vec d) (ht : t ∈ region d) : scale m (b t) ∈ logRegion d := scale_mem hm (by rwa [hex ht])
  refine ⟨g,(continuousAt_cut (hg z hz)).comp_of_eq (hc.continuousAt.comp hb.continuousAt) rfl,
    congrArg (cut ∘ scale m) he,?_⟩
  filter_upwards [isOpen_region.eventually_mem hz] with t ht
  have hl : scale m (log t) ∈ logRegion d := scale_mem hm (by rwa [exp_log ht])
  obtain ⟨a,ha⟩ := exists_shift ((hex ht).trans (exp_log ht).symm)
  have hval : (g t).val = scale m (b t) := val_cut (hg t ht)
  refine ⟨by rw [hval,exp_scale,hex ht],a,Subtype.ext ?_⟩
  change (g t).val = (cut (scale m (log t))).val + delta (m • a)
  rw [hval,val_cut hl,ha,scale_delta]

end ZilberPink.Coordinates.PuncturedCube
