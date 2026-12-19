import ZilberPink.ACBMaximum

/-!
# Comparison on disks

A local maximum principle above a threshold
suffices for comparison with boundary values.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Filter Set Metric
open scoped Topology

variable {u v : ℂ → ℝ} {x : ℂ}

theorem MaximumGerm.congr (h : MaximumGerm u x) (he : u =ᶠ[𝓝 x] v) : MaximumGerm v x := by
  intro b hb hm
  have hh : IsLocalMax (fun z => u z + (b z).re) x := by
    filter_upwards [hm,he] with z hz he'
    change u z + _ ≤ u x + _
    rwa [he',he.self_of_nhds]
  filter_upwards [h b hb hh,he] with z hz he'
  rwa [he',he.self_of_nhds] at hz

theorem MaximumGerm.const_mul (h : MaximumGerm u x) {c : ℝ} (hc : 0 < c) :
    MaximumGerm (fun z => c * u z) x := by
  intro b hb hm
  let g := fun z => (↑(c⁻¹) : ℂ) * b z
  have he (z) : c * (u z + (g z).re) = c * u z + (b z).re := by
    simp only [g,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      mul_add,mul_inv_cancel_left₀ hc.ne']
  have hh : IsLocalMax (fun z => u z + (g z).re) x := by
    filter_upwards [hm] with z hz
    apply le_of_mul_le_mul_left _ hc
    change c * (u z + (g z).re) ≤ c * (u x + (g x).re)
    rwa [he,he]
  filter_upwards [h g (analyticAt_const.mul hb) hh] with z hz
  rw [← he,← he,hz]

theorem bound_of_max {R m : ℝ} (hr : 0 < R)
    (hc : ∀ z : ℂ, ‖z‖ ≤ R → ContinuousAt u z)
    (hm : ∀ z : ℂ, ‖z‖ < R → m < u z → IsLocalMax u z → ∀ᶠ t in 𝓝 z, u t = u z)
    (hb : ∀ z : ℂ, ‖z‖ = R → u z ≤ m) (hx : ‖x‖ ≤ R) : u x ≤ m := by
  let D := closedBall (0 : ℂ) R
  have hD (z) : z ∈ D ↔ ‖z‖ ≤ R := by simp [D]
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn ⟨x,(hD _).mpr hx⟩
    (fun y hy => (hc y ((hD _).mp hy)).continuousWithinAt)
  apply le_trans (hmax ((hD _).mpr hx))
  by_contra! ht
  let P := fun y : D => u y.val = u z
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    have hy := (hD _).mp y.property
    by_cases he : u y.val = u z
    · have hlt : ‖y.val‖ < R := lt_of_le_of_ne hy (fun hh => ht.not_ge (he ▸ hb _ hh))
      have hh : IsLocalMax u y.val := by
        filter_upwards [continuousAt_id.norm.eventually_lt continuousAt_const hlt] with t ht
        exact (hmax ((hD _).mpr ht.le)).trans_eq he.symm
      have hv := hm _ hlt (he.symm ▸ ht) hh
      filter_upwards [(continuous_subtype_val.tendsto y).eventually hv] with t ht
      exact propext ⟨fun _ => he,fun _ => ht.trans he⟩
    filter_upwards [((hc _ hy).comp continuous_subtype_val.continuousAt).eventually_ne he] with t ht
    exact propext ⟨fun h => (ht h).elim,fun h => (he h).elim⟩
  letI : PreconnectedSpace D := Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hR : ‖(R : ℂ)‖ = R := by simp [hr.le,abs_of_nonneg]
  have he : P ⟨(R : ℂ),(hD _).mpr hR.le⟩ :=
    (hl.apply_eq_of_preconnectedSpace ⟨z,hz⟩ ⟨(R : ℂ),(hD _).mpr hR.le⟩) ▸ rfl
  exact ht.not_ge (he.symm.le.trans (hb _ hR))

theorem le_on_disk {R m : ℝ} (hr : 0 < R)
    (hc : ∀ z : ℂ, ‖z‖ ≤ R → ContinuousAt u z ∧ MaximumGerm u z)
    (hb : ∀ z : ℂ, ‖z‖ = R → u z ≤ m) (hx : ‖x‖ ≤ R) : u x ≤ m := by
  apply bound_of_max hr (fun z hz => (hc z hz).1) _ hb hx
  intro z hz _ hm
  simpa only [Complex.zero_re,add_zero] using
    (hc z hz.le).2 (fun _ => 0) analyticAt_const (by simpa using hm)

end ZilberPink.Coordinates.PuncturedLine
