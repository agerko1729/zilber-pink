import ZilberPink.ClosedFamilyLimit
import ZilberPink.PointMotionBound
import ZilberPink.LiftWallFrame

/-! Metric comparisons and limits on a common disk.
The estimates require no smoothness of the splitting frames. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {α : Type} {l : Filter α} {H : α → ℂ → Mat r} {B : Mat r} {x : ℂ} {U : Set ℂ}

theorem horizontal_source {F : ℂ → Mat r} (h : HorizontalAt w a Q F x) : WeightEstimate.MarkedSource w a Q F x := by
  refine ⟨h.1,fun g hg h₀ => ?_⟩
  obtain ⟨B,hB⟩ := h.2
  let q := offset x ∘ g
  have hq : AnalyticAt ℂ q 0 := (analytic_offset x).comp_of_eq hg h₀
  have he : q 0 = 0 := by simp [q,h₀]
  exact ⟨B ∘ q,by simpa only [q,comp_def,center_offset] using hB.pull_analytic hq he⟩

theorem majorizes_local (ho : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∀ (F : ℂ → Mat r), (∀ z ∈ U, HorizontalAt w a Q F z) →
      Majorizes w a Q (F y) (F x) (5/4) := by
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp ho
  obtain ⟨L,hL,hh⟩ := exists_disk_bound w a
  let s := R/(2*L)
  have hs : 0 < s := div_pos hR (by linarith)
  have he : L*s = R/2 := by unfold s; field_simp
  filter_upwards [Metric.ball_mem_nhds x hs] with y hy F hF
  have hv : Controlled w a Q (fun t => F (x+t)) s := by
    apply hh _ _ _ hs
    intro z hz
    have ht : x+z ∈ Metric.ball x R := by simpa [Metric.mem_ball,dist_eq_norm] using hz.trans_lt (by linarith [he])
    filter_upwards [(continuousAt_const.add continuousAt_id).eventually (Metric.isOpen_ball.eventually_mem ht)] with t ht
    exact (horizontalAt_translate x).mpr (hF _ (h ht))
  have hy' : ‖y-x‖ ≤ s := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hy).le
  simpa only [add_sub_cancel,add_zero,Majorizes] using hv (y-x) hy'

theorem grade_local (ho : U ∈ 𝓝 x) {D ε : ℝ} (hd : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ (F : ℂ → Mat r), (∀ z ∈ U, HorizontalAt w a Q F z) →
      (∀ i, (weilForm w a Q (F x) i i).re ≤ D) →
      (∀ i, (weilForm w a Q (F y) i i).re ≤ 2*D) ∧ ‖grade w a (F y) - grade w a (F x)‖ < ε := by
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp ho
  obtain ⟨s,C,hs,_,hC,hh⟩ := exists_grade_distance w a Q
  obtain ⟨t,ht,h₁,h₂⟩ : ∃ t : ℝ, 0 < t ∧ t < s ∧ C*D^2*t < ε := by
    have he := (show ContinuousAt (fun t : ℝ => C*D^2*t) 0 by fun_prop).eventually
      (eventually_lt_nhds (show C*D^2*0 < ε by simpa))
    exact (eventually_mem_nhdsWithin.and (((eventually_lt_nhds hs).and he).filter_mono
      (nhdsWithin_le_nhds (s:=Ioi 0)))).exists
  filter_upwards [Metric.ball_mem_nhds x (mul_pos hR ht)] with y hy F hF hD
  let k := (y-x)/(t:ℂ)
  let g := fun z : ℂ => x+k*z
  have hk : ‖k‖ < R := by
    rw [show k = _/_ from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_lt_iff₀ ht]
    simpa [dist_eq_norm] using Metric.mem_ball.mp hy
  have ga : g 0 = x := by simp [g]
  have gb : g t = y := by simp [g,k,ht.ne']
  have hfg : ∀ z ∈ Metric.ball 0 1, HorizontalAt w a Q (F ∘ g) z := by
    intro z hz
    have hv : g z ∈ Metric.ball x R := by
      have hu := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg k)
      simpa [Metric.mem_ball,dist_eq_norm,g] using (show ‖k‖ * ‖z‖ < R by linarith only [hu,hk])
    exact (horizontal_source (hF _ (h hv))).curve (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id))
  have he := hh _ hfg D hd (by simpa only [Function.comp_apply,ga] using hD) t ⟨ht.le,h₁.le⟩
  simp only [Function.comp_apply,ga,gb] at he
  exact ⟨he.1,he.2.trans_lt h₂⟩

theorem parts_local (ho : U ∈ 𝓝 x) (hH : ∀ᶠ i in l, ∀ z ∈ U, HorizontalAt w a Q (H i) z)
    (hb : Bounded l w a Q (fun i => H i x)) (hB : Polarized w a Q B)
    (ht : Tendsto (fun i => parts a (H i x)) l (𝓝 (parts a B))) :
    Tendsto (fun t : α × ℂ => parts a (H t.1 t.2)) (l ×ˢ 𝓝 x) (𝓝 (parts a B)) := by
  obtain ⟨D,hD,h⟩ := hb
  let g := l ×ˢ 𝓝 x
  let A := fun t : α × ℂ => H t.1 t.2
  let C := fun t : α × ℂ => H t.1 x
  have hv : ∀ᶠ t in g, Polarized w a Q (A t) ∧ Polarized w a Q (C t) := by
    filter_upwards [tendsto_fst.eventually hH,tendsto_snd.eventually ho] with t hH ho'
    exact ⟨(hH _ ho').1,(hH _ (mem_of_mem_nhds ho)).1⟩
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in g, (∀ i, (weilForm w a Q (A t) i i).re ≤ 2*D) ∧
      ‖grade w a (A t) - grade w a (C t)‖ < ε := by
    filter_upwards [tendsto_fst.eventually hH,tendsto_fst.eventually h,
      tendsto_snd.eventually (grade_local (w:=w) (a:=a) (Q:=Q) ho hD hε)] with t hi hi' he
    exact he _ hi hi'
  have hA : Bounded g w a Q A := ⟨2*D,by positivity,(he 1 zero_lt_one).mono fun _ h => h.1⟩
  exact hA.same_limit hB (hv.mono fun _ h => h.1) (hv.mono fun _ h => h.2) (ht.comp tendsto_fst)
    (Metric.tendsto_nhds.mpr fun ε hε => (he ε hε).mono fun _ h => by simpa using h.2)

end
end ZilberPink.Coordinates.ClosedFamily
