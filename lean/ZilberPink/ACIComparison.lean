import ZilberPink.ACIDual
import ZilberPink.ACIBoundary
import ZilberPink.ACBDisk
import ZilberPink.IntegralFlags

/-!
# Comparison for normalized Hodge norms

Both the squared norm of a fixed real vector and
its negative inverse power satisfy local harmonic
comparison. The power depends only on the labels
and the weight.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Filter Set FixedPart SplitAnalytic FiniteMonodromy PuncturedLine
open scoped Topology Matrix.Norms.Elementwise ComplexOrder

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {x : ℂ} (h : ∀ᶠ z in 𝓝 x, HorizontalAt w a Q H z)

include h

theorem continuousAt_weil : ContinuousAt (fun z => weilForm w a Q (H z)) x := by
  obtain ⟨F,hF,h₀,_⟩ := disk_frame h
  have h₁ : F 0 = H x := by simpa using h₀
  have hc : ContinuousAt F 0 := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hF.analytic i j).continuousAt
  obtain ⟨M,hM,_,he⟩ := exists_continuous_weilForm h.self_of_nhds.1.mem_polarizedFrames
  have ht : Tendsto (F ∘ offset x) (𝓝 x) (𝓝 (H x)) := by
    rw [← h₁]
    exact hc.tendsto.comp (tendsto_offset x)
  have hh : ContinuousAt (M ∘ F ∘ offset x) x := by
    simpa only [ContinuousAt,Function.comp_apply,offset_self,h₁] using hM.tendsto.comp ht
  apply hh.congr_of_eventuallyEq
  filter_upwards [h,ht.eventually he,(tendsto_offset x).eventually hF.flags] with z hz he hf
  exact (he _ hz.1 (by simpa only [Function.comp_apply,center_offset] using hf.2)).symm

theorem initial_bound :
    ∀ᶠ z in 𝓝 x, ∀ v : Vec r, sq w a Q (H z) v ≤ 5/4 * sq w a Q (H x) v := by
  let F := fun z => weilForm w a Q (H z)
  let L := fun z => F x + F x + F x + F x + F x - F z - F z - F z - F z
  have hf : ContinuousAt F x := continuousAt_weil h
  have hc : ContinuousAt L x := (((continuousAt_const.sub hf).sub hf).sub hf).sub hf
  have hx : L x = F x := by simp [L]
  have hp : (L x).PosDef := hx.symm ▸ weil_posDef h.self_of_nhds.1
  obtain ⟨ε,hε,he⟩ := MetricCompact.quadratic_lower_bound hp
  filter_upwards [hc.eventually he] with z hz v
  have hg : 0 ≤ MetricCompact.quadratic (L z) v := (mul_nonneg (_root_.sq_nonneg _) hε.le).trans (hz v)
  change MetricCompact.quadratic (F z) v ≤ 5/4 * MetricCompact.quadratic (F x) v
  simp only [L,MetricCompact.quadratic,sub_mulVec,add_mulVec,dotProduct_sub,dotProduct_add,Complex.sub_re,Complex.add_re] at hg ⊢
  linarith only [hg]

private theorem sum_support (S : Finset ℤ) (v : Vec r) :
    HarmonicSupport (fun z => ∑ p ∈ S, mass w a Q (H z) v p) x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,analyticAt_const,rfl,Eventually.of_forall fun _ => by simp⟩
  | @insert p S hp ih =>
    obtain ⟨b,hb,h₀,he⟩ := ((disk_support h v p).add (disk_support h v (p+1))).add ih
    refine ⟨b,hb,h₀,?_⟩
    filter_upwards [h,he] with z hz he
    simp only [Finset.sum_insert hp]
    rw [show mass w a Q (H z) v p = _ from energy_component hz.1 v p,
      show mass w a Q (H x) v p = _ from energy_component h.self_of_nhds.1 v p]
    exact he

theorem disk_sq (v : Vec r) (hv : star v = v) :
    ContinuousAt (fun z => sq w a Q (H z) v) x ∧ MaximumGerm (fun z => sq w a Q (H z) v) x := by
  obtain ⟨J⟩ := exists_layers w a
  have he : (fun z => ∑ p ∈ J.indices, mass w a Q (H z) v p) =ᶠ[𝓝 x] fun z => sq w a Q (H z) v := by
    filter_upwards [h] with z hz
    exact (J.total_eq zero_lt_one hz.1 hv).symm.trans (J.total_weil zero_lt_one hz.1 hv)
  have hc : Continuous (fun M : Mat r => MetricCompact.quadratic M v) :=
    Complex.continuous_re.comp (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  exact ⟨hc.continuousAt.comp (continuousAt_weil h),
    (sum_support h _ _).maximum.congr he⟩

theorem disk_ratio (v : Vec r) (hv : star v = v) {b : ℝ} (hb : 0 < b) :
    let u := fun z => sq w a Q (H z) v / b
    ContinuousAt u x ∧ MaximumGerm u x := by
  obtain ⟨hc,hm⟩ := disk_sq h v hv
  refine ⟨hc.div_const b,?_⟩
  exact (hm.const_mul (inv_pos.mpr hb)).congr (.of_forall fun _ => (div_eq_inv_mul ..).symm)

theorem disk_inverse (J : Layers w a) {e : ℝ} (he : 0 < e) (hD : (J.pencil e he).Good)
    (v : Vec r) (hv : star v = v) (hn : v ≠ 0) {b : ℝ} (hb : 0 < b) :
    let u := fun z => -((sq w a Q (H z) v / b)^(-e))
    ContinuousAt u x ∧ MaximumGerm u x := by
  obtain ⟨hc,hm,_⟩ := disk_potential h hD hv hn
  have hp : 0 < (b^(-e))⁻¹ := by positivity
  have hh : (fun z => (b^(-e))⁻¹ * (J.pencil e he).potential Q (H z) v) =ᶠ[𝓝 x]
      fun z => -((sq w a Q (H z) v / b)^(-e)) := by
    filter_upwards [h] with z hz
    rw [Real.div_rpow (sq_nonneg hz.1 v) hb.le,div_eq_inv_mul,Pencil.potential,J.total_weil he hz.1 hv,boundedPower,mul_neg]
    rfl
  exact ⟨(continuousAt_const.mul hc).congr_of_eventuallyEq hh.symm,(hm.const_mul hp).congr hh⟩

end ZilberPink.Coordinates.DiskMetric
