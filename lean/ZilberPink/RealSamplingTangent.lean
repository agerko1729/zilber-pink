import ZilberPink.RealSamplingSheet
import ZilberPink.RealSamplingDifferential

/-!
# A real local maximum annihilates the complex tangent of the exact low locus
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates MvPolynomial PrimeChart Separation
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} (N : MaximalSystem L u x)

theorem tangent_zero_of_real_max (hu : Tendsto u (L : Filter ℕ) atTop)
    (hx : ∀ᶠ a in (L : Filter ℕ), star (x a) = x a) (i : Fin n)
    (hm : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (x a),
      w ∈ PrimeChart.locus (N.prime a) → star w = w → (w i).re ≤ (x a i).re) :
    ∀ᶠ a in (L : Filter ℕ), ∀ v ∈ zariskiTangent (N.prime a) (x a), v i = 0 := by
  filter_upwards [hx,hm,N.conjugate_rows hu hx,N.system.zero] with a hx hm hc hz
  obtain ⟨j,R,⟨F⟩⟩ := N.exists_local_sheet a hz
  let b := x a ∘ j
  let π := ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) i
  have hf := F.analytic b (Metric.mem_ball_self F.pos)
  have ht : Tendsto F.lift (𝓝 b) (𝓝 (x a)) := by simpa only [b,F.center] using hf.continuousAt.tendsto
  let f := π ∘ F.lift
  have hh : DifferentiableAt ℂ f b := π.differentiableAt.comp _ hf.differentiableAt
  have he : fderiv ℂ f b = 0 := by
    have hb : star b = b := congrArg (fun t : Vec n => t ∘ j) hx
    apply RealSampling.differential_zero hb hh
    filter_upwards [ht.eventually hm,Metric.ball_mem_nhds b F.pos] with t ht hR he
    have hr := F.real_lift hx hc hR he
    refine ⟨congrFun hr i,?_⟩
    change (F.lift t i).re ≤ (F.lift (x a ∘ j) i).re
    rw [F.center]
    exact ht (F.mem_locus hR) hr
  let C := N.chart a
  let q := selectMap j ∘ C.c
  have hq : q 0 = b := congrArg (selectMap j) C.center
  have hd : DifferentiableAt ℂ q 0 := (selectMap j).differentiableAt.comp _ C.analytic.differentiableAt
  have ht : Tendsto C.c (𝓝 0) (𝓝 (x a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have hv : π ∘ C.c =ᶠ[𝓝 0] f ∘ q := by
    have hh : 0 < 32*((1+dimension N.s)*R) := by have := F.pos; positivity
    filter_upwards [C.eventually_locus hz,ht.eventually (Metric.ball_mem_nhds _ hh)] with t ht hR
    exact congrArg π (F.recovers _ hR (fun i hi => ht _ (C.row_mem hz hi))).symm
  have he' := hv.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp _ π.differentiableAt C.analytic.differentiableAt,π.fderiv,
    fderiv_comp _ (hq.symm ▸ hh) hd,hq,he,ContinuousLinearMap.zero_comp] at he'
  rw [show N.prime a = C.prime from rfl,C.zariskiTangent_eq hz]
  rintro _ ⟨v,rfl⟩
  exact DFunLike.congr_fun he' v

end
end ZilberPink.Precision.Locus.MaximalSystem
