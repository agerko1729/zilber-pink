import ZilberPink.RealScaleBaire

/-!
# Countable avoidance on a conjugation-invariant prime locus with a real chart
-/

namespace ZilberPink.Precision.RealScale

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Metric
variable {k : ℕ}

open PrimeChart MvPolynomial
variable {s : ℕ} {x : Vec k} {P : Spec k} (C : LocalChart (PrimeChart.locus P) x s)

theorem realSlice_iff {y : Vec k} : y ∈ realSlice k ↔ star y = y := by
  constructor
  · intro h
    funext i
    exact Complex.ext rfl (by change -(y i).im = (y i).im;rw [h i,neg_zero])
  intro h i
  have he := congrArg (fun z : Vec k => (z i).im) h
  change -(y i).im = (y i).im at he
  linarith

theorem real_chart (hr : x ∈ realSlice k) (hp : MapsTo star (PrimeChart.locus P) (PrimeChart.locus P)) :
    ∀ᶠ t in 𝓝 (0 : Vec s), t ∈ realSlice s → C.g t ∈ realSlice k := by
  have hc : Tendsto (fun t => star (C.g t)) (𝓝 0) (𝓝 x) := by
    simpa only [C.center,realSlice_iff.mp hr] using C.analytic.continuousAt.star.tendsto
  filter_upwards [C.coords,C.lands,hc.eventually C.recover] with t ht hl he ht'
  apply realSlice_iff.mpr
  have hh : star (C.g t) ∘ C.idx - x ∘ C.idx = t := by
    change star (C.g t ∘ C.idx) - x ∘ C.idx = t
    rw [ht,star_add,realSlice_iff.mp ht']
    change star x ∘ C.idx + t - x ∘ C.idx = t
    rw [realSlice_iff.mp hr,add_sub_cancel_left]
  rw [hh] at he
  exact (he (hp hl)).symm

theorem chart_avoids (hx : x ∈ PrimeChart.locus P) {U : Set (Vec s)} (hU : U ∈ 𝓝 0)
    {p : Pol k} (hp : p ∉ P.asIdeal) : ∃ t ∈ U, eval (C.g t) p ≠ 0 := by
  let g := fun y : Vec k => y ∘ C.idx - x ∘ C.idx
  have hc : Continuous g := (continuous_pi fun i => continuous_apply (C.idx i)).sub continuous_const
  have hh : ∀ᶠ y in 𝓝 x, g y ∈ U := hc.continuousAt (by simpa only [g,sub_self] using hU)
  obtain ⟨u,_,_,hu⟩ := exists_arc_ne P hx hp (hh.and C.recover)
  obtain ⟨⟨ht,he⟩,hl,hv⟩ := hu 1 ⟨zero_lt_one,le_rfl⟩
  exact ⟨_,ht,(he hl).symm ▸ hv⟩

include C in
theorem chart_countable (hx : x ∈ PrimeChart.locus P) (hr : x ∈ realSlice k) (hp : MapsTo star (PrimeChart.locus P) (PrimeChart.locus P))
    {S : Set (Pol k)} (hS : S.Countable) (h : ∀ p ∈ S, p ∉ P.asIdeal) :
    ∃ y ∈ PrimeChart.locus P, y ∈ realSlice k ∧ ∀ p ∈ S, eval y p ≠ 0 := by
  letI := hS.to_subtype
  obtain ⟨r,hr',hu⟩ := Metric.mem_nhds_iff.mp (C.analytic.eventually_analyticAt.and (C.lands.and (real_chart C hr hp)))
  obtain ⟨t,ht,he,hn⟩ := real_avoid isOpen_ball (isConnected_ball hr').isPreconnected (mem_ball_self hr')
    (fun (p : S) z => eval (C.g z) p.val)
    (fun p z hz => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hu hz).1) p.val)
    (fun p => chart_avoids C hx (ball_mem_nhds _ hr') (h p.val p.property))
  exact ⟨C.g t,(hu ht).2.1,(hu ht).2.2 he,fun p hp => hn ⟨p,hp⟩⟩
end
end ZilberPink.Precision.RealScale
