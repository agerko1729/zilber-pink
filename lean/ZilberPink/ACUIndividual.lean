import ZilberPink.ACUImmersion
import ZilberPink.ACUIdentification
import ZilberPink.ACUSource
import ZilberPink.ACIEscape
import ZilberPink.ACUEnds

/-!
# Regular individual period germs at an escaping end

Sufficiently close to the puncture an individual branch is
regular at every point where the stabilizer order has a local
minimum along the branch. The test uses the actual quotient.
-/

namespace ZilberPink.Coordinates.Variation

open PeriodEnds HodgeMinors DomainQuotient PuncturedLine Filter Set Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange d)}
    (hΓ : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel hs x Γ) {R r : ℝ} {f : ℂ → X}

include hl in
theorem infiniteOrder_of_escapes (hf : ∀ t ∈ finiteEnd 0 R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) (he : Escapes (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)) :
    ¬ IsOfFinOrder (V.transportChange (ProjectiveModel.holomorphicTurn hf hr hr')) := by
  intro h
  obtain ⟨m,hm,h⟩ := h.exists_pow_eq_one
  have hh := congrArg RationalChange.l h
  simp only [RationalChange.pow_l,RationalChange.one_l] at hh
  obtain ⟨a,_,hc,_⟩ := V.hodgePeriod_extension hs hΓ hl hf hr hr' hm hh
  have ht : Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) (𝓝[≠] (0:ℂ)) (𝓝 a) := by
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)
    rw [Function.update_self] at ht
    exact ht.congr' (eventually_mem_nhdsWithin.mono fun _ hn => Function.update_of_ne hn ..)
  exact he a ht.mapClusterPt

include hl in
theorem eventually_regularImageGerm_of_escapes (hR : 0 < R)
    (hf : ∀ t ∈ finiteEnd 0 R, M.HolomorphicCurveAt f t)
    (he : Escapes (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)) :
    let q := V.hodgePeriodMap hΓ hs ∘ M.point ∘ f
    ∀ᶠ y in 𝓝[≠] (0:ℂ),
      (∀ᶠ t in 𝓝 y, V.periodStabilizerCount hΓ (f y) ≤ V.periodStabilizerCount hΓ (f t)) →
      RegularImageGerm (q y) (map q (𝓝 y)) 1 := by
  intro q
  letI := M.pathConnected_points
  have hr := half_pos hR
  have hr' := half_lt_self hR
  let γ := PathConnectedSpace.somePath (M.point (f (around 0 (R/2) 0))) (M.point x)
  let δ := (γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ
  have hi : ¬ IsOfFinOrder (V.transportChange δ) := by
    intro h
    simp only [δ,transportChange_trans_mul,transportChange_symm,← mul_assoc] at h
    exact V.infiniteOrder_of_escapes hs hΓ hl hf hr hr' he (DiskMetric.isOfFinOrder_of_conjugate _ _ h)
  obtain ⟨D,_,H,h⟩ := V.holomorphicDisk_gradedLift hf hr hr' γ
  have hT : V.transportChange δ ∈ V.monodromyGroup x := ⟨δ,rfl⟩
  obtain ⟨u,hu,hu'⟩ := exists_disk_parameter (p := 0) hr D.pos
  filter_upwards [hu.eventually (h.eventually_immersed hT hi),hu.eventually (h.period_moving hs hΓ hT),
    hu.eventually self_mem_nhdsWithin] with y hy hm hn hc
  let z := logCoord (u y)
  have hz : Complex.exp (turn*z) = u y := exp_turn_logCoord hn
  let b := q ∘ D.source z
  have h₀ : D.source z 0 = y := by rw [LogDisk.source,center_zero,hz,hu']
  have ht : map (D.source z) (𝓝 0) = 𝓝 y := (D.map_source hr z).trans (congrArg nhds h₀)
  have hc' : ∀ᶠ s in 𝓝 0, PolarizedQuotient.stabilizerCount (b 0).val ≤
      PolarizedQuotient.stabilizerCount (b s).val := by
    change ∀ᶠ s in 𝓝 0, V.periodStabilizerCount hΓ (f (D.source z 0)) ≤ V.periodStabilizerCount hΓ (f (D.source z s))
    rw [h₀]
    rwa [← ht,eventually_map] at hc
  obtain ⟨hB,hBr⟩ := hy z hz
  have ha : AnalyticAt ℂ (D.moving (u y) z) 0 :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hB.analytic i)
  have hreg := V.regularImageGerm_of_flags hs hΓ hl (b := b) ha hBr (hm z hz) hc'
  change RegularImageGerm (q (D.source z 0)) (map (q ∘ D.source z) (𝓝 0)) 1 at hreg
  rwa [← map_map,ht,h₀] at hreg

end ZilberPink.Coordinates.Variation
