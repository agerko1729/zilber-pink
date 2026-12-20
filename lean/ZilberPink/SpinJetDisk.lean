import ZilberPink.SpinJetRay
import ZilberPink.SpinRotateCoordinate

/-!
# Simultaneous projective motion on a common parameter disk
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

structure MovingRay (a : Fin 3 → ℤ) (Q : Square 3 ℚ) (H : Mat 3) (v : ℂ → Vec 3) (x : ℂ) : Prop where
  polarized : Polarized 0 a Q H
  shape : Shape a
  analytic : AnalyticAt ℂ v x
  nonzero : v x ≠ 0
  highest : v x ∈ piece a H 1
  moving : ∀ c : ℂ, deriv v x ≠ c • v x
  null : ∀ᶠ t in 𝓝 x, pairing Q (v t) (v t) = 0

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {H : Mat 3} {v : ℂ → Vec 3} {x : ℂ}

theorem MovingRay.disk (h : MovingRay a Q H v x) {C : ℂ → Prop} (hc : ∀ᶠ t in 𝓝 x, C t) :
    ∃ U ∈ 𝓝 x, ∃ L ∈ 𝓝 (1 : Mat 3), IsOpen U ∧ IsPreconnected U ∧
      ∀ R : RationalChange 3, Isom Q R → R.l ∈ L → ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧
        ∀ t ∈ U, C t ∧ C (f t) ∧ rayMatch v R.l t (f t) ∧ ∀ s ∈ U, rayMatch v R.l t s → f t = s := by
  obtain ⟨K,hK,h₀,hi,hj⟩ := exists_coordinate h.polarized h.shape h.analytic h.nonzero h.highest h.moving h.null
  obtain ⟨S,hS,T,hT,ht⟩ := mem_nhds_prod_iff.mp hj
  have hk : ∀ᶠ z in 𝓝 (v x), z ∈ T ∧ C (K z) ∧ AnalyticAt ℂ K z ∧
      (pairing Q z z = 0 → ∃ c : ℂ, z = c • v (K z)) := by
    have hl : Tendsto K (𝓝 (v x)) (𝓝 x) := by simpa only [h₀] using hK.continuousAt.tendsto
    exact (show ∀ᶠ z in 𝓝 (v x), z ∈ T from hT).and ((hl.eventually hc).and (hK.eventually_analyticAt.and hi))
  have hv : Tendsto (fun z : Mat 3 × Vec 3 => z.1.mulVec z.2) (𝓝 (1,v x)) (𝓝 (v x)) := by
    have hh : Continuous (fun z : Mat 3 × Vec 3 => z.1.mulVec z.2) := continuous_fst.matrix_mulVec continuous_snd
    simpa only [one_mulVec] using hh.tendsto (1,v x)
  obtain ⟨L,hL,W,hW,hj⟩ := mem_nhds_prod_iff.mp (hv.eventually hk)
  have hh : ∀ᶠ t in 𝓝 x, t ∈ S ∧ v t ∈ W ∧ C t ∧ AnalyticAt ℂ v t ∧ pairing Q (v t) (v t) = 0 :=
    (show ∀ᶠ t in 𝓝 x, t ∈ S from hS).and ((h.analytic.continuousAt.eventually hW).and
      (hc.and (h.analytic.eventually_analyticAt.and h.null)))
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hh
  let U := Metric.ball x r
  refine ⟨U,Metric.ball_mem_nhds x hr,L,hL,Metric.isOpen_ball,(convex_ball _ _).isPreconnected,?_⟩
  intro R hR hm
  let f := fun t => K (R.l.mulVec (v t))
  have hb (t) (h' : t ∈ U) := hj (show (R.l,v t) ∈ L ×ˢ W from ⟨hm,(hu h').2.1⟩)
  refine ⟨f,?_,fun t h' => ?_⟩
  · intro t h'
    have hs := (R.l.mulVecLin.toContinuousLinearMap.analyticAt (v t)).comp (hu h').2.2.2.1
    exact (hb t h').2.2.1.comp_of_eq hs rfl
  obtain ⟨hn,hC,_,he⟩ := hb t h'
  refine ⟨(hu h').2.2.1,hC,he ((hR _ _).trans (hu h').2.2.2.2),?_⟩
  rintro s hs ⟨c,hc'⟩
  exact ht (show (s,R.l.mulVec (v t)) ∈ S ×ˢ T from ⟨(hu hs).1,hn⟩) c hc'

end
end ZilberPink.Fuchsian.SpinSquare
