import ZilberPink.QuotientCurve
import ZilberPink.CurveAction

/-!
# The finite stabilizer action on a lifted curve

A quotient of a regular lifted curve is parametrized locally
by one complex variable up to a finite holomorphic action.
This does not require a trivial stabilizer.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open ComplexGerms Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {C : polarizedFrames w a Q}
  {A : Set (PolarizedQuotient w a Q Γ)}
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
  (hI : ∀ e ∈ Γ, e.integral)

namespace SliceCurve

variable (D : SliceCurve C A)

include hQ in
private theorem exists_parameter_germ (e : flagStabilizer Γ C) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ AnalyticAt ℂ g 0 ∧ ∀ᶠ t in 𝓝 0,
      ∀ p, step a (D.frame (g t)) p = e.val.l.mulVec '' step a (D.frame t) p := by
  obtain ⟨f, hf, h₀, hm⟩ := exists_stabilizer_germ hQ e A
  let F := f ∘ D.ψ
  have ha : AnalyticAt ℂ F 0 := hf.comp_of_eq D.analytic D.center
  have hc : F 0 = 1 := by rw [show F 0 = f (D.ψ 0) from rfl, D.center, h₀]
  have ht : Tendsto F (𝓝 0) (𝓝 1) := by simpa only [hc] using ha.continuousAt.tendsto
  refine ⟨D.q ∘ F, (congrArg D.q hc).trans D.q_one, D.analytic_q.comp_of_eq ha hc, ?_⟩
  filter_upwards [D.lands, D.tendsto_ψ.eventually hm, ht.eventually D.recovers] with t hl hm hr p
  obtain ⟨hv, he⟩ := hm hl.1
  change step a (C.val * D.ψ (D.q (F t))) p = _
  rw [hr hv]
  exact he p

include hQ in
theorem exists_action :
    ∃ G : CurveAction (flagStabilizer Γ C), ∀ e, ∀ᶠ t in 𝓝 0,
      ∀ p, step a (D.frame (G.act e t)) p = e.val.l.mulVec '' step a (D.frame t) p := by
  choose g hc ha hm using fun e => exists_parameter_germ hQ D e
  have ht (e : flagStabilizer Γ C) : Tendsto (g e) (𝓝 0) (𝓝 0) := by
    simpa only [hc] using (ha e).continuousAt.tendsto
  have h₁ : ∀ᶠ t in 𝓝 0, g 1 t = t := by
    filter_upwards [(ht 1).eventually D.lands, D.lands, hm 1] with t hs ht he
    exact D.eq_of_steps hs ht fun p => (he p).trans (one_step_image _ _ _)
  have hmul (e f : flagStabilizer Γ C) : ∀ᶠ t in 𝓝 0, g (e * f) t = g e (g f t) := by
    filter_upwards [(ht (e * f)).eventually D.lands, (ht f).eventually ((ht e).eventually D.lands),
      hm (e * f), (ht f).eventually (hm e), hm f] with t hs ht hef he hf
    apply D.eq_of_steps hs ht
    intro p
    rw [hef, he, hf]
    exact RationalChange.comp_image _ _ _
  exact ⟨⟨g, hc, ha, h₁, hmul⟩, hm⟩

include hQ hI in
theorem exists_action_orbits :
    ∃ G : CurveAction (flagStabilizer Γ C),
      ∀ᶠ t in 𝓝 ((0 : ℂ), (0 : ℂ)), D.φ t.1 = D.φ t.2 ↔ ∃ e, G.act e t.1 = t.2 := by
  letI := finite_flagStabilizer hQ hI C
  obtain ⟨G, hG⟩ := D.exists_action hQ
  have ht (e : flagStabilizer Γ C) : Tendsto (G.act e) (𝓝 0) (𝓝 0) := by
    simpa only [G.fix] using (G.analytic e).continuousAt.tendsto
  have hu := eventually_all.mpr fun e => (hG e).and ((ht e).eventually D.lands)
  have h₁ := continuous_fst.tendsto ((0 : ℂ), (0 : ℂ))
  have h₂ := continuous_snd.tendsto ((0 : ℂ), (0 : ℂ))
  have hh := (D.tendsto_lift.comp h₁).prodMk_nhds (D.tendsto_lift.comp h₂)
  refine ⟨G, ?_⟩
  filter_upwards [hh.eventually (eventually_mk_eq_iff_stabilizer hQ hI C), h₁.eventually hu,
    h₁.eventually D.lands, h₂.eventually D.lands] with t he hu hs ht
  change D.φ t.1 = D.φ t.2 ↔ ∃ e : flagStabilizer Γ C,
    ∀ p, step a (D.lift t.2).val p = e.val.l.mulVec '' step a (D.lift t.1).val p at he
  rw [(D.lift_val hs.1).1, (D.lift_val ht.1).1] at he
  rw [he]
  constructor
  · rintro ⟨e, hf⟩
    exact ⟨e, D.eq_of_steps (hu e).2 ht fun p => ((hu e).1 p).trans (hf p).symm⟩
  · rintro ⟨e, heq⟩
    exact ⟨e, fun p => by rw [← heq]; exact (hu e).1 p⟩

end SliceCurve

include hQ hI in
/-- A regular lifted curve has a finite local quotient parameter.
All nearby image points come from arbitrarily small parameter
neighborhoods, and the fibers are exactly the stabilizer orbits. -/
theorem exists_curveAction (hs : RegularAt (slicePreimage Γ C univ A) 1 1) :
    ∃ (φ : ℂ → PolarizedQuotient w a Q Γ) (H : Type) (_ : Group H) (_ : Finite H)
      (G : CurveAction H), φ 0 = mk Γ C ∧ ContinuousAt φ 0 ∧
      (∀ᶠ t in 𝓝 0, φ t ∈ A) ∧
      (∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ y in 𝓝 (mk Γ C), y ∈ A → ∃ u ∈ U, φ u = y) ∧
      (∀ᶠ t in 𝓝 ((0 : ℂ), (0 : ℂ)), φ t.1 = φ t.2 ↔ ∃ e, G.act e t.1 = t.2) ∧
      ∀ v : PolarizedQuotient w a Q Γ → ℂ, FrameHolomorphic A (mk Γ C) v ↔ AnalyticAt ℂ (v ∘ φ) 0 := by
  obtain ⟨D⟩ := nonempty_sliceCurve hs
  obtain ⟨G, hG⟩ := D.exists_action_orbits hQ hI
  exact ⟨D.φ, flagStabilizer Γ C, inferInstance, finite_flagStabilizer hQ hI C, G,
    D.φ_zero, D.continuousAt_φ hQ, D.eventually_φ_mem, D.covers hQ, hG, D.frameHolomorphic_iff_analytic hQ⟩

end ZilberPink.Coordinates.PolarizedQuotient
