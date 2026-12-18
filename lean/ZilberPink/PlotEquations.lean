import ZilberPink.AnalyticCover

/-!
# Polynomial equations along holomorphic parametrizations

Use ratios even if the chosen representatives of projective points
are discontinuous. A closed subset that contains a nonempty open
piece of a connected parametrization contains its entire image.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} (M : ProjectiveModel X n)
  {f : Vec d → X} {U : Set (Vec d)} {A : Set X}

theorem cone_chart {j : Fin n} {x : X} (hj : M.rep x j ≠ 0)
    {K : Set (Vec n)} (hK : AlgebraicCone K) :
    M.rep x ∈ K ↔ M.chart j x ∈ K := by
  have he : M.chart j x = (M.rep x j)⁻¹ • M.rep x := by
    ext i
    simp [chart, div_eq_mul_inv, mul_comm]
  rw [he]
  refine ⟨fun hx => hK.2 _ hx _ (inv_ne_zero hj), fun hx => ?_⟩
  simpa only [smul_smul, mul_inv_cancel₀ hj, one_smul] using hK.2 _ hx _ hj

/-- Use one chart and one ball for every equation, even for an
infinite set of defining polynomials. -/
theorem plot_equations {x : Vec d} (hf : M.Plot (fun t => f (x + t))) (hA : IsClosed A) :
    ∃ B : Set (Vec d), IsOpen B ∧ IsPreconnected B ∧ x ∈ B ∧ ∃ F : Set (Vec d → ℂ),
      (∀ g ∈ F, AnalyticOnNhd ℂ g B) ∧ (∀ t ∈ B, f t ∈ A ↔ ∀ g ∈ F, g t = 0) := by
  obtain ⟨K, hK, rfl⟩ := (M.closed_iff A).mp hA
  obtain ⟨E, hE⟩ := hK.1
  obtain ⟨j, hj, ha⟩ := hf
  let q := M.chart j ∘ f
  have hs : AnalyticAt ℂ (fun y : Vec d => y - x) x := analyticAt_id.sub analyticAt_const
  have hq : AnalyticAt ℂ q x := by
    simpa [q, Function.comp_def] using ha.comp_of_eq hs (sub_self x)
  have hj' : ∀ᶠ t in 𝓝 x, M.rep (f t) j ≠ 0 := by
    have ht : Tendsto (fun y : Vec d => y - x) (𝓝 x) (𝓝 0) := by
      simpa using hs.continuousAt.tendsto
    simpa using ht.eventually hj
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp (hj'.and hq.eventually_analyticAt)
  let B := Metric.ball x ε
  let G (p : MvPolynomial (Fin n) ℂ) (t : Vec d) := MvPolynomial.eval (q t) p
  refine ⟨B, Metric.isOpen_ball, (Metric.isConnected_ball he).isPreconnected,
    Metric.mem_ball_self he, G '' E, ?_, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    have hq' (k : Fin n) : AnalyticOnNhd ℂ (fun t => q t k) B := fun t ht =>
      analyticAt_pi_iff.mp (hb ht).2 k
    have h := AnalyticOnNhd.aeval_mvPolynomial (f := q) hq' p
    simpa only [MvPolynomial.aeval_eq_eval] using h
  · intro t ht
    change M.rep (f t) ∈ K ↔ _
    rw [M.cone_chart (hb ht).1 hK, hE, Set.forall_mem_image]
    rfl

theorem avoid_near {x : Vec d} (hf : M.Plot (fun t => f (x + t)))
    (hA : IsClosed A) (hx : f x ∉ A) : ∀ᶠ t in 𝓝 x, f t ∉ A := by
  obtain ⟨B, ho, _, hxB, F, ha, hF⟩ := M.plot_equations hf hA
  rw [hF x hxB] at hx
  push Not at hx
  obtain ⟨g, hg, hne⟩ := hx
  filter_upwards [ho.mem_nhds hxB, (ha g hg x hxB).continuousAt.eventually_ne hne] with y hy hn
  exact fun h => hn ((hF y hy).mp h g hg)

theorem continue_closed (hc : IsPreconnected U)
    (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v))) (hA : IsClosed A)
    {x : Vec d} (hx : x ∈ U) (hAx : ∀ᶠ t in 𝓝 x, f t ∈ A) : MapsTo f U A := by
  let P := fun t : U => ∀ᶠ y in 𝓝 (t : Vec d), f y ∈ A
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq P).mpr
    intro t
    obtain ⟨B, ho, hb, ht, F, ha, hF⟩ := M.plot_equations (hf _ t.property) hA
    have he (s : U) (hs : (s : Vec d) ∈ B) : P s ↔ MapsTo f B A := by
      constructor
      · intro h y hy
        apply (hF y hy).mpr
        intro g hg
        have hz : g =ᶠ[𝓝 (s : Vec d)] 0 := by
          filter_upwards [ho.mem_nhds hs, h] with u hu hv
          exact (hF u hu).mp hv g hg
        exact (ha g hg).eqOn_zero_of_preconnected_of_eventuallyEq_zero hb hs hz hy
      · intro h
        exact Filter.mem_of_superset (ho.mem_nhds hs) (fun _ h' => h h')
    filter_upwards [(ho.preimage continuous_subtype_val).mem_nhds ht] with s hs
    exact propext ((he s hs).trans (he t ht).symm)
  letI : PreconnectedSpace U := Subtype.preconnectedSpace hc
  intro t ht
  have hp : P ⟨t, ht⟩ := (hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨t, ht⟩) ▸ hAx
  exact hp.self_of_nhds

end ZilberPink.Coordinates.ProjectiveModel
