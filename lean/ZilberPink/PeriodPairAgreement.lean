import ZilberPink.PeriodPairZeros
import ZilberPink.PeriodPairRadius
import ZilberPink.PeriodPairFill

/-!
# Equality of periods propagates to the punctured neighborhood of a generic approach
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open ArcResolution DomainQuotient ComplexGerms
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel hs z Γ)
  {b : DomainQuotient Γ (V.hodgeDomain z)} {d k : ℕ}

include hl

open JointCusp PeriodSymmetry HalfplaneProduct JointCusp.Wall
variable (hQ : Γ ≤ isometries (V.Q z)) (hI : ∀ E ∈ Γ, E.integral)
    {f : Vec d → X} {g : Vec (d+1) → X}

include hQ hI

open ProjectiveModel.TorusChart
variable [Nonempty (DomainQuotient Γ (V.hodgeDomain z))]

theorem period_face_agreement {I : Set (Fin d)} (hf : ∀ t ∈ box I, M.AnalyticSource f t)
    (P : M.TorusChart) {J : Set (Fin P.d)} {A : Vec k → Vec d} {B : Vec k → Vec P.d}
    (ha : AnalyticAt ℂ A 0) (hb : AnalyticAt ℂ B 0) (h₀ : B 0 ∈ Metric.ball 0 1)
    (ht : ∀ᶠ t in 𝓝[torus k] 0, A t ∈ box I ∧ ∀ i, B t i = 0 ↔ i ∈ J)
    {L : Ultrafilter (Vec k)} (hl' : (L : Filter _) ≤ generic (0 : Vec k))
    (he : ∀ᶠ t in (L : Filter _), B t ∈ usable (V.chartPeriod hs hΓ) P ∧
      V.chartPeriod hs hΓ (f (A t)) = value (V.chartPeriod hs hΓ) P (B t)) :
    ∀ᶠ t in 𝓝[torus k] 0, B t ∈ usable (V.chartPeriod hs hΓ) P ∧
      V.chartPeriod hs hΓ (f (A t)) = value (V.chartPeriod hs hΓ) P (B t) := by
  have hw : ∀ᶠ t in 𝓝[torus k] 0, AnalyticAt ℂ A t ∧ AnalyticAt ℂ B t ∧ A t ∈ box I ∧
      B t ∈ Metric.ball 0 1 ∧ ∀ i, B t i = 0 ↔ i ∈ J := by
    filter_upwards [ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hb.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,ht,
      (hb.continuousAt.eventually (Metric.isOpen_ball.eventually_mem h₀)).filter_mono nhdsWithin_le_nhds]
      with t ha' hb' ht' hu
    exact ⟨ha',hb',ht'.1,hu,ht'.2⟩
  obtain ⟨ρ,hρ,hw,hm⟩ := radius_torus hw
  let v := around (0 : Vec k) ρ
  let b := B ∘ v
  have hs' : ∀ t ∈ PuncturedCube.region k, b t ∈ Metric.ball 0 1 ∧ ∀ i, b t i = 0 ↔ i ∈ J :=
    fun _ hu => (hw hu).2.2.2
  have ha' : ∀ t ∈ PuncturedCube.region k, M.AnalyticSource (f ∘ A ∘ v) t :=
    fun t hu => ProjectiveModel.AnalyticSource.comp (g := A ∘ v) (hf _ (hw hu).2.2.1) ((hw hu).1.comp (analytic_around 0 t ρ))
  have hb' : ∀ t ∈ PuncturedCube.region (k+1), M.AnalyticSource (P.f ∘ fillFace J b) t :=
    fun t hu => ProjectiveModel.AnalyticSource.comp (g := fillFace J b) (P.source _ (fillFace_mem J hs' hu))
      (analytic_fillFace J
      ((hw (tail_region hu)).2.1.comp (analytic_around 0 _ ρ)))
  obtain ⟨s,hv,hb'',_⟩ := ((hm.filter_mono (hl'.trans Resolution.generic_le_toric)).and he).exists
  have ht' : ∃ t ∈ upper k, b (down t) ∈ usable (V.chartPeriod hs hΓ) P := by
    refine ⟨_,lifts_upper hv,?_⟩
    simpa only [down_lifts (fun i => (hv i).1),b,v,comp_apply,around_back _ _ hρ] using hb''
  apply generic_fill hl' he hρ
  exact V.zerosAt_period_face hs hΓ hl hQ hI ha' P b (fillFace J b)
    (fun _ h => (hs' _ (down_mem h)).1) hb' (fillFace_tendsto J hs') ht'
end
end ZilberPink.Coordinates.Variation
