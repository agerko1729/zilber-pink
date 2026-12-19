import ZilberPink.SubperiodPresentation
import ZilberPink.PeriodReachDimension

/-!
# Analytic period closures and their dimension, including singular subvarieties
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


theorem analytic_subperiod (Y : Subvariety X) :
    let A := closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)
    AnalyticSubset A ∧ AnalyticSubset {y ∈ A | ¬ ∃ k, Regular A y k} := by
  dsimp only
  let A := closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)
  have hc : IsClosed A := isClosed_closure
  constructor
  · refine ⟨hc, fun C hC _ L => ?_⟩
    obtain ⟨m, ⟨B⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (project C)
    obtain ⟨P⟩ := V.embedded_subperiod hs hΓ hl Y B
    exact (V.embeddingChart_zerosAt_iff hs hΓ hl B L B.mem _).mp (P.zerosAt ⟨_, ⟨hC, B.mem⟩, rfl⟩)
  · refine ⟨V.isClosed_domain_singular hs hΓ hl hc, fun C hC _ L => ?_⟩
    obtain ⟨m, ⟨B⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (project C)
    obtain ⟨P⟩ := V.embedded_subperiod hs hΓ hl Y B
    apply (V.embeddingChart_zerosAt_iff hs hΓ hl B L B.mem _).mp
    change ZerosAt (B.coord '' ({y ∈ A | ¬ ∃ k, Regular A y k} ∩ B.region)) _
    rw [B.image_irregular]
    exact P.singular_any_zerosAt ⟨_, ⟨hC.1, B.mem⟩, rfl⟩

theorem subperiod_dimension (Y : Subvariety X)
    (h : Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) b k) :
    k = (V.data.p Y).toNat := by
  have hb : b ∈ closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y) := by
    obtain ⟨_,g,_,_,_,h₀,hg,_⟩ := h
    simpa only [h₀] using hg.self_of_nhds.1
  obtain ⟨_,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl b
  obtain ⟨P⟩ := V.embedded_subperiod hs hΓ hl Y L
  have hx : L.coord b ∈ L.coord '' (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y) ∩ L.region) :=
    ⟨b,⟨hb,L.mem⟩,rfl⟩
  obtain ⟨_,⟨K⟩⟩ := P.has_sheets hx
  have hm := K.eventually_chart.self_of_nhds
  exact K.dim_eq_of_regularAt ⟨hx,hm.1⟩ hm.2 ((L.regular_iff L.mem hb k).mp h)

/-- Attained points at which the closed germ is regular of the predicted
dimension are dense in the closure, even if the period image is not closed. -/
theorem dense_subperiod_regular (Y : Subvariety X) :
    let A := V.domainPeriodImage hΓ (V.hodgeDomain z) Y
    closure {t ∈ A | Regular (closure A) t (V.data.p Y).toNat} = closure A := by
  dsimp only
  let A := V.domainPeriodImage hΓ (V.hodgeDomain z) Y
  have he : {t ∈ A | Regular (closure A) t (V.data.p Y).toNat} = {t ∈ A | ∃ k, Regular (closure A) t k} := by
    ext t
    exact and_congr_right fun _ => ⟨fun h => ⟨_,h⟩, fun ⟨k,h⟩ => V.subperiod_dimension hs hΓ hl Y h ▸ h⟩
  exact (congrArg closure he).trans (V.closure_attained_regular_of_analytic hs hΓ hl (V.analytic_subperiod hs hΓ hl Y).1)
end
end ZilberPink.Coordinates.Variation
