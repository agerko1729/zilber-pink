import ZilberPink.ACKGerm
import ZilberPink.ACKArcTest
import ZilberPink.ACKAssembly
import ZilberPink.EmbeddedAnalytic
import ZilberPink.RationalEmbedding

/-!
# Period-image closure for a finite curve projection

The closure has local analytic equations. Its
singular points and omitted period values are
locally isolated, including at classes outside
the attained image.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set DomainQuotient
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace T]
    {n d m k : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} (V : Variation M d)
    (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange d)} (hΓ : V.monodromyGroup x ≤ Γ)
    (hl : V.DomainLevel hs x Γ) {P : Finset ℂ} (G : N.CurveProjection P)
    {f : T → X} (hf : N.RegularInCharts M f) {b : DomainQuotient Γ (V.hodgeDomain x)}

include hl G hf

theorem embedded_curve_closure (L : EmbeddingChart b k)
    (hb : b ∈ closure (range (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f))) :
    let S := range (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)
    ComplexGerms.ZerosAt (L.coord '' (closure S ∩ L.region)) (L.coord b) ∧
      ∀ᶠ y in 𝓝 b, y ∈ closure S → y ≠ b → y ∈ S ∧ Regular (closure S) y 1 := by
  obtain ⟨I,hI,c,ha,h₀,he⟩ := G.arcs_of_test (V.period_arcTest hs hΓ hl hf L)
  letI := hI
  let q := V.hodgePeriodMap hΓ hs ∘ M.point ∘ f
  have hh : (L.coord ∘ q) '' (q ⁻¹' L.region) = L.coord '' (range q ∩ L.region) := by
    rw [image_comp,image_preimage_eq_inter_range,inter_comm]
  rw [hh] at he
  exact L.closure_of_arcs hb ha h₀ he

theorem analytic_curve_closure :
    AnalyticSubset (closure (range (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f))) := by
  refine ⟨isClosed_closure,fun C hC k A => ?_⟩
  obtain ⟨d,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (project C)
  exact (V.embeddingChart_zerosAt_iff hs hΓ hl L A L.mem _).mp
    (V.embedded_curve_closure hs hΓ hl G hf L hC).1

theorem eventually_regular_curve_closure (b : DomainQuotient Γ (V.hodgeDomain x)) :
    let S := range (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)
    ∀ᶠ y in 𝓝 b, y ∈ closure S → y ≠ b → y ∈ S ∧ Regular (closure S) y 1 := by
  by_cases hb : b ∈ closure (range (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f))
  · obtain ⟨d,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl b
    exact (V.embedded_curve_closure hs hΓ hl G hf L hb).2
  exact (isClosed_closure.isOpen_compl.eventually_mem hb).mono fun _ h h' => (h h').elim

end ZilberPink.Coordinates.Variation
