import ZilberPink.ACKCompact
import ZilberPink.ACKIsolation
import ZilberPink.DomainPullback
import ZilberPink.DomainCurves
import ZilberPink.ABPDescent

/-!
# Period fibers on a projected algebraic curve

A compact analytic subset of the domain quotient
meets the curve in finitely many source points
unless it contains every period of the curve.
In positive period rank this gives finite fibers.
-/

namespace ZilberPink.Coordinates.Variation

open Set DomainQuotient

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace T] [IrreducibleSpace T]
    {n d m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} (V : Variation M d)
    (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange d)} (hΓ : V.monodromyGroup x ≤ Γ)
    (hl : V.DomainLevel hs x Γ) {P : Finset ℂ} (G : N.CurveProjection P)
    {f : T → X} (hf : N.RegularInCharts M f)

include hl G hf

theorem finite_curve_preimage {A : Set (DomainQuotient Γ (V.hodgeDomain x))}
    (hc : IsCompact A) (ha : AnalyticSubset A) (hn : (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) ⁻¹' A ≠ univ) :
    ((V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) ⁻¹' A).Finite := by
  apply G.finite_of_punctured_disks _ hn
  · intro g hg he
    exact V.eventually_mem_compact_analytic_domain hs hΓ hl hc ha zero_lt_one
      (fun t ht => hf.holomorphicCurveAt (hg t ht)) he
  intro k g hg
  exact V.analytic_domain_preimage hs hΓ hl ha (hf.preservesPlots hg)

theorem finite_curve_fiber (hp : V.data.p (hf.imageClosure (whole T)) ≠ 0)
    (b : DomainQuotient Γ (V.hodgeDomain x)) :
    ((V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) ⁻¹' {b}).Finite := by
  letI := V.t2Space_domain hs hΓ hl
  apply V.finite_curve_preimage hs hΓ hl G hf isCompact_singleton (V.analytic_domain_singleton hs hΓ hl b)
  intro he
  have hh (y : X) (hy : y ∈ (hf.imageClosure (whole T) : Set X)) : V.hodgePeriodMap hΓ hs (M.point y) = b := by
    have ht : M.point y ∈ M.value ⁻¹' (hf.imageClosure (whole T) : Set X) := hy
    rw [hf.imageClosure_classical] at ht
    have hc : IsClosed (V.hodgePeriodMap hΓ hs ⁻¹' {b}) := isClosed_singleton.preimage (V.continuous_hodgePeriodMap hΓ hs)
    apply (closure_minimal _ hc) ht
    rintro _ ⟨_,⟨t,_,rfl⟩,rfl⟩
    exact he.symm.subset (mem_univ t)
  apply hp
  apply V.period_eq_zero_of_chosenPeriodMap_constant hΓ
  exact fun u hu v hv => (V.hodgePeriodMap_eq_iff hs hΓ u v).mp ((hh u hu).trans (hh v hv).symm)

end ZilberPink.Coordinates.Variation
