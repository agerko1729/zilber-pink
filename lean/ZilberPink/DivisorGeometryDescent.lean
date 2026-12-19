import ZilberPink.DivisorGeometryCover
import ZilberPink.DivisorGeometryLimit
import ZilberPink.CompactDomainGerms

/-!
# A unique period limit at a finite-order crossing

Power substitution makes the flags single-valued. Convergence
on a generic set upstairs extends to all points of continuity
and descends to the original parameters.
-/

namespace ZilberPink.Coordinates

open Filter Set ComplexGerms PuncturedCube
open scoped Topology

namespace PuncturedCube

theorem tendsto_of_power {d m : ℕ} {Y : Type} [TopologicalSpace Y] [RegularSpace Y]
    {f : Vec d → Y} {b : Y} {A : Set (Vec d)} (hm : 0 < m)
    (h : Tendsto (f ∘ power m) (generic 0) (𝓝 b)) (hc : ∀ᶠ t in 𝓝 0, t ∈ A → ContinuousAt f t) :
    Tendsto f (𝓝[A] 0) (𝓝 b) := by
  intro S hS
  obtain ⟨D,hD,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset hS
  apply eventually_nhdsWithin_iff.mpr
  have hp : Tendsto (power m) (𝓝 (0 : Vec d)) (𝓝 0) := (map_nhds_power hm).le
  rw [← map_nhds_power hm,Filter.eventually_map]
  filter_upwards [eventually_generic_near (h.eventually hD),hp.eventually hc] with t ht hh hu
  exact hsub (hcl.mem_of_tendsto (((hh hu).comp (analyticAt_power m t).continuousAt).tendsto.mono_left generic_le_nhds) ht)

end PuncturedCube

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    {f : Vec d → X} {A : Set (Vec d)}

include hl in
theorem period_limit_of_finiteTurns (h : PuncturedCube.Holomorphic M f) (ht : V.FiniteTurns h)
    (ha : ∀ᶠ t in 𝓝 0, t ∈ A → ContinuousAt (M.point ∘ f) t) :
    ∃ b : DomainQuotient Γ (V.hodgeDomain z), Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) (𝓝[A] 0) (𝓝 b) := by
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  obtain ⟨m,H,hm,hh⟩ := V.cube_power_marking h ht z
  have hreg : ∀ᶠ t in generic 0, HorizontalExtension.MarkedAt V.weight V.label (V.Q z) H t :=
    mem_of_superset generic_region fun t ht => (hh t ht).1
  obtain ⟨B,hB,ht⟩ := HorizontalExtension.exists_limit hreg
  obtain ⟨C,_,hc⟩ := V.period_limit_of_parts hs hΓ hl (f := f ∘ power m) hB ht
    (mem_of_superset generic_region fun t ht => (hh t ht).2)
  refine ⟨DomainQuotient.project C,tendsto_of_power hm (f := V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) hc ?_⟩
  exact ha.mono fun t ht h => (V.continuous_hodgePeriodMap hΓ hs).continuousAt.comp (ht h)

end Variation
end ZilberPink.Coordinates
