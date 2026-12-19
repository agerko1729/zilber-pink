import ZilberPink.PeriodReachSphere
import ZilberPink.ArcResolutionDone
import ZilberPink.DivisorGeometryDescent

/-!
# Lifting an approach to a punctured cube, without a chosen compactification
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
open ArcResolution ComplexGerms
variable [Nonempty X] {A : Set X}

variable (M : ProjectiveModel X n)

theorem exists_torus_lift (F : Ultrafilter X) : ∃ (k : ℕ) (f : Vec k → X),
    (F : Filter _) ≤ Filter.map f (𝓝[torus k] 0) ∧
    ∀ t ∈ Metric.ball 0 1, t ∈ torus k → M.AnalyticSource f t := by
  obtain ⟨v,hv,hf⟩ := M.unitVector_limit F
  have h : M.repCone ∈ F.map M.unitVector := by
    change ∀ᶠ x in (F : Filter X), M.unitVector x ∈ M.repCone
    exact Eventually.of_forall fun x => M.coneOf_subset_repCone _ (M.unitVector_mem x)
  obtain ⟨k,g,hg,_,hm,hq⟩ := exists_punctured_vector resolves hv (F := F.map M.unitVector) hf h
  refine ⟨k,M.vectorPoint ∘ g,?_,?_⟩
  · have he : M.vectorPoint ∘ M.unitVector = id := funext fun t => M.vectorPoint_unitVector t
    have hh : Filter.map M.vectorPoint (↑(F.map M.unitVector) : Filter _) ≤
        Filter.map M.vectorPoint (Filter.map g (𝓝[torus k] 0)) := map_mono hm
    rwa [Ultrafilter.coe_map,Filter.map_map,Filter.map_map,he,Filter.map_id] at hh
  intro t ht hb
  exact M.vectorPoint_source (hg t ht) (((Metric.isOpen_ball.eventually_mem ht).and
    (open_torus.eventually_mem hb)).mono fun u hu => (hq u hu.1 hu.2).1) (hq t ht hb).2

end ProjectiveModel
end
end ZilberPink.Coordinates
