import ZilberPink.SingularPairWitness
import ZilberPink.PeriodCornerFirst
import ZilberPink.PeriodPairLift
import ZilberPink.PeriodPairAgreement
import ZilberPink.ArcResolutionFill
import ZilberPink.ClosedDomainSingular

/-!
# Zariski closedness of the inverse image of the singular period locus

Every approach on the cone over this locus lifts to a pair of charts.
On a resolved punctured chart equality persists on a fixed face, and the
failure of regularity persists by the order test on the first branch.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function Filter ArcResolution ComplexGerms DomainQuotient ProjectiveModel.TorusChart
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d k : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ)
    (hQ : Γ ≤ PeriodSymmetry.isometries (V.Q z)) (hI : ∀ E ∈ Γ, E.integral)

include hl hQ hI

/-- The preimage tests singularities of the closure of the entire image
    inside the Hodge domain quotient. -/
theorem isClosed_hodgeSingular_preimage_integral :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  letI : Nonempty (DomainQuotient Γ (V.hodgeDomain z)) := ⟨V.chartPeriod hs hΓ z⟩
  let S := V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ
  have hc : ∀ x ∉ S, M.Near x (fun y => y ∉ S) := by
    intro x hx
    exact (M.eventually_point_iff x (fun u => M.value u ∉ S)).mp
      ((V.isClosed_domainSingular_preimage_classical hs hΓ hl).isOpen_compl.mem_nhds hx)
  apply ProjectiveModel.isClosed_of_analyticReach hc
  intro v hv
  apply analyticReach
  intro F hF hS
  obtain ⟨d,I,g,hg,_,hgF,ho,hu⟩ := M.dominant_lift hv hF hS
  obtain ⟨G,hG,heG⟩ := Resolution.lift_ultra hgF
  let f := M.vectorPoint ∘ g
  have hf : ∀ t ∈ box I, M.AnalyticSource f t := fun t ht => (hu t ht).1
  have hsG : ∀ᶠ t in (G : Filter _), g t ∈ M.coneOf S := by
    change M.coneOf S ∈ Filter.map g (G : Filter _)
    rw [heG]
    exact hS
  have hw : ∀ᶠ t in (G : Filter _), V.chosenPeriodMap hΓ (f t) ∈ V.hodgeSingular hΓ := by
    filter_upwards [hG self_mem_nhdsWithin,hsG] with t ht h
    exact (hu t ht).2.mp h
  obtain ⟨P,s,y,hy,ht,hw⟩ := V.singularPair_witness hs hΓ hl hQ hI hf ho hG hw
  obtain ⟨k,A,B,L,J,ha,hb,ha₀,hb₀,hL,heL,he,ht⟩ := lift_pair hG ht
  have hw' : ∀ᶠ t in (L : Filter _), B t ∈ usable (V.chartPeriod hs hΓ) P ∧
      V.chartPeriod hs hΓ (f (A t)) = value (V.chartPeriod hs hΓ) P (B t) ∧
      BadPair (V.data.p (whole X)).toNat (V.chartPeriod hs hΓ ∘ f) (A t)
        (value (V.chartPeriod hs hΓ) P) (B t) := by
    have hAL : Tendsto A (L : Filter _) (G : Filter _) := heL.le
    filter_upwards [he,hAL.eventually hw] with t he hw
    rwa [he]
  have hB : B 0 ∈ Metric.ball 0 1 := hb₀.symm ▸ hy
  have hh := V.period_face_agreement hs hΓ hl hQ hI hf P ha hb hB ht hL (hw'.mono fun _ h => ⟨h.1,h.2.1⟩)
  have h := V.singular_of_badPairs hs hΓ hl hQ hI hf ho P ha ha₀ hb
    (ht.mono fun _ h => h.1) hh hL (hw'.mono fun _ h => h.2.2)
  refine ⟨k,g ∘ A,(hg 0 (Metric.mem_ball_self zero_lt_one)).comp_of_eq ha ha₀,?_,?_⟩
  · have he : Filter.map (g ∘ A) (L : Filter _) = (F : Filter _) := by rw [← Filter.map_map,heL,heG]
    exact he.ge.trans (map_mono (hL.trans Resolution.generic_le_toric))
  filter_upwards [ht,h] with t ht h
  exact (hu _ ht.1).2.mpr h

end
end ZilberPink.Coordinates.Variation
