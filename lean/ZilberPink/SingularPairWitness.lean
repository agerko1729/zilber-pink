import ZilberPink.SingularPairBox
import ZilberPink.PeriodCornerWitness

/-!
# Selecting a compact family of witnesses to singularity

A single chart works along an ultrafilter and its parameters have a limit
in the interior of the polydisk. No limiting period at this center is
required.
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
    {I : Set (Fin d)} {f : Vec d → X}
    (hf : ∀ t ∈ box I, M.AnalyticSource f t)
    (ho : (interior ((M.point ∘ f) '' box I)).Nonempty)

variable [Nonempty (DomainQuotient Γ (V.hodgeDomain z))]
include hl hQ hI hf ho

theorem singularPair_witness {F : Ultrafilter (Vec d)} (hF : (F : Filter _) ≤ 𝓝[box I] 0)
    (hx : ∀ᶠ t in (F : Filter _), V.chosenPeriodMap hΓ (f t) ∈ V.hodgeSingular hΓ) :
    ∃ (P : M.TorusChart) (s : Vec d → Vec P.d) (y : Vec P.d),
      y ∈ Metric.ball 0 1 ∧ Tendsto s (F : Filter _) (𝓝 y) ∧
      ∀ᶠ t in (F : Filter _), s t ∈ usable (V.chartPeriod hs hΓ) P ∧
        V.chartPeriod hs hΓ (f t) = value (V.chartPeriod hs hΓ) P (s t) ∧
        BadPair (V.data.p (whole X)).toNat (V.chartPeriod hs hΓ ∘ f) t (value (V.chartPeriod hs hΓ) P) (s t) := by
  classical
  let q := V.chartPeriod hs hΓ
  let W := fun (P : M.TorusChart) (t : Vec d) (u : Vec P.d) =>
    u ∈ core q P ∧ value q P u = q (f t) ∧ BadPair (V.data.p (whole X)).toNat (q ∘ f) t (value q P) u
  obtain ⟨J,hJ⟩ := exists_cover M
  have hw : ∀ᶠ t in (F : Filter _), ∃ P : ↥J, ∃ u, W P.val t u := by
    filter_upwards [hF self_mem_nhdsWithin,hx] with t ht hx
    obtain ⟨ha,hp⟩ := V.full_chartPeriod hs hΓ hl hQ hI hf ho ht
    obtain ⟨P,hP,u,hu⟩ := V.badPair_of_irregular hs hΓ hl J hJ ha hp hx
    exact ⟨⟨P,hP⟩,u,hu⟩
  obtain ⟨⟨P,_⟩,hP⟩ := Ultrafilter.eventually_exists_iff.mp hw
  let s := fun t => if h : ∃ u, W P t u then h.choose else 0
  have hw' : ∀ᶠ t in (F : Filter _), W P t (s t) := by
    filter_upwards [hP] with t ht
    rw [show s t = ht.choose from dif_pos ht]
    exact ht.choose_spec
  have he : inner P.d ∈ F.map s := hw'.mono fun _ h => h.1.1
  obtain ⟨y,hy,ht⟩ := (compact_inner P.d).ultrafilter_le_nhds (F.map s) (le_principal_iff.mpr he)
  exact ⟨P,s,y,inner_subset _ hy,ht,hw'.mono fun _ h => ⟨h.1.2,h.2.1.symm,h.2.2⟩⟩

end
end ZilberPink.Coordinates.Variation
