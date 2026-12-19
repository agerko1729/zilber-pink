import ZilberPink.LiftBranchBox
import ZilberPink.LiftBranchDominant
import ZilberPink.PeriodCornerIrregular
import ZilberPink.PeriodCornerBranch
import ZilberPink.PeriodSymmetryGroup

/-!
# Continuing a singular period along an approach in a pair of charts

The first chart has interior image in the base. The second can meet the
boundary and represents a limiting period wherever its limit exists.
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

include hl hQ hI hf ho

theorem full_chartPeriod {t : Vec d} (ht : t ∈ box I) :
    BranchAnalytic (V.chartPeriod hs hΓ ∘ f) t ∧
    BranchFull (V.data.p (whole X)).toNat (V.chartPeriod hs hΓ ∘ f) t := by
  letI := V.locallyCompactSpace_domain hs hΓ hl
  have hD := V.hodgeDomain_locallySaturated (fun _ h => hQ h) (V.normalizes_of_preserves_domain hs z hl.1) hs
  let W := V.domainBranch hs hΓ (fun _ h => hQ h) hI hD (V.period_mem_hodgeDomain hΓ hs) rfl
  exact ⟨W.branchAnalytic (hf t ht),W.branchFull_of_interior hs (open_box I) (preconnected_box I) hf ho ht⟩

variable [Nonempty (DomainQuotient Γ (V.hodgeDomain z))]

/-- When the limiting branch agrees on the punctured approach, an obstruction
    to a common regular graph on the generic filter persists there. -/
theorem singular_of_badPairs (P : M.TorusChart) {A : Vec k → Vec d} {B : Vec k → Vec P.d}
    (ha : AnalyticAt ℂ A 0) (ha₀ : A 0 = 0) (hb : AnalyticAt ℂ B 0)
    (hu : ∀ᶠ t in 𝓝[torus k] 0, A t ∈ box I)
    (he : ∀ᶠ t in 𝓝[torus k] 0, B t ∈ usable (V.chartPeriod hs hΓ) P ∧
      V.chartPeriod hs hΓ (f (A t)) = value (V.chartPeriod hs hΓ) P (B t))
    {L : Ultrafilter (Vec k)} (hL : (L : Filter _) ≤ generic (0 : Vec k))
    (hw : ∀ᶠ t in (L : Filter _), BadPair (V.data.p (whole X)).toNat
      (V.chartPeriod hs hΓ ∘ f) (A t) (value (V.chartPeriod hs hΓ) P) (B t)) :
    ∀ᶠ t in 𝓝[torus k] 0, V.chosenPeriodMap hΓ (f (A t)) ∈ V.hodgeSingular hΓ := by
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  let q := V.chartPeriod hs hΓ
  let p := (V.data.p (whole X)).toNat
  let Z := closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))
  have hq (y : X) : q y ∈ Z := subset_closure ((V.range_chartPeriod hs hΓ) ▸ mem_range_self y)
  have hr {y : Vec P.d} (hy : y ∈ usable q P) : value q P y ∈ Z :=
    closure_minimal (by rintro _ ⟨v,_,rfl⟩; exact hq _) isClosed_closure (limit_mem_closure hy)
  have he' : ∀ᶠ t in 𝓝[torus k] 0, BranchAgreement Z p (q ∘ f) (A t) (value q P) (B t) := by
    filter_upwards [hu,he] with t ht he
    have h := V.full_chartPeriod hs hΓ hl hQ hI hf ho ht
    refine ⟨he.2.symm,h.1,V.analytic_limit_chart hs hΓ hl P he.1,h.2,.of_forall fun v => hq (f v),?_⟩
    exact ((V.chartPeriod_cluster hs hΓ hl P).isOpen.eventually_mem he.1).mono fun _ hv => hr hv
  have hi : ∀ᶠ t in 𝓝[torus k] 0, ZerosAt {v | ¬ Regular Z (q (f (A v))) p} t := by
    filter_upwards [he',nhdsWithin_le_nhds ha.eventually_analyticAt] with t ht ha
    exact (V.zerosAt_irregular_branch hs hΓ hl ht.first ht.left).preimage ha rfl
  have hD := V.hodgeDomain_locallySaturated (fun _ h => hQ h) (V.normalizes_of_preserves_domain hs z hl.1) hs
  have h := V.badPairs_box hs hΓ (fun _ h => hQ h) hI hD (V.period_mem_hodgeDomain hΓ hs) rfl hf
    hL ha ha₀ hu hb he' hi hw
  exact h.mono fun t ht => (V.irregular_iff_singular hs hΓ hl _).mp ht

end
end ZilberPink.Coordinates.Variation
