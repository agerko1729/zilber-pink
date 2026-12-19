import ZilberPink.MixedImageBound
import ZilberPink.ABUPresentation

/-!
# A full-dimensional local piece at each attained period
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open DomainQuotient ComplexGerms
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel hs z Γ)
  {b : DomainQuotient Γ (V.hodgeDomain z)} {d k : ℕ}

include hl

theorem full_patch_of_attained (L : EmbeddingChart b k) {y : X}
    (hy : V.hodgePeriodMap hΓ hs (M.point y) ∈ L.region) :
    ∃ Q : ImagePatch k, Q.rank = (V.data.p (whole X)).toNat ∧
      Q.region ⊆ L.coord '' (range (V.hodgePeriodMap hΓ hs) ∩ L.region) ∧
      M.Near y (fun t => L.coord (V.hodgePeriodMap hΓ hs (M.point t)) ∈ Q.region) := by
  classical
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  obtain ⟨R⟩ := V.exists_integralPresentation hs hΓ hl
  let W := R.lattice.variation hs
  let hΓ' := R.lattice.monodromyGroup_le hs hΓ
  let A := range (V.hodgePeriodMap hΓ hs)
  let S := L.coord '' (A ∩ L.region)
  let P := V.hodgePeriodMap hΓ hs
  let F := L.coord ∘ P ∘ M.point
  let U := (P ∘ M.point) ⁻¹' L.region
  have hc : Continuous P := V.continuous_hodgePeriodMap hΓ hs
  have hA : A = range P := rfl
  have heq (u t : M.Points) : P t = P u ↔ W.hodgePeriodMap hΓ' hs t = W.hodgePeriodMap hΓ' hs u := by
    rw [← R.periodMap_eq hΓ, ← R.periodMap_eq hΓ]
    exact R.identification.homeo.injective.eq_iff.symm
  have ho (u : X) (hu : u ∈ U) : M.Near u (· ∈ U) :=
    (M.eventually_point_iff u (fun y => P y ∈ L.region)).mp ((hc.tendsto _).eventually (L.isOpen.mem_nhds hu))
  have hn (u : X) (hu : u ∈ U) :
      M.GermAnalytic F u ∧ M.Near u (fun t => F t = F u ↔ t ∈ W.flagFiber u u) := by
    refine ⟨V.germAnalytic_of_domainHolomorphic hs hΓ hl (L.holomorphic _ hu), ?_⟩
    refine ((ho u hu).and (W.near_polarizedPeriod_eq_iff hΓ' R.isometry R.integral hs (W.covers u))).mono fun t ht => ?_
    have he : F t = F u ↔ P (M.point t) = P (M.point u) :=
      ⟨L.injective ht.1 hu, congrArg L.coord⟩
    exact he.trans ((heq _ _).trans (Subtype.ext_iff.trans ht.2))
  have hm (u : X) (hu : u ∈ U) : F u ∈ S :=
    ⟨P (M.point u), ⟨hA.symm ▸ mem_range_self _, hu⟩, rfl⟩
  have hdata : W.data = V.data := R.lattice.data_eq hs
  rw [← hdata]
  obtain ⟨B,hB⟩ := W.exists_compact_piece hs ((ho y hy).mono hn) ((ho y hy).mono hm)
  let Q : ImagePatch k := ⟨_,B.B,B.K,B.compact,B.subset,B.full⟩
  exact ⟨Q,rfl,image_subset_iff.mpr B.maps,hB.mono (fun _ h => Q.core_subset h)⟩
end
end ZilberPink.Coordinates.Variation
