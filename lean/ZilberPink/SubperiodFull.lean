import ZilberPink.PeriodReachFull
import ZilberPink.ABXCuts
import ZilberPink.ABUClosure
import ZilberPink.PeriodCornerBranch

/-!
# Full-rank period patches of regular pullbacks in the ambient quotient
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

variable [IrreducibleSpace T] {f : T → X} (hf : N.RegularInCharts M f) (ht : N.Smooth)

include ht

theorem full_subperiod_patch (L : EmbeddingChart b k) {y : T}
    (hy : V.chartPeriod hs hΓ (f y) ∈ L.region) :
    ∃ Q : ImagePatch k, Q.rank = (V.data.p (hf.imageClosure (whole T))).toNat ∧
      Q.region ⊆ L.coord '' (range (V.chartPeriod hs hΓ ∘ f) ∩ L.region) ∧
      N.Near y (fun t => L.coord (V.chartPeriod hs hΓ (f t)) ∈ Q.region) := by
  classical
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  obtain ⟨R⟩ := V.exists_integralPresentation hs hΓ hl
  let W := R.lattice.variation hs
  let hW := R.lattice.monodromyGroup_le hs hΓ
  let p := V.chartPeriod hs hΓ
  let S := L.coord '' (range (p ∘ f) ∩ L.region)
  let a := L.coord ∘ p
  let U := p ⁻¹' L.region
  have ho (x : X) (hx : x ∈ U) : M.Near x (· ∈ U) :=
    (M.eventually_point_iff x (fun t => V.hodgePeriodMap hΓ hs t ∈ L.region)).mp
      (((V.continuous_hodgePeriodMap hΓ hs).tendsto _).eventually (L.isOpen.mem_nhds hx))
  have hn (x : X) (hx : x ∈ U) : M.Near x (fun t => a t = a x ↔ t ∈ W.flagFiber x x) := by
    refine ((ho x hx).and (W.near_polarizedPeriod_eq_iff hW R.isometry R.integral hs (W.covers x))).mono fun t h => ?_
    have he : a t = a x ↔ p t = p x := ⟨L.injective h.1 hx, congrArg L.coord⟩
    have he' : p t = p x ↔ W.hodgePeriodMap hW hs (M.point t) = W.hodgePeriodMap hW hs (M.point x) := by
      rw [← R.periodMap_eq hΓ,← R.periodMap_eq hΓ]
      exact R.identification.homeo.injective.eq_iff.symm
    exact he.trans (he'.trans (Subtype.ext_iff.trans h.2))
  let D := W.pullback hf
  have hp := hf.preimage_near (ho (f y) hy)
  have hA (t : T) (h : f t ∈ U) :
      N.GermAnalytic (a ∘ f) t ∧ N.Near t (fun u => a (f u) = a (f t) ↔ u ∈ D.flagFiber t t) :=
    ⟨hf.pull_germAnalytic (V.germAnalytic_of_domainHolomorphic hs hΓ hl (L.holomorphic _ h)),
      hf.preimage_near (hn _ h)⟩
  have hB (t : T) (h : f t ∈ U) : a (f t) ∈ S := ⟨_,⟨mem_range_self t,h⟩,rfl⟩
  obtain ⟨B,hb⟩ := D.exists_compact_piece ht (hp.mono hA) (hp.mono hB)
  let P : ImagePatch k := ⟨_,B.B,B.K,B.compact,B.subset,B.full⟩
  refine ⟨P,?_,image_subset_iff.mpr B.maps,hb.mono (fun _ h => P.core_subset h)⟩
  change ((W.pullback hf).data.p (whole T)).toNat = _
  rw [W.pullback_period hf hs,show W.data = V.data from R.lattice.data_eq hs]
end
end ZilberPink.Coordinates.Variation
