import ZilberPink.RationalEmbedding
import ZilberPink.IsolatedZeroImage
import ZilberPink.FinitePeriodPreimage

/-!
# Equations in invariant coordinates

The germ of the embedded quotient has holomorphic equations,
including at ramified classes. More generally, a subset germ
in the embedding has equations if and only if its inverse
image in local flag parameters has equations.
-/

namespace ZilberPink.Coordinates

open Filter Set ComplexGerms DomainQuotient
open scoped Topology

variable {r k d : ℕ}

namespace DomainQuotient

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {x y : DomainQuotient Γ D}

theorem EmbeddingChart.zerosAt_iff_of_isolated (L : EmbeddingChart x k) (hy : y ∈ L.region)
    {q : Vec d → DomainQuotient Γ D} (hq₀ : q 0 = y) (hq : Tendsto q (𝓝 0) (𝓝 y))
    (hf : AnalyticAt ℂ (L.coord ∘ q) 0) (hi : ∀ᶠ t in 𝓝 0, q t = y → t = 0)
    (hc : ∀ U ∈ 𝓝 0, q '' U ∈ 𝓝 y) (A : Set (DomainQuotient Γ D)) :
    ZerosAt (L.coord '' (A ∩ L.region)) (L.coord y) ↔ ZerosAt (q ⁻¹' A) 0 := by
  let S := L.coord '' (A ∩ L.region)
  let F := L.coord ∘ q
  have h₀ : F 0 = L.coord y := congrArg L.coord hq₀
  have hreg : ∀ᶠ t in 𝓝 0, q t ∈ L.region := hq.eventually (L.isOpen.mem_nhds hy)
  have he : ∀ᶠ t in 𝓝 0, F t ∈ S ↔ q t ∈ A := by
    filter_upwards [hreg] with t ht
    exact ⟨fun ⟨z, hz, he⟩ => L.injective hz.2 ht he ▸ hz.1, fun h => ⟨_, ⟨h, ht⟩, rfl⟩⟩
  constructor
  · exact fun h => (h.preimage hf h₀).congr he
  · intro h
    rw [← h₀]
    refine h.target_of_isolated (f := F) hf ?_ (he.mono fun _ h => h.mpr) fun U hU => ?_
    · filter_upwards [hi, hreg] with t hi ht he
      exact hi (L.injective ht hy (he.trans h₀))
    · have ht : Tendsto L.recover (𝓝[S] (L.coord y)) (𝓝 y) := by
        have h := L.continuous_recover (L.coord y) ⟨y, hy, rfl⟩
        change Tendsto _ _ _ at h
        rw [L.left_inv y hy] at h
        exact h.mono_left (nhdsWithin_mono _ (image_mono inter_subset_right))
      rw [h₀]
      apply eventually_nhdsWithin_iff.mp
      filter_upwards [self_mem_nhdsWithin, ht.eventually (hc U hU)] with u hu hh
      obtain ⟨t, ht, he⟩ := hh
      obtain ⟨hm, hr⟩ := L.recover_spec hu
      exact ⟨t, ⟨show q t ∈ A from he.symm ▸ hm, ht⟩, (congrArg L.coord he).trans hr⟩

end DomainQuotient

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
  (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
  {C : V.hodgeDomain z} {x : DomainQuotient Γ (V.hodgeDomain z)}

include hs hΓ hl

theorem eventually_domainParameter_fiber (P : Parameter C d) :
    ∀ᶠ t in 𝓝 0, P.toQuotient Γ t = project C → t = 0 := by
  obtain ⟨R⟩ := V.exists_integralPresentation hs hΓ hl
  let E := R.identification
  let e := R.lattice.e
  have ht : Tendsto (fun t => (E.frame (P.lift t)).val) (𝓝 0) (𝓝 (E.frame C).val) := by
    have h := (continuous_subtype_val.comp E.frame.continuous).continuousAt.comp P.continuousAt_lift
    simpa only [Function.comp_apply, P.center] using h.tendsto
  have he (B : V.hodgeDomain z) : e.v * (E.frame B).val.val = B.val.val := by
    rw [R.acts B, ← mul_assoc, e.vl, one_mul]
  obtain ⟨U, hU, hu⟩ := P.unique
  filter_upwards [hU, ht.eventually (PolarizedQuotient.eventually_mk_eq_center R.isometry R.integral (E.frame C).val)]
    with t ht hh hm
  have heq : project (Γ := e.conjugateGroup Γ) (E.frame (P.lift t)) = project (E.frame C) := by
    rw [← E.homeo_project, ← E.homeo_project]
    exact congrArg E.homeo hm
  have hv := (flagMatch_eq_zero _ (E.frame (P.lift t)).val.property.1 (E.frame C).val.property.1).mp
    (hh.mp (congrArg Subtype.val heq))
  refine hu t ht 0 (mem_of_mem_nhds hU) fun p => ?_
  rw [P.center, ← he (P.lift t), ← he C]
  exact (columnSpace_mul ..).trans ((congrArg (e.v.mulVec '' ·) (hv p)).trans (columnSpace_mul ..).symm)

theorem embeddingChart_zerosAt_iff (L : EmbeddingChart x k) (P : Parameter C d)
    (hy : project C ∈ L.region) (A : Set (DomainQuotient Γ (V.hodgeDomain z))) :
    ZerosAt (L.coord '' (A ∩ L.region)) (L.coord (project C)) ↔ ZerosAt (P.toQuotient Γ ⁻¹' A) 0 := by
  have ho := V.isOpenQuotientMap_domain hs hΓ hl
  have heq : P.toQuotient Γ 0 = project C := congrArg project P.center
  have ht : Tendsto (P.toQuotient Γ) (𝓝 0) (𝓝 (project C)) := by
    rw [← heq]
    exact ho.continuous.continuousAt.comp P.continuousAt_lift
  obtain ⟨R⟩ := V.exists_integralPresentation hs hΓ hl
  have ha := (P.holomorphic_univ_iff_of_identification R.acts R.isometry
    ((R.lattice.variation hs).hodgeDomain_locallySaturated R.isometry R.normalizes hs) L.coord).mp (L.holomorphic _ hy)
  exact L.zerosAt_iff_of_isolated hy heq ht ha (V.eventually_domainParameter_fiber hs hΓ hl P)
    (fun _ hU => V.covers_domain ho P hU) A

theorem zerosAt_embeddingChart_image (L : EmbeddingChart x k) {y : DomainQuotient Γ (V.hodgeDomain z)}
    (hy : y ∈ L.region) {A : Set (DomainQuotient Γ (V.hodgeDomain z))} (hA : AnalyticSubset A) (hm : y ∈ A) :
    ZerosAt (L.coord '' (A ∩ L.region)) (L.coord y) := by
  obtain ⟨C, rfl⟩ := surjective_project y
  obtain ⟨P⟩ := V.exists_hodgeParameter hs C
  exact (V.embeddingChart_zerosAt_iff hs hΓ hl L P hy A).mpr (hA.2 C hm _ P)

theorem zerosAt_embeddingChart (L : EmbeddingChart x k) {y : DomainQuotient Γ (V.hodgeDomain z)}
    (hy : y ∈ L.region) : ZerosAt (L.coord '' L.region) (L.coord y) := by
  simpa only [univ_inter] using V.zerosAt_embeddingChart_image hs hΓ hl L hy AnalyticSubset.univ (mem_univ _)

end Variation
end ZilberPink.Coordinates
