import ZilberPink.EqualPeriodDisk
import ZilberPink.EqualPeriodPlot
import ZilberPink.ABPDescent
import ZilberPink.GOCoordinates
import ZilberPink.SPProjection

/-!
# The algebraic equivalence relation of a period curve

On the open set of regular periods, equality passes the disk
test and is locally principal along plots. The omitted part
is a finite union of intersections of algebraic period fibers.
Classical closedness gives descent from the open set.
-/

namespace ZilberPink.Coordinates

open Filter Set TopologicalSpace
open scoped Topology

variable {T X : Type} [TopologicalSpace T] [TopologicalSpace X]
    {m n : ℕ} {N : ProjectiveModel T m} {M : ProjectiveModel X n}

private theorem closed_of_open_part {U S : Set T} (hU : IsOpen U)
    (hc : IsClosed (N.value ⁻¹' S)) (ho : IsClosed ((Subtype.val : U → T) ⁻¹' S)) (hd : IsClosed (S \ U)) :
    IsClosed S := by
  let N' := N.restrictOpen hU
  let i := (Subtype.val : U → T)
  have hi : N'.RegularInCharts N i := (N.sameCoordinates_restrictOpen hU).regular
  letI := N'.noetherian
  obtain ⟨F,hF,hcl,hir,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible ho
  have heq : S = S \ U ∪ ⋃ A ∈ F, closure (i '' A) := by
    apply Subset.antisymm
    · intro t ht
      by_cases hu : t ∈ U
      · have hm : (⟨t,hu⟩ : U) ∈ ⋃₀ F := he.subset ht
        obtain ⟨A,hA,hm⟩ := hm
        exact Or.inr (mem_iUnion₂.mpr ⟨A,hA,subset_closure ⟨_,hm,rfl⟩⟩)
      exact Or.inl ⟨ht,hu⟩
    refine union_subset diff_subset (iUnion₂_subset fun A hA t ht => ?_)
    let Y : Subvariety U := ⟨A,hir A hA,hcl A hA⟩
    have hm : N.point t ∈ N.value ⁻¹' (hi.imageClosure Y : Set T) := ht
    rw [hi.imageClosure_classical Y] at hm
    refine closure_minimal ?_ hc hm
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact he.symm.subset (mem_sUnion.mpr ⟨A,hA,hu⟩)
  rw [heq]
  exact hd.union (hF.isClosed_biUnion fun _ _ => isClosed_closure)

namespace Variation

variable [IrreducibleSpace X] {d : ℕ} (V : Variation M d) (hs : M.Smooth)
    {x : X} {Γ : Subgroup (RationalChange d)} (hΓ : V.monodromyGroup x ≤ Γ)
    (hl : V.DomainLevel hs x Γ) {f g : T → X} (hf : N.RegularInCharts M f) (hg : N.RegularInCharts M g)

include hs hl hf hg

theorem diskTest_equal_period :
    N.DiskTest {t | V.chosenPeriodMap hΓ (f t) = V.chosenPeriodMap hΓ (g t)} := by
  intro a ha hm
  have he := V.eventually_equal_period hs hΓ hl (f := f ∘ a) (g := g ∘ a) zero_lt_one
    (fun t ht => hf.holomorphicCurveAt (ha t ht)) (fun t ht => hg.holomorphicCurveAt (ha t ht))
    (hm.mono fun _ h => (V.hodgePeriodMap_eq_iff hs hΓ ..).mpr h)
  exact he.mono fun _ h => (V.hodgePeriodMap_eq_iff hs hΓ ..).mp h

theorem isClosed_equal_period_one (hp : V.data.p (whole X) ≤ 1) :
    IsClosed {t | V.chosenPeriodMap hΓ (f t) = V.chosenPeriodMap hΓ (g t)} := by
  let S := {t | V.chosenPeriodMap hΓ (f t) = V.chosenPeriodMap hΓ (g t)}
  let U := (f ⁻¹' (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ))ᶜ
  have hU : IsOpen U := ((V.isClosed_hodgeSingular_preimage_one hs hΓ hl hp).preimage hf.continuous).isOpen_compl
  have hc : IsClosed (N.value ⁻¹' S) := by
    letI := V.t2Space_domain hs hΓ hl
    let P := V.hodgePeriodMap hΓ hs
    have he : N.value ⁻¹' S = {z | P (hf.onPoints z) = P (hg.onPoints z)} :=
      Set.ext fun _ => (V.hodgePeriodMap_eq_iff hs hΓ ..).symm
    rw [he]
    exact isClosed_eq ((V.continuous_hodgePeriodMap hΓ hs).comp hf.onPoints.continuous)
      ((V.continuous_hodgePeriodMap hΓ hs).comp hg.onPoints.continuous)
  refine closed_of_open_part hU hc ?_ ?_
  · let N' := N.restrictOpen hU
    let i := (Subtype.val : U → T)
    have hi : N'.RegularInCharts N i := (N.sameCoordinates_restrictOpen hU).regular
    have h : N'.PlotPrincipal (i ⁻¹' S) := by
      intro k a ha
      exact V.exists_equal_period_equation hs hΓ hl hp (hf.preservesPlots (hi.preservesPlots ha))
        (hg.preservesPlots (hi.preservesPlots ha)) (a 0).property
    exact h.isClosed (hc.preimage hi.onPoints.continuous) ((V.diskTest_equal_period hs hΓ hl hf hg).preimage hi)
  have he : S \ U = ⋃ b ∈ V.hodgeSingular hΓ,
      f ⁻¹' (V.chosenPeriodMap hΓ ⁻¹' {b}) ∩ g ⁻¹' (V.chosenPeriodMap hΓ ⁻¹' {b}) := by
    ext t
    simp only [S, U, mem_diff, mem_setOf_eq, mem_compl_iff, mem_preimage, not_not,
      mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨_,h.2,rfl,h.1.symm⟩, fun ⟨_,hb,he,he'⟩ => ⟨he.trans he'.symm,he.symm ▸ hb⟩⟩
  rw [he]
  exact (V.finite_hodgeSingular_one hs hΓ hl hp).isClosed_biUnion fun b _ =>
    ((V.isClosed_domain_fiber_one hs hΓ hl hp b).preimage hf.continuous).inter
      ((V.isClosed_domain_fiber_one hs hΓ hl hp b).preimage hg.continuous)

omit hf hg in
theorem isClosed_period_relation_one (hp : V.data.p (whole X) ≤ 1) :
    IsClosed {u : M.Product M | V.chosenPeriodMap hΓ u.fst = V.chosenPeriodMap hΓ u.snd} :=
  V.isClosed_equal_period_one hs hΓ hl (M.regular_fst M) (M.regular_snd M) hp

end Variation
end ZilberPink.Coordinates
