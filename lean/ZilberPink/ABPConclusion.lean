import ZilberPink.ABPLocus
import ZilberPink.ABKProduct

/-!
# The chosen conclusion on a period-matched slice

At a common level the conclusion is equivalent on the two bases,
including the properness of both loci. This comparison needs no
compactness, and works at a level with stabilizers.
-/

namespace ZilberPink.Coordinates

open Set ProjectiveModel

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    [IrreducibleSpace X] [IrreducibleSpace T] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel.IrreducibleProjection

variable {q : X → T} (P : M.IrreducibleProjection N q) {f : T → X} (hf : N.RegularInCharts M f)
    {V : Variation M r} (h : ∀ x, V.SamePeriodAlongPath x (f (q x))) (hs : M.Smooth) (ht : N.Smooth)
    {z : T} (hΓ : V.monodromyGroup (f z) ≤ Γ) (hΓ' : (V.pullback hf).monodromyGroup z ≤ Γ)

include P h hs ht in
theorem chosenConclusion_iff (A : Set (FlagQuotient V.label Γ)) :
    V.ChosenConclusion hΓ A ↔ (V.pullback hf).ChosenConclusion hΓ' A := by
  let W := V.pullback hf
  have he : V.chosenPeriodMap hΓ ⁻¹' A = q ⁻¹' (W.chosenPeriodMap hΓ' ⁻¹' A) := by
    ext x
    change V.chosenPeriodMap hΓ x ∈ A ↔ W.chosenPeriodMap hΓ' (q x) ∈ A
    rw [(h x).chosen_eq hΓ, V.pullback_chosenPeriodMap hf hΓ hΓ']
    rfl
  have hp (B : Set T) : q ⁻¹' B = univ ↔ B = univ := by
    rw [← univ_subset_iff, ← univ_subset_iff, ← P.pre_subset_iff]
    rfl
  rw [V.chosenConclusion_iff hΓ hs, W.chosenConclusion_iff hΓ' ht,
    V.imageLocusConclusion_iff_smooth hs, W.imageLocusConclusion_iff_smooth ht,
    he, P.locusConclusion_iff hf h ht hs]
  exact and_congr Iff.rfl (not_congr (hp _))

include P h hs ht in
theorem hodgeConclusion_iff :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔
      (V.pullback hf).ChosenConclusion hΓ' ((V.pullback hf).hodgeSingular hΓ') := by
  have hm : V.MeetsPeriods f := fun x => ⟨q x,h x⟩
  rw [hm.singular_eq hf hs ht hΓ hΓ']
  exact P.chosenConclusion_iff hf h hs ht hΓ hΓ' _

end ProjectiveModel.IrreducibleProjection

namespace ProjectiveModel

variable (M N)

omit [IrreducibleSpace X] in
theorem irreducibleProjection_fst : (M.segre N).IrreducibleProjection M Product.fst := by
  refine ⟨M.regular_fst N, fun x => ⟨⟨x,Classical.arbitrary T⟩,rfl⟩, fun Z => ?_⟩
  have he : Product.fst ⁻¹' (Z : Set X) = (M.productVariety N Z (whole T) : Set (M.Product N)) := by
    ext u
    exact ⟨fun h => ⟨h,mem_univ _⟩, And.left⟩
  rw [he]
  exact (M.productVariety N Z (whole T)).isIrreducible

end ProjectiveModel

namespace Variation.ConstantFiberPeriods

variable {V : Variation (M.segre N) r} (h : V.ConstantFiberPeriods) (hs : M.Smooth) (ht : N.Smooth)
    {z : M.Product N} (hΓ : V.monodromyGroup z ≤ Γ)
    (hΓ' : (V.pullback (M.regular_mk_right N z.snd)).monodromyGroup z.fst ≤ Γ)

include h hs ht in
theorem hodgeConclusion_iff_slice :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔
      (V.pullback (M.regular_mk_right N z.snd)).ChosenConclusion hΓ'
        ((V.pullback (M.regular_mk_right N z.snd)).hodgeSingular hΓ') :=
  (M.irreducibleProjection_fst N).hodgeConclusion_iff (M.regular_mk_right N z.snd)
    (h.match_slice ht z.snd) (M.smooth_segre N hs ht) hs hΓ hΓ'

end Variation.ConstantFiberPeriods
end ZilberPink.Coordinates
