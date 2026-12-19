import ZilberPink.ABKCompact
import ZilberPink.ABKMonodromy
import ZilberPink.SPSmooth

/-!
# Period geometry on Segre products

If the second factor has constant periods, each value can be matched
on any fixed horizontal slice of the product. The variation on the
product is arbitrary. In particular it need not be given as a
pullback, nor with an extension across any boundary.
-/

namespace ZilberPink.Coordinates

open Set ProjectiveModel

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    (V : Variation (M.segre N) r) (hs : M.Smooth) (ht : N.Smooth)

namespace Variation

/-- The restriction to each fiber of the first projection has period rank zero. -/
def ConstantFiberPeriods : Prop :=
  ∀ x, (V.pullback (M.regular_mk_left N x)).data.p (whole T) = 0

omit [IrreducibleSpace X] in
theorem constantFiberPeriods_of_constantPeriods (h : N.ConstantPeriods) : V.ConstantFiberPeriods :=
  fun x => h (V.pullback (M.regular_mk_left N x))

variable {V} (h : V.ConstantFiberPeriods)

omit [IrreducibleSpace X] in
include h ht in
theorem ConstantFiberPeriods.match_slice (t : T) (x : M.Product N) : V.SamePeriodAlongPath x ⟨x.fst,t⟩ :=
  V.samePeriodAlongPath_of_pullback (M.regular_mk_left N x.fst)
    ((V.pullback (M.regular_mk_left N x.fst)).samePeriodAlongPath_of_period_zero ht (h x.fst) x.snd t)

include h hs ht in
theorem ConstantFiberPeriods.closedTensorOrbits (hk : M.ClassicallyCompact) : V.ClosedTensorOrbits := by
  let t := Classical.arbitrary T
  exact V.closedTensorOrbits_of_compact_match (M.regular_mk_right N t) (M.regular_fst N).continuous
    (h.match_slice ht t) hs hk

include h in
theorem ConstantFiberPeriods.domainGeometry (hk : M.ClassicallyCompact)
    {z : M.Product N} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel (M.smooth_segre N hs ht) z Γ) : V.DomainGeometry hΓ :=
  V.domainGeometry_of_compact_match (M.regular_mk_right N z.snd) (M.regular_fst N).continuous
    (h.match_slice ht z.snd) hs hk (M.smooth_segre N hs ht) (z := z.fst) hΓ hl

variable (V)

theorem domainGeometry_segre (hk : M.ClassicallyCompact) (hN : N.ConstantPeriods)
    {z : M.Product N} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel (M.smooth_segre N hs ht) z Γ) : V.DomainGeometry hΓ :=
  (V.constantFiberPeriods_of_constantPeriods hN).domainGeometry hs ht hk hΓ hl

end Variation

namespace ProjectiveModel

include hs ht in
theorem ConstantPeriods.segre (hM : M.ConstantPeriods) (hN : N.ConstantPeriods) :
    (M.segre N).ConstantPeriods := by
  intro r W
  let z := Classical.arbitrary (M.Product N)
  apply W.period_eq_zero_of_chosenPeriodMap_constant (z := z) le_rfl
  intro x _ y _
  have h₁ := (W.constantFiberPeriods_of_constantPeriods hN).match_slice ht y.snd x
  let f := M.regular_mk_right N y.snd
  have h₂ := W.samePeriodAlongPath_of_pullback f
    ((W.pullback f).samePeriodAlongPath_of_period_zero hs (hM _) x.fst y.fst)
  exact (h₁.chosen_eq le_rfl).trans (h₂.chosen_eq le_rfl)

end ProjectiveModel
end ZilberPink.Coordinates
