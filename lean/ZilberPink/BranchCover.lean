import ZilberPink.BranchProper
import ZilberPink.BranchFill
import ZilberPink.PeriodExchangeSquare

/-! # Applying the local graph and stabilizer tests on a dominating open model -/

namespace ZilberPink.Coordinates.Variation

open Filter Set DomainQuotient ProjectiveModel
open scoped Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [IrreducibleSpace X] [IrreducibleSpace Y]
    {n d r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel Y d} (V : Variation M r) (hs : M.Smooth)
    {U : Set Y} [IrreducibleSpace U] (ho : IsOpen U) {f : U → X}
    (hf : (N.restrictOpen ho).RegularInCharts M f)
    {z : U} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup (f z) ≤ Γ) (hl : V.DomainLevel hs (f z) Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q (f z)) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q (f z)) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup (f z)) (V.genericGroup (f z)))

include hl hQ hI hN in
theorem isClosed_singular_of_selections (ht : N.Smooth) (hk : N.ClassicallyCompact) (hd : Function.Surjective f)
    (hc : M.HasExactCrossingCover) (hpr : CompactLifts (V.hodgePeriodMap hΓ hs))
    (heq : ∀ x ∉ U, ∃ (A : N.CuspChart U x) (P : (V.pullback hf).PowerCusp (openValue U ∘ A.g))
      (η : Path ((N.restrictOpen ho).point P.center) ((N.restrictOpen ho).point z)), P.SelectionEquations η Γ) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  let K := N.restrictOpen ho
  have hu := N.smooth_restrictOpen ho ht
  let W := V.pullback hf
  let H := (V.pullback_monodromyGroup_le hf z).trans hΓ
  let D := V.hodgeDomain (f z)
  letI : LocallyCompactSpace (DomainQuotient (w := W.weight) (a := W.label) (Q := W.Q z) Γ D) :=
    V.locallyCompactSpace_domain hs hΓ hl
  have hm : ∀ x, W.polarizedPeriodMap H x ∈ PolarizedQuotient.mk Γ '' D := by
    intro x
    rw [V.pullback_polarizedPeriodMap hf hΓ H]
    exact V.period_mem_hodgeDomain hΓ hs _
  have hp : (V.data.p (whole X)).toNat = (W.data.p (whole U)).toNat := by
    change _ = ((V.pullback hf).data.p (whole U)).toNat
    rw [V.pullback_period hf hs,hf.imageClosure_whole hd.denseRange]
  have hD : LocallySaturated Γ D := V.hodgeDomain_locallySaturated hQ hN hs
  let P := W.domainBranch hu H hQ hI hD hm hp
  have hg : P.GenericOrders := W.genericOrders_of_selections hu H hQ hI hD hm hp ht hk heq
  have he (y) : P.val y = V.hodgePeriodMap hΓ hs (M.point (f y)) := Subtype.ext (V.pullback_polarizedPeriodMap hf hΓ H (K.point y))
  have hR := V.isClosed_equalPeriod hs hc hΓ hl
  have hpair := (hf.comp (K.regular_fst M)).segreMk (K.regular_snd M)
  exact (hf.isClosed_iff_preimage hd (V.isClosed_domainSingular_preimage_classical hs hΓ hl)).mpr
    (V.isClosed_singular_of_branch hs hΓ hl hQ hI hN hpr hu P hg f he (hR.preimage hpair.continuous))

end
end ZilberPink.Coordinates.Variation
