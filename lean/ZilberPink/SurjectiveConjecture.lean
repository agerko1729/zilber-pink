import ZilberPink.SurjectiveDominating
import ZilberPink.SurjectiveOptima
import ZilberPink.AtypicalLocusResidual

/-!
# Realization on a dominant source

When testing all variations in the remaining numerical
range, it suffices to find a comparison after a dominant
regular pullback. Different subvarieties can use different
sources. Only the powers of the comparing system need
satisfy the estimates.
-/

namespace ZilberPink.Coordinates

open Set Function
noncomputable section

def DominatingComparisons : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) →
    4 ≤ r → 2 ≤ V.data.a (whole B.X) → (∀ z, 4 ≤ V.monodromyDimension z) →
    ∃ (C : ModelObj) (f : C.X → B.X) (hf : C.M.RegularInCharts B.M f),
      DenseRange f ∧ ∃ R : (V.pullback hf).MovingLoopRealization C.smooth, R.B.ComparedPowers R.W

theorem CurveAndHigherComparisons.dominating (h : CurveAndHigherComparisons) : DominatingComparisons :=
  fun B r V hp hd hr ha hm => ⟨B,id,B.M.regular_id,surjective_id.denseRange,h B r V hp hd hr ha hm⟩

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem DominatingComparisons.exists_dominating (h : DominatingComparisons) (hp : ∀ z, Nonempty (FaithfulSpread B z))
    (hd : sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) :
    ∃ (C : ModelObj) (f : C.X → B.X) (hf : C.M.RegularInCharts B.M f), DenseRange f ∧ (V.pullback hf).FiniteOptima := by
  by_cases hr : 4 ≤ r
  swap
  · exact ⟨B,id,B.M.regular_id,surjective_id.denseRange,fun _ hc => V.finite_optima_low_rank (by omega) hc⟩
  by_cases ha : 2 ≤ V.data.a (whole B.X)
  swap
  · exact ⟨B,id,B.M.regular_id,surjective_id.denseRange,fun _ hc => V.finite_optima_of_domain_le_one (by omega) hc⟩
  by_cases hm : ∀ x, 4 ≤ V.monodromyDimension x
  swap
  · push Not at hm
    obtain ⟨x,hx⟩ := hm
    exact ⟨B,id,B.M.regular_id,surjective_id.denseRange,
      V.finiteOptima_of_orbitSpread (V.spread_of_small_monodromy B.smooth x (by omega))⟩
  obtain ⟨C,f,hf,he,R,hR⟩ := h B r V hp hd hr ha hm
  refine ⟨C,f,hf,he,R.finiteOptima ((R.B.arithmeticJointFinite_iff_powers R.W R.stable).mpr ?_)⟩
  exact fun i A hA => (hR.measured.descend R.stable i A hA).1

theorem DominatingComparisons.finite_one (h : DominatingComparisons) (hp : V.data.p (whole B.X) = 1) : V.FiniteOptima := by
  obtain ⟨C,f,hf,hd,he,hC⟩ := V.exists_faithful_curve_one hp
  obtain ⟨T,g,hg,hg',hT⟩ := h.exists_dominating (V.pullback hf) hC (Or.inl ⟨hd,he⟩)
  have hU : hg.imageClosure (whole T.X) = whole C.X := by
    apply SetLike.coe_injective
    change closure (g '' univ) = univ
    rw [image_univ,hg'.closure_eq]
  have hn : (V.pullback (hf.comp hg)).data.p (whole T.X) ≠ 0 := by
    change ((V.pullback hf).pullback hg).data.p (whole T.X) ≠ 0
    rw [(V.pullback hf).pullback_period hg C.smooth,hU,he]
    exact one_ne_zero
  exact (V.finiteOptima_iff_nonconstant_one B.smooth hp (hf.comp hg) hn T.smooth).mpr hT

theorem DominatingComparisons.finiteOptima (h : DominatingComparisons) : V.FiniteOptima := by
  apply V.finiteOptima_of_dense_pullbacks
  intro C f hf
  obtain ⟨P,hP⟩ := C.exists_faithful_piece
  let W := (V.pullback hf).pullback P.regular
  by_cases hp : 2 ≤ W.data.p (whole P.B.X)
  · obtain ⟨T,g,hg,hd,hT⟩ := h.exists_dominating W hP (Or.inr hp)
    obtain ⟨Q,hQ⟩ := W.exists_finite_piece_of_dominating (Y := whole P.B.X) hg hd.closure_eq hT
    exact ⟨P.refineOpen Q,hQ _ isClosed_univ⟩
  by_cases he : W.data.p (whole P.B.X) = 1
  · exact ⟨P,h.finite_one W he _ isClosed_univ⟩
  have hz : W.data.p (whole P.B.X) = 0 := by
    have hn : 0 ≤ W.data.p (whole P.B.X) := Int.natCast_nonneg _
    omega
  have hu : W.OrbitSpreadLE univ 1 := by
    intro x _ y _
    have he' := W.pointOrbitRank_eq_of_chosen (z := x) le_rfl
      (W.chosenPeriodMap_constant_on le_rfl P.B.smooth hz (mem_univ x) (mem_univ y))
    omega
  exact ⟨P,W.finiteOptima_of_orbitSpread hu _ isClosed_univ⟩

theorem arithmeticFiniteness_of_dominating_comparisons (h : DominatingComparisons)
    (hg : HigherGeometryBeyondFiniteBoundary) : ArithmeticFiniteness := by
  apply arithmeticFiniteness_iff_integral.mpr
  intro X _ _ n M hs r V z Γ hΓ hl hQ hI hk hp hd hc
  rw [← V.hodgeSingular_eq hΓ hQ (V.normalizes_of_preserves_domain hs z hl.1) hs]
  let A : ModelObj := ⟨X,n,M,hs⟩
  refine V.domainConclusion_of_finiteOptima hs hΓ ?_ (h.finiteOptima (B := A) V)
  by_cases ht : M.ClassicallyCompact
  · exact V.domainGeometry_compact hs hΓ hl.domain ht
  exact noncompactGeometry_iff_higher.mpr (higherPeriodGeometry_iff_beyond_finite_boundary.mpr hg)
    X n M hs r V hk hp hd ht z Γ hΓ hl hQ hI

theorem atypicalLocus_of_dominating_comparisons (h : DominatingComparisons)
    (hg : HigherGeometryBeyondFiniteBoundary) : AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_dominating_comparisons h hg).atypicalLocus

end
end ZilberPink.Coordinates
