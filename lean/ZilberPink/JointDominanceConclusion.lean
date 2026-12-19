import ZilberPink.JointDominanceResidual
import ZilberPink.JointDominanceCurves
import ZilberPink.AtypicalLocusResidual

/-!
# The remaining realization problem in a single Lie ideal

Keep the numerical and spread restrictions on the original
variations. Remove the cases detected after a finite source
cover. In the others it suffices to realize the full-moving
adjoint subsystem on the smallest remaining ideal.
-/

namespace ZilberPink.Coordinates

open Set Function
noncomputable section

def Variation.HasCoverTarget {A : ModelObj} {r : ℕ} (V : Variation A.M r) : Prop :=
  ∃ (C : ModelObj) (f : C.X → A.X) (hf : C.M.RegularInCharts A.M f),
    IsCoveringMap hf.onPoints ∧ Surjective f ∧ (∀ x, (f ⁻¹' {x}).Finite) ∧
    ∃ (B : ModelObj) (g : C.X → B.X) (hg : C.M.RegularInCharts B.M g) (z : C.X),
      B.M.StableOverAlgebraics ∧ hg.HasHodgeLifts ∧ (V.pullback hf).FiniteKernelImage hg z

theorem Variation.HasCoverTarget.realization {A : ModelObj} {r : ℕ} {V : Variation A.M r}
    (h : V.HasCoverTarget) : Nonempty (V.MovingLoopRealization A.smooth) := by
  obtain ⟨_,_,hf,hc,ho,hh,_,_,hg,z,hb,hl,ht⟩ := h
  obtain ⟨R,_⟩ := ht.exists_realization_cover hc ho hh hb hl
  exact ⟨R⟩

def ResidualIdealRealizations : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) →
    4 ≤ r → 2 ≤ V.data.a (whole B.X) → (∀ z, 4 ≤ V.monodromyDimension z) →
    ¬ V.HasCoverTarget → (∀ z (D : V.ResidualMonodromy z), 0 < D.s) →
    ∃ (z : B.X) (D : V.ResidualMonodromy z), Nonempty (D.residual.variation.MovingLoopRealization B.smooth)

theorem remainingRealizations_iff_ideals : RemainingRealizations ↔ ResidualIdealRealizations := by
  constructor
  · intro h B r V hs hd hr ha hm _ _
    let z := Classical.arbitrary B.X
    obtain ⟨D⟩ := V.exists_residualMonodromy z
    refine ⟨z,D,D.realization_iff.mp ?_⟩
    by_cases hc : B.HasDominantTarget V
    · exact hc.realization
    exact h B r V hs hd hr ha hm hc
  intro h B r V hs hd hr ha hm _
  by_cases hc : V.HasCoverTarget
  · exact hc.realization
  by_cases hn : ∀ z (D : V.ResidualMonodromy z), 0 < D.s
  · obtain ⟨z,D,hD⟩ := h B r V hs hd hr ha hm hc hn
    exact D.realization_iff.mpr hD
  push Not at hn
  obtain ⟨z,D,hD⟩ := hn
  exact D.realization_of_zero (by omega)

theorem atypicalLocus_of_residual_ideals (hr : ResidualIdealRealizations)
    (hp : ArithmeticPowerComparisons) (hg : HigherGeometryBeyondFiniteBoundary) : AtypicalLocusConjecture :=
  atypicalLocus_of_remaining_inputs (remainingRealizations_iff_ideals.mpr hr) hp hg

end
end ZilberPink.Coordinates
