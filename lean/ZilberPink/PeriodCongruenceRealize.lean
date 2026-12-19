import ZilberPink.PeriodCongruenceLoops

/-!
# Reduction to algebraic realization of finite topological coverings
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

/-- A weak form of realization. It is enough for a regular surjection
    from a smooth irreducible model to lift through the pointed finite
    topological cover. Finiteness of the regular map is not required. -/
def ProjectiveModel.FiniteLoopRealization (M : ProjectiveModel X n) : Prop :=
  ∀ (z : X) (K : Subgroup (M.Loops z)), K.Normal → K.index ≠ 0 →
    ∃ (B : ModelObj) (f : B.X → X) (hf : B.M.RegularInCharts M f) (w : B.X) (e : z = f w),
      Surjective f ∧ (hf.loops w).range ≤ (e ▸ K : Subgroup (M.Loops (f w)))

theorem Variation.freePullback_of_realization (V : Variation M r) (z : X) (h : M.FiniteLoopRealization) :
    V.FreePullback := by
  obtain ⟨B,f,hf,w,e,hs,hk⟩ := h z (V.thirdKernel z) (V.thirdKernel_normal z)
    (ne_of_gt (V.thirdKernel_index z).1)
  subst z
  exact V.freePullback_of_thirdKernel B hf hs w hk

theorem singularPreimages_of_proper (hc : CrossingPresentations) (hp : ProperSingularGeometry)
    (hr : ∀ B : ModelObj, B.M.FiniteLoopRealization) : SingularPreimages := by
  intro B r V _ _ z Γ hΓ hl
  exact (V.domainGeometry_of_freePullback B.smooth hp hc hΓ hl.domain
    (V.freePullback_of_realization z (hr B))).2.1

theorem atypicalLocus_of_jets_and_proper (hj : CurveAndHigherJetTests) (hc : CrossingPresentations)
    (hp : ProperSingularGeometry) (hr : ∀ B : ModelObj, B.M.FiniteLoopRealization) :
    AtypicalLocusConjecture :=
  atypicalLocus_of_jets_crossings_and_singular hj hc (singularPreimages_of_proper hc hp hr)

end
end ZilberPink.Coordinates
