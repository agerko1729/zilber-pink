import ZilberPink.LoopProjectionCrossing
import ZilberPink.AffineLoopRealization

/-!
# Eliminating the finite covering hypothesis from the geometric criterion
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X]

/-- All sheets return after passage to a smooth dominant model.
    The map need not reach the whole base or be finite. -/
theorem ProjectiveModel.exists_dominant_kernel (hs : M.Smooth) (z : X)
    (K : Subgroup (M.Loops z)) [K.Normal] (hk : K.index ≠ 0) :
    ∃ (B : ModelObj) (f : B.X → X) (hf : B.M.RegularInCharts M f),
      DenseRange f ∧ ∀ (x : B.X) (γ : Path (B.M.point x) (B.M.point x))
        (δ : Path (M.point z) (M.point (f x))),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((δ.trans (hf.onPath γ)).trans δ.symm)) ∈ K :=
  affineLoopRealization.kernel hs K hk

theorem Variation.exists_free_dominant (V : Variation M r) (hs : M.Smooth) :
    ∃ (B : ModelObj) (f : B.X → X) (hf : B.M.RegularInCharts M f),
      DenseRange f ∧ ∀ t e, e ∈ (V.pullback hf).monodromyGroup t → IsOfFinOrder e → e = 1 :=
  Variation.exists_free_of_affine affineLoopRealization hs V

theorem DominantCrossings.presentations (hc : DominantCrossings) : DominantPresentations :=
  hc.presentations_of_affine affineLoopRealization

theorem arithmeticFiniteness_of_jets_and_crossings (ha : CurveAndHigherJetTests)
    (hc : DominantCrossings) : ArithmeticFiniteness :=
  arithmeticFiniteness_of_jets_and_presentations ha hc.presentations

theorem atypicalLocus_of_jets_and_crossings (ha : CurveAndHigherJetTests)
    (hc : DominantCrossings) : AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_jets_and_crossings ha hc).atypicalLocus
end
end ZilberPink.Coordinates
