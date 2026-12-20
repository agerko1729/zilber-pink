import ZilberPink.ScalarOrbitDyadic
import ZilberPink.AdjointTraceCriterion

/-! The arithmetic tests use the original variation even for a moving adjoint extension. -/

namespace ZilberPink.ScalarOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {G Γ Y : Type} [Group G] [Group Γ] [Group Y] [TopologicalSpace Y]

open Coordinates
variable {P : Finset ℂ} {x : AffineLine.Space P}
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ (AffineLine.planePoint x).val)
    {V : Variation (AffineLine.model P) r} (D : V.MonodromySplit (AffineLine.smooth P) x)

theorem plane_adjoint {S : Set ((AffineLine.model P).Loops x)} (hg : Submonoid.closure S = ⊤) (hs : S.Finite) :
    Criteria (completed (AffineLine.galoisAction hP hx) (V.integerPiMatrices x)) S r
      (AffineLine.HasAdjoint hP hx D) (traceOrbit (AffineLine.galoisAction hP hx) (matrixTrace (V.dyadicPi x))).ncard := by
  rw [AffineLine.hasAdjoint_iff_finiteTrace hP hx D]
  exact dyadic_criteria _ (AffineLine.galoisAction_apply_continuous hP hx) (V.integerPiMatrices x) hg hs

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {A : M.CurveProjection P} (hA : A.Arithmetic) {z : X} (hz : M.AlgebraicPoint z)
    {W : Variation M r} {hm : M.Smooth} (E : W.MonodromySplit hm z)

theorem curve_adjoint {S : Set (M.Loops z)} (hg : Submonoid.closure S = ⊤) (hs : S.Finite) :
    Criteria (completed (hA.galoisAction hz) (W.integerPiMatrices z)) S r
      (hA.HasAdjoint hz E) (traceOrbit (hA.galoisAction hz) (matrixTrace (W.dyadicPi z))).ncard := by
  rw [hA.hasAdjoint_iff_finiteTrace hz E]
  exact dyadic_criteria _ (hA.continuous_galoisAction_apply hz) (W.integerPiMatrices z) hg hs

end
end ZilberPink.ScalarOrbit
