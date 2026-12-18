import ZilberPink.CurveComplexity
import ZilberPink.ImageConclusion
import ZilberPink.LowRank

/-!
# Curve cases in terms of the marked image and parallel transport
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

namespace Variation

/-- On a classically connected smooth curve, rank at most three
suffices without any arithmetic comparison hypothesis. -/
theorem imageConclusion_low_rank_curve (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (hc : M.ClassicallyConnected) (hr : r ≤ 3) (z : X) {A : Set X} (hA : IsClosed A) :
    V.ImageLocusConclusion z A := by
  have h := hs.2.analyticCover hc
  exact (V.imageLocusConclusion_iff (ProjectiveModel.analyticCover_of_dim_le_one hs hd h) z A).mpr
    (conclusion_low_rank_curve V hr hs hd (Or.inr h) A hA)

/-- In arbitrary rank on a connected smooth projective curve
the missing bound can be expressed by integral tensors. -/
theorem imageConclusion_iff_of_projective_curve (hs : M.Smooth) (hd : sdim (whole X) = 1)
    (hc : M.ClassicallyConnected) (hp : M.Projective) (z : X) (A : Set X) :
    V.ImageLocusConclusion z A ↔ V.BoundedMaxima A := by
  have h := ProjectiveModel.analyticCover_of_dim_le_one hs hd.le (hs.2.analyticCover hc)
  exact (V.imageLocusConclusion_iff h z A).trans (V.conclusion_iff_of_projective_curve hs hd hc hp A)

end Variation

/-- A concrete base with no geometric premises on its subvarieties. -/
theorem AffineLine.imageConclusion_low_rank (F : Finset ℂ) (W : Variation (AffineLine.model F) r)
    (hr : r ≤ 3) (z : AffineLine.Space F) {A : Set (AffineLine.Space F)} (hA : IsClosed A) :
    W.ImageLocusConclusion z A :=
  (W.imageLocusConclusion_iff (AffineLine.analyticCover F) z A).mpr
    (AffineLine.conclusion_low_rank F W hr A hA)

end ZilberPink.Coordinates
