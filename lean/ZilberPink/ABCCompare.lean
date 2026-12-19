import ZilberPink.ABCSection
import ZilberPink.AAYDisplace

/-!
# The interior comparison in terms of sections and rank

Representatives with gap in the ambient affine space
exist without an arithmetic hypothesis. Given the two
smallness estimates, their rank condition is equivalent
to the existence of a displaced graph representative
with the Lie inclusion.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r
local notation "π" => FrameTuple.base n r
local notation "b" => L.g ∘ L.q ∘ π

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

theorem Representative.rankBound_iff_of_small {D : V.ArithmeticPatch L}
    (P : D.Representative I u g y z) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hh : V.HasIntrinsicEstimate Set.univ) (hf : D.HasSmallSections I u g) :
    P.RankBound ↔ D.HasDisplacedLie I u g y := by
  have hv := D.lowDetectorSection_of_small hs hM hu hy P.close P.gap P.N P.B hh hf
  exact P.rankBound_iff_displacedLie hs hM hu hy
    (D.containment_of_lowSection hM hu hy P.close P.gap P.N P.B hv)

def HasResidueRank (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) : Prop :=
  ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
    ∀ z (P : D.Representative I u g y z), P.RankBound

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch

namespace ZilberPink.Coordinates.Variation

open Filter
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

/-- These are arithmetic estimates to prove. The patches must supply
an algebraic comparison frame and filtration in the specified sense. -/
structure InteriorEstimates : Prop where
  height : V.HasIntrinsicEstimate Set.univ
  patch : ∀ x : X, ∃ (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L),
    ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ), (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
      ∀ h : ℝ, ∃ g : ℝ, h < g ∧ D.HasSmallSections I u g ∧ D.HasResidueRank I u g

variable {V}

theorem InteriorEstimates.displaced (h : V.InteriorEstimates) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (A : Set X) : V.HasDisplacedPatches A := by
  intro x _
  obtain ⟨d,L,D,hp⟩ := h.patch x
  refine ⟨d,L,D,fun I u hi hu b => ?_⟩
  obtain ⟨g,hg,hf,hr⟩ := hp I u hi hu (max 0 b)
  have ht : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop := ⟨(le_max_left _ _).trans hg.le,hu⟩
  refine ⟨g,(le_max_right _ _).trans_lt hg,fun y hy => ?_⟩
  obtain ⟨z,⟨P⟩⟩ := D.exists_representative hM ht hy
  exact (P.rankBound_iff_of_small hs hM ht hy h.height hf).mp (hr y hy z P)

end ZilberPink.Coordinates.Variation
