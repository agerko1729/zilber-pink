import ZilberPink.AtypicalLocusReduction
import ZilberPink.ACGCompare

/-!
# Arithmetic comparisons sufficient for the atypical locus

The line and marker hypotheses yield the height bound.
The realizing systems, the arithmetic comparisons on
their powers and noncompact geometry remain open.
-/

namespace ZilberPink.Coordinates

open Filter ModelObj
open scoped Topology

/-- The local part of the measurement estimate, without
an assumption on intrinsic height. -/
def Variation.MeasuredPatches {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) : Prop :=
  ∀ x : X, ∃ (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L),
    ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ), (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
      ∀ h : ℝ, ∃ g : ℝ, h < g ∧ D.HasSmallSections I u g ∧
        ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) → ∀ z (P : D.Representative I u g y z),
          P.Contained → P.HasMeasurements

/-- Comparisons on the ordinary powers of a chosen system. -/
def ModelObj.ComparedPowers (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w) : Prop :=
  ∀ i : ℕ, let S := origin.power B i
    let V := (origin.joint B W i).V
    V.HasHeightComparison ∧ V.MeasuredPatches ∧ (¬S.M.ClassicallyCompact → S.SectorComparison V Set.univ)

theorem ModelObj.ComparedPowers.measured {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}
    (h : B.ComparedPowers W) : B.MeasuredPowers W := by
  intro i
  obtain ⟨hh,hp,hb⟩ := h i
  exact ⟨⟨hh.polynomial (origin.power B i).smooth,hp⟩,hb⟩

theorem arithmeticFiniteness_of_comparedLoops
    (hr : RealizesMoving (fun B W => B.ComparedPowers W)) (hg : NoncompactGeometry) :
    ArithmeticFiniteness := by
  apply arithmeticFiniteness_of_measuredLoops _ hg
  intro X _ _ n M hs r V hk hp hd hc hm
  obtain ⟨R,h⟩ := hr X n M hs r V hk hp hd hc hm
  exact ⟨R,h.measured⟩

theorem atypicalLocus_of_comparedLoops
    (hr : RealizesMoving (fun B W => B.ComparedPowers W)) (hg : NoncompactGeometry) :
    AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_comparedLoops hr hg).atypicalLocus

end ZilberPink.Coordinates
