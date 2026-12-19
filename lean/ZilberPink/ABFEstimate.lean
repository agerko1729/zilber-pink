import ZilberPink.ABFRank
import ZilberPink.ABCConclusion

/-!
# Interior arithmetic hypotheses in terms of orders of vanishing

No point is assumed to lift to the period graph. Patches
in the interior suffice for the compact conclusion.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace Variation

/-- All three bounds are hypotheses. The height exponent is
fixed for the variation. The constant for the mean order
may depend on the convergent sequence. -/
structure JetEstimates (V : Variation M r) : Prop where
  height : ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
    V.intrinsicHeight Z ≤ (2 + M.chartCost Z)^N
  patch : ∀ x : X, ∃ (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L),
    ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ), (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
      ∀ h : ℝ, ∃ g : ℝ, h < g ∧ D.HasSmallSections I u g ∧
        ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) → D.HasJetBounds I u g y

theorem JetEstimates.interior {V : Variation M r} (h : V.JetEstimates)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) : V.InteriorEstimates := by
  obtain ⟨N,hN⟩ := h.height
  have hh := (V.hasIntrinsicEstimate_iff_polynomial Set.univ).mpr ⟨N,fun Z _ => hN Z⟩
  refine ⟨hh,fun x => ?_⟩
  obtain ⟨d,L,D,hp⟩ := h.patch x
  refine ⟨d,L,D,fun I u hi hu b => ?_⟩
  obtain ⟨g,hg,hf,hj⟩ := hp I u hi hu (max 0 b)
  exact ⟨g,(le_max_right _ _).trans_lt hg,hf,
    D.hasResidueRank_of_jets hs hM ⟨(le_max_left _ _).trans hg.le,hu⟩ hh hf hj⟩

end Variation

/-- Only full infinitesimal monodromy in weight zero is tested. -/
def CompactJetEstimates : Prop :=
  ∀ (B : ModelObj), B.M.ClassicallyCompact → B.M.StableOverAlgebraics →
    ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
      4 ≤ W.r → 2 ≤ W.V.data.a (whole B.X) → W.V.JetEstimates

theorem CompactJetEstimates.interior (h : CompactJetEstimates) : CompactInteriorEstimates :=
  fun B hk hB W z hw hr hd => (h B hk hB W z hw hr hd).interior B.smooth hB

variable (h : CompactJetEstimates) (B : ModelObj) (hB : B.M.StableOverAlgebraics)
    (hk : B.M.ClassicallyCompact) {r : ℕ} (V : Variation B.M r)
include h hB hk

theorem CompactJetEstimates.finiteOptima : V.FiniteOptima :=
  h.interior.finiteOptima B hB hk V

theorem CompactJetEstimates.domainConclusion
    {z : B.X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel B.smooth z Γ) : V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  h.interior.domainConclusion B hB hk V hΓ hl

end ZilberPink.Coordinates
