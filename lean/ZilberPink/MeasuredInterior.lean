import ZilberPink.MeasuredBandTest
import ZilberPink.MeasuredDescent
import ZilberPink.ABHInterior

/-!
# Interior comparisons at the intermediate scale

For arithmetic finiteness the tests need only apply
to sequences on arithmetic optima at their specified
scale. Bounds on the chosen band scales may depend
on the sequence. For descent the volume estimate is
unnecessary.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (A : Set X)

/-- The threshold is chosen before the local chart and
the sampled sequence on the optima after the chart. -/
def HasBandInterior : Prop :=
  ∀ (Z : ℕ → Subvariety X), (∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A)) →
    (∀ a, a+2 ≤ M.chartCost (Z a)) →
    ∀ x ∈ A, ∀ I : Ultrafilter ℕ, (I : Filter ℕ) ≤ atTop → ∀ h : ℕ,
      ∃ (g : ℝ) (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L), (h:ℝ) < g ∧
        ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
          (∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X)) → D.HasBandTest I (V.bandScale ∘ Z) g y

/-- A stronger sufficient condition stated solely with
auxiliary measurements and a scale bound in one degree. -/
def HasScaledMeasurements : Prop :=
  ∀ x ∈ A, ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ), (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
    ∀ h : ℕ, ∃ (g : ℝ) (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L), (h:ℝ) < g ∧
      ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
        (∀ᶠ a in (I : Filter ℕ), y a ∈ A) →
          ∃ z, ∃ P : D.Representative I u g y z, P.HasMeasurements ∧ P.HasScaledBand

def BandSamplesStayInside : Prop :=
  ∀ Z : ℕ → Subvariety X, (∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A)) →
    (∀ a, a + 2 ≤ M.chartCost (Z a)) →
    ∃ I : Ultrafilter ℕ, (I : Filter ℕ) ≤ atTop ∧ ∃ (c : ℕ) (b : ℕ → X) (x : X),
      x ∈ A ∧ Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x)) ∧
      ∀ j, M.rep x j ≠ 0 → M.BaseSamples I (V.bandScale ∘ Z) c j Z b

variable {A}

theorem bandSamplesStayInside_of_compact (hM : M.StableOverAlgebraics)
    (hk : IsCompact (M.value ⁻¹' A)) : V.BandSamplesStayInside A := by
  intro Z hz hc
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hI : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  refine ⟨I,hI,hM.exists_samples_in_compact hk (V.tendsto_bandScale hI hc) ?_ ?_⟩
  · exact .of_forall fun a => (M.chartCost_le_iff (hz a).1.2 _).mp (V.chartCost_le_bandScale _)
  · exact .of_forall fun a => (hz a).1.1

theorem bandSamplesStayInside_of_finite (hf : (optima V.data.e (M.arithmeticInside A)).Finite) :
    V.BandSamplesStayInside A := by
  obtain ⟨b,hb⟩ := (hf.image M.chartCost).bddAbove
  intro Z hz hc
  have h := (hc b).trans (hb (mem_image_of_mem _ (hz b)))
  omega

variable {V} (h : V.HasScaledMeasurements A) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
include h hs hM

theorem HasScaledMeasurements.dropJetPatches : V.HasDropJetPatches A := by
  intro x hx I u hi hu c
  obtain ⟨g,d,L,D,hg,h⟩ := h x hx I u hi hu c
  refine ⟨g,d,L,D,hg,fun y hy ha => ?_⟩
  obtain ⟨z,P,hm,_⟩ := h y hy ha
  exact P.dropJetTest_of_measuredTests hM ⟨(Nat.cast_nonneg _).trans hg.le,hu⟩ hy hs hm

theorem HasScaledMeasurements.bandInterior : V.HasBandInterior A := by
  intro Z hz hc x hx I hi c
  have hu := V.tendsto_bandScale hi hc
  obtain ⟨g,d,L,D,hg,h⟩ := h x hx I _ hi hu c
  refine ⟨g,d,L,D,hg,fun y hy ha => ?_⟩
  obtain ⟨z,P,hm,hv⟩ := h y hy (ha.mono fun a h => (hz a).1.1 h)
  exact P.bandTest_of_measurements hM ⟨(Nat.cast_nonneg _).trans hg.le,hu⟩ hy hs hm hv

end ZilberPink.Coordinates.Variation
