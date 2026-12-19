import ZilberPink.YGEstimate
import ZilberPink.YGSublevel
import ZilberPink.YGLowFibers

/-!
# Testing over a compact part of the base

Control the two integrals on the base and the number
of low-energy points in each fiber over the support.
-/

namespace ZilberPink.Energy

open MeasureTheory Set Filter Function

noncomputable section

structure PlanarCutoff (U B : Set ℂ) (ψ ρ : ℂ → ℝ) (P T C V : ℝ) : Prop where
  compact : IsCompact B
  sub : B ⊆ U
  regular : LocallyLipschitzOn U ψ
  bounded : ∀ z ∈ U, ψ z ∈ Icc 0 1
  support : ∀ z ∈ U, ψ z ≠ 0 → z ∈ B
  measurable : Measurable ρ
  continuous : ContinuousOn ρ U
  pos : ∀ z ∈ U, 0 < ρ z
  area : (∫ z in B, (ρ z)^2) ≤ V*P
  variation : (∫ z in B, ρ z * ‖fderiv ℝ ψ z‖) ≤ C*P/T

namespace PlanarCutoff

variable {U B : Set ℂ} {ψ ρ : ℂ → ℝ} {P T C V : ℝ} (h : PlanarCutoff U B ψ ρ P T C V)

include h

theorem integrable_area : IntegrableOn (fun z => (ρ z)^2) B :=
  ((h.continuous.mono h.sub).pow 2).integrableOn_compact h.compact

theorem integrable_variation (ho : IsOpen U) : IntegrableOn (fun z => ρ z * ‖fderiv ℝ ψ z‖) B := by
  obtain ⟨M,hM⟩ := (Weak.bounds_on_compact ho h.regular h.compact h.sub).1
  have hd : IntegrableOn (fun z => ‖fderiv ℝ ψ z‖) B := by
    letI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr h.compact.measure_ne_top
    refine Integrable.of_bound (measurable_fderiv ℝ ψ).norm.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem h.compact.isClosed.measurableSet] with z hz
    rw [norm_norm]
    exact hM _ hz
  exact Weak.integrable_factor h.compact h.sub hd h.continuous

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]
  {π : Ω → U} {e : Ω → ℝ} {μ ν : Measure Ω} {K L : ℝ} {d : ℕ}

theorem compact_test (ho : IsOpen U) (hc : IsCoveringMap π)
    (ha : (PlaneAtlas.ofCovering ho hc).EuclideanArea μ) (he : (PlaneAtlas.ofCovering ho hc).Regular e)
    (hp : ∀ x, 0 < e x) (hd : (PlaneAtlas.ofCovering ho hc).GradientBound μ e ρ)
    (hf : (PlaneAtlas.ofCovering ho hc).LowFibers e B (2*K) d) (hK : 0 < K)
    : HasCompactSupport ((PlaneAtlas.ofCovering ho hc).test K ψ e) := by
  have hs := PlaneAtlas.test_support (A := PlaneAtlas.ofCovering ho hc) h.compact.isClosed he.continuous
    (fun x => h.support _ (π x).property) hK
  have hcomp := PlaneAtlas.compact_sublevel ho hc ha he hp hd h.continuous h.compact h.sub (fun z hz => (hf z hz).1)
  exact hcomp.of_isClosed_subset (isClosed_tsupport _) hs

theorem estimate (ho : IsOpen U) (hc : IsCoveringMap π)
    (ha : (PlaneAtlas.ofCovering ho hc).EuclideanArea μ) (he : (PlaneAtlas.ofCovering ho hc).Regular e)
    (hp : ∀ x, 0 < e x) (hd : (PlaneAtlas.ofCovering ho hc).GradientBound μ e ρ)
    (hf : (PlaneAtlas.ofCovering ho hc).LowFibers e B (2*K) d) (hK : 0 < K)
    (hl : (PlaneAtlas.ofCovering ho hc).Laplacian (Weak.potential ∘ e) ν)
    (hL : ∀ s, |deriv (Cutoff.energy K) s| ≤ L) :
    Nonempty (CutoffEstimate Ω ((d:ℝ)*P) T K C V L (∫ x, (PlaneAtlas.ofCovering ho hc).test K ψ e x ∂ν)) := by
  let A := PlaneAtlas.ofCovering ho hc
  let S := tsupport (A.test K ψ e)
  have hcomp : IsCompact S := h.compact_test ho hc ha he hp hd hf hK
  have hs : S ⊆ A.sublevel B e K :=
    PlaneAtlas.test_support h.compact.isClosed he.continuous (fun x => h.support _ (π x).property) hK
  have ht : MapsTo A.proj S B := fun _ hx => (hs hx).1
  have hn := hf.count ht (fun _ hx => (show e _ ≤ K from (hs hx).2).trans (by linarith))
  exact PlaneAtlas.cutoff_estimate_counted ho (fun x => (π x).property) ha he hp hl h.regular
    (fun x _ => h.bounded _ (π x).property) hcomp Subset.rfl h.measurable h.continuous h.pos
    (hd S hcomp) hK hL hn h.compact.isClosed.measurableSet h.sub ht h.integrable_area
    (h.integrable_variation ho) h.area h.variation

end PlanarCutoff

theorem CutoffEstimate.enlarge {Ω : Type*} [MeasurableSpace Ω] {D D' T K C V L I : ℝ}
    (h : CutoffEstimate Ω D T K C V L I) (hd : D ≤ D') (hc : 0 ≤ C) (hv : 0 ≤ V) (ht : 0 ≤ T) :
    Nonempty (CutoffEstimate Ω D' T K C V L I) :=
  ⟨{ h with
    psi_bound := h.psi_bound.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc) ht)
    area_bound := h.area_bound.trans (mul_le_mul_of_nonneg_left hd hv) }⟩

end
end ZilberPink.Energy
