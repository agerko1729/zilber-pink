import ZilberPink.AAWInputs
import ZilberPink.AAWSamples
import ZilberPink.AARInput

/-!
# Arithmetic optima on a compact input from local comparison

The base points and their precision exponent are chosen
before the local arithmetic patch. The estimates are only
used for a growing sequence of optima.
-/

namespace ZilberPink.Coordinates.Variation

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {A : Set X}

theorem CompactComparisonInputs.finite (h : V.CompactComparisonInputs A) (hs : M.Smooth)
    (hM : M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hk : IsCompact (M.value ⁻¹' A)) :
    (optima V.data.e (inside A)).Finite := by
  apply V.finite_of_intrinsic_affine hM hA h.descent
  intro Z hz hc u
  obtain ⟨I,hI,hl,hh⟩ := h.estimates Z hz hc
  have hu : Tendsto u (I : Filter ℕ) atTop := V.tendsto_intrinsicScale hI hc
  have hb : ∀ᶠ a in (I : Filter ℕ), Z a ∈ M.chartBounded (u a) :=
    .of_forall fun a => (M.chartCost_le_iff (h.descent _ (hz a)) _).mp (V.chartCost_le_intrinsicScale _)
  obtain ⟨c,b,x,hx,ht,hb⟩ := hM.exists_samples_in_compact hk hu hb (.of_forall fun a => (hz a).1)
  let k := 5*(2+(n+r*r+r*r))
  obtain ⟨g,hg,d,L,D,hD⟩ := hl x hx (max (c : ℝ) (k : ℝ))
  have hg' : (c : ℝ) < g := (le_max_left _ _).trans_lt hg
  have hk' : (k : ℝ) ≤ g := (le_max_right _ _).trans hg.le
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  refine ⟨I,g,hI,(Nat.cast_nonneg _).trans hg'.le,?_,hh⟩
  exact D.exists_affineInput_of_samples hs hM ⟨Nat.cast_nonneg _,hu⟩ hg' hk' ht (hb _ hj)
    (V.eventually_mul_intrinsicHeight hI hc) hD

theorem CompactComparisonInputs.finite_of_compact (h : V.CompactComparisonInputs A) (hs : M.Smooth)
    (hM : M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics M.chow A) (hk : M.ClassicallyCompact) :
    (optima V.data.e (inside A)).Finite := by
  haveI := M.compactSpace_points_iff.mpr hk
  have hc := M.isClosed_of_described
    (Chow.described_of_definedOverAlgebraics (M.coordinates_pos (Classical.arbitrary X)) hA)
  exact h.finite hs hM hA (hc.preimage M.continuous_value).isCompact

theorem compactComparisonInputs_iff (V : Variation M r) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hk : IsCompact (M.value ⁻¹' A)) :
    V.CompactComparisonInputs A ↔ (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) :=
  ⟨fun h => ⟨h.finite hs hM hA hk,h.descent⟩,fun h => V.compactComparisonInputs_of_finite h.1 h.2⟩

end ZilberPink.Coordinates.Variation
