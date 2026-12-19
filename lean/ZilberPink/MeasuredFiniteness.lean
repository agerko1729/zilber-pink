import ZilberPink.MeasuredInterior

/-!
# Arithmetic finiteness without a separate intrinsic height estimate

On a classically compact input, the measurements at
controlled scale suffice. On a general input the
argument still needs interior limits of samples.
-/

namespace ZilberPink.Coordinates.ModelObj

open Filter Set Topology

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {A : Set B.X}
    (hB : B.M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics B.M.chow A)

include hB hA

theorem arithmetic_finite_of_band_tests (hj : V.HasBandInterior A) (hb : V.BandSamplesStayInside A) :
    (optima V.data.e (B.M.arithmeticInside A)).Finite := by
  classical
  by_contra hn
  have he (i : ℕ) : ∃ Z ∈ optima V.data.e (B.M.arithmeticInside A), i+2 ≤ B.M.chartCost Z := by
    by_contra! ht
    apply hn
    exact (B.M.chartBounded_finite (i+2)).subset
      (fun Z hZ => (B.M.chartCost_le_iff hZ.1.2 _).mp (ht Z hZ).le)
  choose Z hz hc using he
  obtain ⟨I,hi,c,b,x,hx,ht,hb⟩ := hb Z hz hc
  let k := 5*(2+(B.n+r*r))
  obtain ⟨g,d,L,D,hg,hD⟩ := hj Z hz hc x hx I hi (max k c)
  have hg' : (c:ℝ) < g := (Nat.cast_le.mpr (le_max_right _ _)).trans_lt hg
  have hk' : (k:ℝ) ≤ g := (Nat.cast_le.mpr (le_max_left _ _)).trans hg.le
  have hxi : B.M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  exact D.exclude_band_samples B.smooth hB hA hi hz hc rfl (Nat.cast_nonneg _) hg' hk' ht (hb L.j hxi) hD

theorem arithmetic_finite_iff_band_tests :
    (optima V.data.e (B.M.arithmeticInside A)).Finite ↔ V.HasBandInterior A ∧ V.BandSamplesStayInside A := by
  refine ⟨fun h => ⟨?_,V.bandSamplesStayInside_of_finite h⟩,fun h => arithmetic_finite_of_band_tests hB hA h.1 h.2⟩
  intro Z hz hc
  obtain ⟨N,hN⟩ := (h.image B.M.chartCost).bddAbove
  have h := (hc N).trans (hN (mem_image_of_mem _ (hz N)))
  omega

theorem finite_descent_of_band_tests (hd : V.HasDescentJets A) (hj : V.HasBandInterior A) (hb : V.BandSamplesStayInside A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  have hf := arithmetic_finite_of_band_tests hB hA hj hb
  rw [hd.optima_eq_arithmetic B.smooth hB hA hf]
  exact ⟨hf,fun _ h => h.1.2⟩

theorem finite_descent_of_scaled_measurements (hm : V.HasScaledMeasurements A) (hb : V.BandSamplesStayInside A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) :=
  finite_descent_of_band_tests hB hA (hm.dropJetPatches B.smooth hB).descentJets
    (hm.bandInterior B.smooth hB) hb

theorem finite_descent_compact_of_scaled_measurements (hk : IsCompact (B.M.value ⁻¹' A)) (hm : V.HasScaledMeasurements A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) :=
  finite_descent_of_scaled_measurements hB hA hm (V.bandSamplesStayInside_of_compact hB hk)

end ZilberPink.Coordinates.ModelObj
