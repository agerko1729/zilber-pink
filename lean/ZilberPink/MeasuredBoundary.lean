import ZilberPink.MeasuredFiniteness
import ZilberPink.MeasuredGenericVolume
import ZilberPink.ABMScale
import ZilberPink.HorizontalJetBoundary

/-!
# Boundary estimates at the intermediate scale

An affine comparison can still use a power of the
original intrinsic scale. A generic volume estimate
at the intermediate scale makes that enlargement
polynomial in the intermediate scale as well.
-/

namespace ZilberPink.Coordinates.ModelObj

open Filter Set Topology

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {A : Set B.X}

def BandBoundaryComparison (B : ModelObj) {r : ℕ} (V : Variation B.M r) (A : Set B.X) : Prop :=
  ∀ (Z : ℕ → Subvariety B.X), (∀ a, Z a ∈ optima V.data.e (B.M.arithmeticInside A)) →
    (∀ a, a + 2 ≤ B.M.chartCost (Z a)) →
    ∀ (I : Ultrafilter ℕ), (I : Filter ℕ) ≤ atTop → ∀ (c : ℕ) (b : ℕ → B.X),
      (∀ᶠ a in (I : Filter ℕ),
        B.M.SeparatedTests (Z a) (V.bandScale (Z a)) ((V.bandScale (Z a) : ℝ)^c) (b a)) →
      ∀ x ∉ range B.regular_intoAmbient.onPoints,
        Tendsto (B.regular_intoAmbient.onPoints ∘ B.M.point ∘ b) (I : Filter ℕ) (𝓝 x) →
          V.HasAffineWithinPower I Z ∧ V.HasGenericVolume I (V.bandScale ∘ Z) Z


variable (hB : B.M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics B.M.chow A)
include hB hA

theorem no_affine_and_volume {I : Ultrafilter ℕ} {Z : ℕ → Subvariety B.X}
    (hi : (I : Filter ℕ) ≤ atTop) (hz : ∀ a, Z a ∈ optima V.data.e (B.M.arithmeticInside A))
    (hc : ∀ a, a+2 ≤ B.M.chartCost (Z a)) (hv : V.HasGenericVolume I (V.bandScale ∘ Z) Z) :
    ¬ V.HasAffineWithinPower I Z := by
  rintro ⟨u,g,k,hu,hg,hpow,⟨e⟩⟩
  obtain ⟨_,hl⟩ := e.arithmetic_optimal_lowCuts ⟨hg,hu⟩ hB hA (.of_forall hz)
  obtain ⟨N,hN⟩ := hv.height B.smooth (V.tendsto_bandScale hi hc)
  apply V.bandScale_contradiction hi hc _ hN
  apply hl.of_power_scale (show 0 < (N+1)*2*(k+1) by positivity)
  filter_upwards [hpow,hN] with a hu hh
  let b := V.bandScale (Z a)
  have hb : 0 < b := (Nat.lt_of_lt_of_le (by omega) (hc a)).trans_le (V.chartCost_le_bandScale _)
  have h : max (B.M.chartCost (Z a)) (V.intrinsicHeight (Z a)) ≤ b^(N+1) :=
    max_le ((V.chartCost_le_bandScale _).trans (Nat.le_self_pow (by omega) _))
      (hh.trans (Nat.pow_le_pow_right hb (Nat.le_succ _)))
  change u a ≤ b^((N+1)*2*(k+1))
  rw [pow_mul,pow_mul]
  exact hu.trans ((Nat.pow_le_pow_left (Nat.pow_le_pow_left h 2) k).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)))

theorem BandBoundaryComparison.stayInside (h : B.BandBoundaryComparison V A) : V.BandSamplesStayInside A := by
  intro Z hz hc
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let u := V.bandScale ∘ Z
  have hu : Tendsto u (I : Filter ℕ) atTop := V.tendsto_bandScale hi hc
  obtain ⟨c,hs⟩ := hB.exists_base_samples
  obtain ⟨b,hb,hs⟩ := hs I u Z hu (.of_forall fun a =>
    (B.M.chartCost_le_iff (hz a).1.2 _).mp (V.chartCost_le_bandScale _))
  let f := B.regular_intoAmbient.onPoints
  haveI := B.ambient.M.compactSpace_points_iff.mpr B.ambient_projective.classicallyCompact
  obtain ⟨x,_,ht⟩ := isCompact_univ.ultrafilter_le_nhds (I.map (f ∘ B.M.point ∘ b)) (by simp)
  by_cases hx : x ∈ range f
  · obtain ⟨y,rfl⟩ := hx
    have ht' : Tendsto (B.M.point ∘ b) (I : Filter ℕ) (𝓝 y) :=
      B.intoAmbient_coordinates.isEmbedding_points.isInducing.tendsto_nhds_iff.mpr ht
    have ha : IsClosed A := B.M.isClosed_of_described
      (Chow.described_of_definedOverAlgebraics (B.M.coordinates_pos (b 0)) hA)
    have hy : B.M.value y ∈ A := (ha.preimage B.M.continuous_value).mem_of_tendsto ht'
      (hb.mono fun a ha => (hz a).1.1 ha.1)

    refine ⟨I,hi,c,b,B.M.value y,hy,ht',fun j hj => ?_⟩
    have hh : B.M.Near (B.M.value y) (fun t => B.M.rep t j ≠ 0) :=
      ⟨j,hj,univ,univ_mem,fun _ h _ => h⟩
    exact hs j (hh.eventually_of_tendsto ht')
  obtain ⟨ha,hv⟩ := h Z hz hc I hi c b hb x hx ht
  exact (no_affine_and_volume hB hA hi hz hc hv ha).elim

theorem finite_descent_of_scaled_boundary (hd : V.HasDescentJets A) (hj : V.HasBandInterior A)
    (hb : B.BandBoundaryComparison V A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) :=
  finite_descent_of_band_tests hB hA hd hj (hb.stayInside hB hA)

end ZilberPink.Coordinates.ModelObj
