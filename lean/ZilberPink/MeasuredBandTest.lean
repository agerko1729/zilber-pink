import ZilberPink.MeasuredGroupHeight
import ZilberPink.AuxiliaryJetMeasurements
import ZilberPink.LogarithmicJetComparison

/-!
# Measurement at controlled scale in a single degree

The scale may vary at each index. A fixed power bound
is imposed only in the degree defining all point groups
and at order one. No analogous bound is used for the
measurements that estimate the jet orders.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


namespace Representative

variable {D} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))


open Jets

/-- This extra hypothesis only concerns a lower volume bound.
The auxiliary center may be different from all the centers
used for the linear jet estimates. -/
def HasScaledBand : Prop :=
  let l := equationDegree V.weight V.label
  ∀ T : X → Prop, M.Near x T → ∀ K : ℝ, ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧ (Jets.radius V.label:ℝ) ≤ C ∧
    ∀ᶠ a in (I : Filter ℕ), ∃ (v : X) (k : ℝ) (B : PolynomialBasis (P.jetGroup a) l)
      (e : PolynomialGauge (P.jetGroup a) l) (φ : Vec (Locus.dimension P.N.s) → Mat r) (η : ℝ),
      T v ∧ K ≤ k ∧ k ≤ (u a : ℝ)^c ∧ 0 ≤ η ∧
      Submodule.span ℤ (Set.range B) = integralPolynomials (P.jetGroup a) l ∧
      QuotientGauge V.weight V.label (V.Q D.i) (V.H D.i v) e ∧
      HasMeasuredBands (P.jetGroup a) V.label (V.H D.i v) φ l 1 B e k C η

include hM hu hy in
theorem volumeBound_of_scaledBand (hs : M.Smooth) (h : P.HasScaledBand) : P.HasVolumeBound := by
  let l := equationDegree V.weight V.label
  obtain ⟨K,hK,hT⟩ := V.near_gauge_bound hs D.mem
  obtain ⟨C,c,hC,hC',h⟩ := h _ hT K
  refine ⟨C*l,c,by positivity,?_⟩
  filter_upwards [P.jetGroup_dimension hs hM hu hy,h] with a hG ha
  obtain ⟨hG,_⟩ := hG
  obtain ⟨v,k,B,e,φ,η,⟨hi,hg⟩,hk,hk',hη,hB,he,hm⟩ := ha
  refine ⟨k,hK.trans_le hk,hk',B,e,hB,(hg k C hk hC _ hG.one_mem l e he).1,?_⟩
  simpa only [mul_assoc] using hm.volume_ge (V.polarized _ _ hi).basis (hK.trans_le hk) hη hC'

include hM hu hy in
theorem bandTest_of_volume (hs : M.Smooth) (h : P.HasVolumeBound) (hj : D.HasDropJetTest I u g y) :
    D.HasBandTest I u g y :=
  ⟨hj,z,P,P.height_of_volume hM hu hy hs h⟩

include hM hu hy in
theorem bandTest_of_measurements (hs : M.Smooth) (hm : P.HasMeasurements) (hv : P.HasScaledBand) :
    D.HasBandTest I u g y :=
  P.bandTest_of_volume hM hu hy hs (P.volumeBound_of_scaledBand hM hu hy hs hv)
    (P.dropJetTest_of_measuredTests hM hu hy hs hm)

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
