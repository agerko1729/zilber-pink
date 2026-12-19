import ZilberPink.AAYImage
import ZilberPink.AAYRepresentative

/-!
# From the rank comparison to logarithmic surjectivity

Containment bounds the tangent image from above. The
numerical lower bound has the opposite direction and
therefore gives equality, even off the graph.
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

open scoped Matrix.Norms.Frobenius

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

namespace Representative

variable {D} (P : D.Representative I u g y z) (K : GroupLog V.weight V.label)

theorem logMark_image (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) (hr : P.RankBound) (hc : P.Contained) :
    ∀ᶠ a in (I : Filter ℕ),
      ((PrimeChart.zariskiTangent (P.N.prime a) (z a)).map (fderiv ℂ (D.logMark K) (z a)).toLinearMap : Set (Mat r)) =
        lie (V.germGroup (P.B.Y a) D.i (b (z a))) ∧
      ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (P.N.prime a) → D.logMark K w ∈ lie (V.germGroup (P.B.Y a) D.i (b (z a))) := by
  have hz := P.limit hu hy
  have ht := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto.comp hz
  have hh := (D.marking_one ▸ D.marking_analytic.continuousAt.tendsto).eventually K.detects
  have hp := D.residue_baseSamples hM hu hy P.close P.gap P.N
  filter_upwards [P.B.immersedPlot hp hu.2 hM,ht.eventually D.eventually_shift,P.N.system.zero,hr,hc,
    hz.eventually (D.logMark_rank K),hz.eventually (D.logMark_analytic K).eventually_analyticAt,
    hz.eventually hh.eventually_nhds] with a hP hi hn hr hc he ha hh
  obtain ⟨B⟩ := hP
  obtain ⟨t,_,ht,hG,_,hd,_⟩ := V.germGroup_maximal hs B.toLocalPlot hi.mem
  change V.germGroup (P.B.Y a) D.i (b (z a)) = V.markedGroup D.i t at hG
  rw [hG] at hc ⊢
  let W := V.chartLieSpace ht
  have h : ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (P.N.prime a) → D.logMark K w ∈ W := by
    filter_upwards [hh,hc] with w h hw hv
    exact (h (V.H D.i t) (V.polarized _ _ ht).basis).mp (hw hv)
  let T := PrimeChart.zariskiTangent (P.N.prime a) (z a)
  have hle : T.map (fderiv ℂ (D.logMark K) (z a)).toLinearMap ≤ W :=
    (P.N.chart a).differential_le_of_germ hn ha W h
  have hdim : Module.finrank ℂ W = V.data.g (P.B.Y a) := (V.chart_finrank ht).symm.trans hd
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) (hdim.le.trans (hr.trans_eq (he T).symm)))
  exact ⟨congrArg (fun U : Submodule ℂ (Mat r) => (U : Set (Mat r))) heq,h⟩

theorem logMark_surjective (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) (hr : P.RankBound) (hc : P.Contained) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (P.N.prime a) →
      ∃ v ∈ PrimeChart.zariskiTangent (P.N.prime a) (z a), fderiv ℂ (D.logMark K) (z a) v = D.logMark K w := by
  filter_upwards [P.logMark_image K hs hM hu hy hr hc] with a he
  rw [← he.1] at he
  exact he.2

theorem lie_eq_image (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) (hr : P.RankBound) (hc : P.Contained)
    (hm : ∀ᶠ a in (I : Filter ℕ), D.marking (z a) = 1) :
    ∀ᶠ a in (I : Filter ℕ), lie (V.germGroup (P.B.Y a) D.i (b (z a))) =
      ((PrimeChart.zariskiTangent (P.N.prime a) (z a)).map (derivativeAt D.marking (z a)) : Set (Mat r)) := by
  obtain ⟨K⟩ := exists_groupLog V.weight V.label
  filter_upwards [P.logMark_image K hs hM hu hy hr hc,hm,(P.limit hu hy).eventually (D.logMark_differential_one K)]
    with a h hm hd
  rw [← hd hm,h.1]

end Representative

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
