import ZilberPink.ABHGrowth
import ZilberPink.ABHOptima
import ZilberPink.AAQBase
import ZilberPink.AAWParameter
import ZilberPink.GOCoordinates

/-!
# A comparison input at the projective boundary

Separated samples always have a limit in the ambient projective
space along an ultrafilter. At a limit outside the base, a
separate precision estimate is required. It may use a new
sequence of charts and samples at a polynomially bounded scale.
-/

namespace ZilberPink.Coordinates.ModelObj

open Filter Set Topology

variable (B : ModelObj) {r : ℕ} (V : Variation B.M r) (A : Set B.X)

/-- A sufficient boundary condition, independent of optimality.
The conclusion requires a marked affine comparison, including
reference heights in its actual marking. -/
def BoundaryComparison : Prop :=
  ∀ (Z : ℕ → Subvariety B.X), (∀ a, Z a ∈ B.M.arithmeticInside A) →
    (∀ a, a + 2 ≤ B.M.chartCost (Z a)) →
    ∀ (I : Ultrafilter ℕ), (I : Filter ℕ) ≤ atTop → ∀ (c : ℕ) (b : ℕ → B.X),
      (∀ᶠ a in (I : Filter ℕ),
        B.M.SeparatedTests (Z a) (V.intrinsicScale (Z a)) ((V.intrinsicScale (Z a) : ℝ)^c) (b a)) →
      ∀ x ∉ range B.regular_intoAmbient.onPoints,
        Tendsto (B.regular_intoAmbient.onPoints ∘ B.M.point ∘ b) (I : Filter ℕ) (𝓝 x) →
          V.HasAffineWithinPower I Z

theorem boundaryComparison_of_compact (hk : IsCompact (B.M.value ⁻¹' A)) : B.BoundaryComparison V A := by
  intro Z hz _ I _ c b hb x hx ht
  apply False.elim
  apply hx
  have he : ∀ᶠ a in (I : Filter ℕ), (B.regular_intoAmbient.onPoints ∘ B.M.point ∘ b) a ∈
      B.regular_intoAmbient.onPoints '' (B.M.value ⁻¹' A) :=
    hb.mono fun a ha => ⟨B.M.point (b a),(hz a).1 ha.1,rfl⟩
  exact image_subset_range _ _ ((hk.image B.regular_intoAmbient.onPoints.continuous).isClosed.mem_of_tendsto ht he)

variable {B V A} (h : B.BoundaryComparison V A)
include h

theorem BoundaryComparison.mono {D : Set B.X} (hd : D ⊆ A) : B.BoundaryComparison V D :=
  fun Z hz => h Z fun a => ⟨(hz a).1.trans hd,(hz a).2⟩

theorem BoundaryComparison.finite_descent (hB : B.M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics B.M.chow A) (hp : V.HasDisplacedPatches A) (hh : V.HasIntrinsicEstimate A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  apply (hp.arithmetic_finite_iff B.smooth hB hA).mp
  apply V.arithmetic_finite_of_affine_growth hB hA hh
  intro Z hz hc
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let u := V.intrinsicScale ∘ Z
  have hu : Tendsto u (I : Filter ℕ) atTop := V.tendsto_intrinsicScale hi hc
  obtain ⟨c,hs⟩ := hB.exists_base_samples
  obtain ⟨b,hb,hs⟩ := hs I u Z hu (.of_forall fun a =>
    (B.M.chartCost_le_iff (hz a).1.2 _).mp (V.chartCost_le_intrinsicScale _))
  let f := B.regular_intoAmbient.onPoints
  haveI := B.ambient.M.compactSpace_points_iff.mpr B.ambient_projective.classicallyCompact
  obtain ⟨x,_,ht⟩ := isCompact_univ.ultrafilter_le_nhds (I.map (f ∘ B.M.point ∘ b)) (by simp)
  refine ⟨I,hi,?_⟩
  by_cases hx : x ∈ range f
  · obtain ⟨y,rfl⟩ := hx
    have ht' : Tendsto (B.M.point ∘ b) (I : Filter ℕ) (𝓝 y) :=
      B.intoAmbient_coordinates.isEmbedding_points.isInducing.tendsto_nhds_iff.mpr ht
    have ha : IsClosed A := B.M.isClosed_of_described
      (Chow.described_of_definedOverAlgebraics (B.M.coordinates_pos (b 0)) hA)
    have hy : B.M.value y ∈ A := (ha.preimage B.M.continuous_value).mem_of_tendsto ht'
      (hb.mono fun a ha => (hz a).1.1 ha.1)
    apply hp.affineWithinPower B.smooth hB hi hc hy (c := c) ht'
    intro j hj
    have hj' : B.M.Near (B.M.value y) (fun x => B.M.rep x j ≠ 0) :=
      ⟨j,hj,univ,univ_mem,fun _ h _ => h⟩
    exact hs j (hj'.eventually_of_tendsto ht')
  exact h Z (fun a => (hz a).1) hc I hi c b hb x hx ht

end ZilberPink.Coordinates.ModelObj
