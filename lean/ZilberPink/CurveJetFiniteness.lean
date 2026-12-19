import ZilberPink.CurveJetCost
import ZilberPink.CurveJetDescent
import ZilberPink.ABHBoundary
import ZilberPink.PeriodFactorRealization

/-!
# The remaining height condition on an arithmetic curve

Mean orders exclude an interior accumulation of numerical
points of controlled intrinsic height. The comparison at
the boundary is a separate input only for noncompact bases.
-/

namespace ZilberPink.Coordinates.ModelObj

open Filter Set Topology

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} (hB : B.M.StableOverAlgebraics)
    (hd : sdim (whole B.X) ≤ 1) (hj : V.HasPointJetBounds) (hh : V.NumericalHeightBound)

/-- Boundary comparison is only needed for numerical members. -/
def NumericalBoundaryComparison (B : ModelObj) {r : ℕ} (V : Variation B.M r) : Prop :=
  ∀ (Z : ℕ → Subvariety B.X), (∀ a, Z a ∈ V.data.numerical) →
    (∀ a, Chow.DefinedOverAlgebraics B.M.chow (Z a : Set B.X)) →
    (∀ a, a + 2 ≤ B.M.chartCost (Z a)) →
    ∀ (I : Ultrafilter ℕ), (I : Filter ℕ) ≤ atTop → ∀ (c : ℕ) (b : ℕ → B.X),
      (∀ᶠ a in (I : Filter ℕ),
        B.M.SeparatedTests (Z a) (V.intrinsicScale (Z a)) ((V.intrinsicScale (Z a) : ℝ)^c) (b a)) →
      ∀ x ∉ range B.regular_intoAmbient.onPoints,
        Tendsto (B.regular_intoAmbient.onPoints ∘ B.M.point ∘ b) (I : Filter ℕ) (𝓝 x) →
          V.HasAffineWithinPower I Z

theorem BoundaryComparison.numerical (h : B.BoundaryComparison V univ) : B.NumericalBoundaryComparison V :=
  fun Z _ ha => h Z (fun a => ⟨subset_univ _,ha a⟩)

theorem numericalBoundaryComparison_of_compact (hk : B.M.ClassicallyCompact) : B.NumericalBoundaryComparison V := by
  haveI := B.M.compactSpace_points_iff.mpr hk
  exact (B.boundaryComparison_of_compact V univ isCompact_univ).numerical

theorem numericalBoundaryComparison_of_finite (hf : V.data.numerical.Finite) : B.NumericalBoundaryComparison V := by
  obtain ⟨N,hN⟩ := (hf.image B.M.chartCost).bddAbove
  intro Z hz _ hc
  exact ((Nat.not_succ_le_self N) ((Nat.le_add_right (N+1) 1).trans
    ((hc N).trans (hN (mem_image_of_mem _ (hz N)))))).elim

include hB hd hj hh in
theorem finite_numerical_of_point_jets (hb : B.NumericalBoundaryComparison V) :
    V.data.numerical.Finite := by
  classical
  by_contra hn
  have he (a : ℕ) : ∃ t : B.X, V.pointOrbitRank t + 2 ≤ V.data.a (whole B.X) ∧
      a + 2 ≤ B.M.chartCost (B.M.pointsOf (fun _ => t) 0) := by
    by_contra! ht
    apply hn
    apply (B.M.chartBounded_finite (a+2)).subset
    intro Z hz
    obtain ⟨x,he,hx⟩ := (V.numerical_curve_iff hd (B.smooth.2.analyticCover B.M.classicallyConnected)).mp hz
    have hZ : Z = B.M.pointsOf (fun _ => x) 0 := SetLike.coe_injective he
    exact (B.M.chartCost_le_iff (hj.defined_numerical B.smooth hB hd hz) _).mp
      (hZ.symm ▸ (ht x hx).le)
  choose y hr hc using he
  let Z := B.M.pointsOf y
  change ∀ a, a + 2 ≤ B.M.chartCost (Z a) at hc
  have hz : ∀ a, Z a ∈ V.data.numerical := fun a =>
    (V.numerical_curve_iff hd (B.smooth.2.analyticCover B.M.classicallyConnected)).mpr ⟨y a,rfl,hr a⟩
  have ha := fun a => hj.defined_numerical B.smooth hB hd (hz a)
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let u := V.intrinsicScale ∘ Z
  have hu : Tendsto u (I : Filter ℕ) atTop := V.tendsto_intrinsicScale hi hc
  have ht (a) : Z a ∈ B.M.chartBounded (u a) := (B.M.chartCost_le_iff (ha a) _).mp (V.chartCost_le_intrinsicScale _)
  let f := B.regular_intoAmbient.onPoints
  haveI := B.ambient.M.compactSpace_points_iff.mpr B.ambient_projective.classicallyCompact
  obtain ⟨x,_,hlim⟩ := isCompact_univ.ultrafilter_le_nhds (I.map (f ∘ B.M.point ∘ y)) (by simp)
  by_cases hx : x ∈ range f
  · obtain ⟨t,rfl⟩ := hx
    have hy : Tendsto (B.M.point ∘ y) (I : Filter ℕ) (𝓝 (B.M.point (B.M.value t))) :=
      B.intoAmbient_coordinates.isEmbedding_points.isInducing.tendsto_nhds_iff.mpr hlim
    have h := hj.subpower_chartCost B.smooth hB hd hi hu hy hr (.of_forall ht) (V.eventually_mul_intrinsicHeight hi hc)
    exact V.not_subpower_intrinsicHeight h (hh.subpower hu hz ha h)
  obtain ⟨c,hs⟩ := hB.exists_separated_tests
  have hy : ∀ᶠ a in (I : Filter ℕ), B.M.SeparatedTests (Z a) (u a) ((u a:ℝ)^c) (y a) := by
    filter_upwards [hu.eventually hs] with a hs
    obtain ⟨t,ht⟩ := hs _ (ht a)
    exact (show t = y a from ht.1) ▸ ht
  exact hh.not_affine_growth B.smooth hB hd hz ha (hb Z hz ha hc I hi c y hy x hx hlim)

include hB hd hj hh in
theorem finiteOptima_of_point_jets (hb : B.NumericalBoundaryComparison V) :
    V.FiniteOptima := by
  apply V.finiteOptima_of_whole_curve B.smooth hd
  have he : inside (univ : Set B.X) = univ := eq_univ_of_forall fun _ => subset_univ _
  rw [he,V.optima_curve_eq_insert_numerical B.smooth hd]
  exact (finite_numerical_of_point_jets hB hd hj hh hb).insert _

include hB hd hj hh in
theorem finiteOptima_compact_curve_of_point_jets (hk : B.M.ClassicallyCompact) : V.FiniteOptima :=
  finiteOptima_of_point_jets hB hd hj hh (numericalBoundaryComparison_of_compact hk)

end ZilberPink.Coordinates.ModelObj
