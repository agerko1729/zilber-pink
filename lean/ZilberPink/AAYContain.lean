import ZilberPink.AAYCompare
import ZilberPink.AAVBranch

/-!
# Propagating containment on an affine prime germ

The logarithm works on one neighborhood for every point
group of the specified Hodge type. This permits analytic
continuation of varying linear equations even when the
groups have unbounded height.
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

variable {D} {w : ℕ → Vec (n+r*r)} (P : D.Representative I u g y z) (T : D.Representative I u g y w)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))

include hu hy in
theorem transfer_subspace {F : Vec ν → Mat r} (hf : AnalyticAt ℂ F (D.graph x)) (W : ℕ → Submodule ℂ (Mat r))
    (h : ∀ᶠ a in (I : Filter ℕ), ∀ᶠ t in 𝓝 (z a), t ∈ PrimeChart.locus (P.N.prime a) → F t ∈ W a) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ t in 𝓝 (w a), t ∈ PrimeChart.locus (T.N.prime a) → F t ∈ W a := by
  choose Q hQ using fun a => (W a).exists_isCompl
  let R := fun a => LinearMap.toContinuousLinearMap ((Q a).projection (W a) (hQ a).symm)
  have hr (a) (B) : R a B = 0 ↔ B ∈ W a := Submodule.projection_apply_eq_zero_iff (hQ a).symm
  have he := P.close_to T hu
  have hm := P.moderate hu hy
  have hpr := P.N.eq_of_residue T.N hu hm P.gap T.gap he
  have ht := P.N.analytic_transfer (f := fun a => R a ∘ F) hu hm P.gap ((negligibleNorm_vec hu).mpr he) (by
    intro v hv
    have ht := tendsto_of_negligible_coords hu (P.limit hu hy) ((negligibleNorm_vec hu).mp hv)
    filter_upwards [ht.eventually hf.eventually_analyticAt] with a ha
    exact ((R a).analyticAt _).comp ha) (by
      filter_upwards [h] with a h
      filter_upwards [h] with t h hv
      exact (hr a _).mpr (h hv))
  filter_upwards [ht,hpr,P.N.system.zero] with a ht hp hh
  rw [← hp]
  filter_upwards [ht] with t ht hv
  exact (hr _ _).mp (ht ((P.N.delta_iff hh _).mpr (fun i hi => hv _ ((P.N.chart a).row_mem hh hi))))

include hs hM hu hy in
theorem detects_germ (K : GroupLog V.weight V.label) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ t in 𝓝 (z a), D.marking t ∈ V.germGroup (P.B.Y a) D.i (b (z a)) ↔
      D.logMark K t ∈ Submodule.span ℂ (lie (V.germGroup (P.B.Y a) D.i (b (z a)))) := by
  have hz := P.limit hu hy
  have ht := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto.comp hz
  have hh := (D.marking_one ▸ D.marking_analytic.continuousAt.tendsto).eventually K.detects
  have hp := D.residue_baseSamples hM hu hy P.close P.gap P.N
  filter_upwards [P.B.immersedPlot hp hu.2 hM,ht.eventually D.eventually_shift,hz.eventually hh.eventually_nhds]
    with a hP hi hh
  obtain ⟨B⟩ := hP
  obtain ⟨v,_,hv,hG,_⟩ := V.germGroup_maximal hs B.toLocalPlot hi.mem
  change V.germGroup (P.B.Y a) D.i (b (z a)) = V.markedGroup D.i v at hG
  rw [hG,show lie (V.markedGroup D.i v) = (V.chartLieSpace hv : Set (Mat r)) from rfl,Submodule.span_eq]
  exact hh.mono fun _ h => h (V.H D.i v) (V.polarized _ _ hv).basis

include hs hM hu hy in
theorem contained_of_eq (h : P.Contained)
    (he : ∀ᶠ a in (I : Filter ℕ), V.germGroup (P.B.Y a) D.i (b (z a)) = V.germGroup (T.B.Y a) D.i (b (w a))) :
    T.Contained := by
  obtain ⟨K⟩ := exists_groupLog V.weight V.label
  let W := fun a => Submodule.span ℂ (lie (V.germGroup (P.B.Y a) D.i (b (z a))))
  have hl := P.transfer_subspace T hu hy (D.logMark_analytic K) W (by
    filter_upwards [h,P.detects_germ hs hM hu hy K] with a h he
    filter_upwards [h,he] with t h he ht
    exact he.mp (h ht))
  filter_upwards [hl,he,T.detects_germ hs hM hu hy K] with a hl he ht
  unfold W at hl
  rw [he] at hl
  filter_upwards [hl,ht] with t hl ht h
  exact ht.mpr (hl h)

end Representative

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
