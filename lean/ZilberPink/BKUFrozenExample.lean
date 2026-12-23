import ZilberPink.BKUFrozenCharts
import ZilberPink.BKUFrozenFinite
import ZilberPink.BKUPointObstruction
import ZilberPink.BKUOptimumBands
import ZilberPink.BKUFrozenArithmetic
import ZilberPink.BKURelativeDescent
import ZilberPink.BKUVectorEquivalent
import ZilberPink.PointMotionEscape
import ZilberPink.CurveOptima
import ZilberPink.FrozenPowerPeriod
import ZilberPink.LegendreReciprocalTests

/-!
# A curve where arithmetic competitors miss a strict drop
-/

/-!
## Short tensors and escaping sequences on a curve with finite arithmetic optima
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

open Precision

theorem motionEscapeTest_of_finite {A : Set B.X}
    (hf : (optima V.data.e (B.M.arithmeticInside A)).Finite) : B.MotionEscapeTest V A := by
  obtain ⟨N,hN⟩ := (hf.image B.M.chartCost).bddAbove
  intro Z hz hc
  have ha := hN (mem_image_of_mem _ (hz N))
  have ht := hc N
  omega

/-- In dimension one every proper subvariety is a point. If the
whole base is an eligible competitor, restricting to arithmetic
competitors cannot create an additional optimum. -/
theorem arithmetic_optima_subset_on_curve (hd : sdim (whole B.X) ≤ 1) :
    optima V.data.e (B.M.arithmeticInside univ) ⊆ optima V.data.e univ := by
  letI := B.M.t1
  intro Y hY
  refine ⟨mem_univ _,fun Z _ hlt => hY.2 Z ?_ hlt⟩
  have he : Z = whole B.X := by
    by_contra hn
    obtain ⟨v,rfl⟩ := eq_point_of_lt_curve B.smooth.1 hd hn
    obtain ⟨y,hy⟩ := Y.isIrreducible.1
    have hy' : y = v := hlt.le hy
    exact hlt.not_ge (singleton_subset_iff.mpr (hy' ▸ hy))
  rw [he]
  exact ⟨subset_univ _,B.M.definedOverAlgebraics_univ⟩

/-- The marks are needed only at arithmetic points. A rank loss of
at least two makes each such point optimal among arithmetic competitors. -/
theorem shortPointBits_on_curve (hb : B.M.StableOverAlgebraics) (hd : sdim (whole B.X) ≤ 1)
    (A : Set B.X) (hf : (optima V.data.e (B.M.arithmeticInside A)).Finite) :
    V.ShortPointBits (A ∩ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole B.X)}) := by
  letI := B.M.t1
  let z := Classical.arbitrary B.X
  obtain ⟨d,ht⟩ := V.exists_mark_of_intrinsic_height B.smooth hb z
  obtain ⟨N,hN⟩ := (hf.image (fun Y => (2+B.M.chartCost Y)^d * V.intrinsicHeight Y)).bddAbove
  apply VisiblePointBits.short
  apply LocalVectorBits.visible
  apply MarkedPointBits.localVectors
  refine ⟨z,fun _ => N,subpower_const tendsto_id N,.of_forall fun b x hx => ?_⟩
  intro Z hZ
  have ha := hb.defined_of_chartBounded hZ
  have hp : Z = point x := rfl
  have ho : Z ∈ optima V.data.e (B.M.arithmeticInside A) := by
    refine ⟨⟨singleton_subset_iff.mpr hx.1,ha⟩,fun Y _ hy => ?_⟩
    have he : Y = whole B.X := by
      by_contra hn
      obtain ⟨v,rfl⟩ := eq_point_of_lt_curve B.smooth.1 hd hn
      have he' : x = v := hy.le (mem_singleton x)
      exact hy.ne (hp.trans (congrArg point he'))
    rw [he,hp]
    change V.data.a (point x) - sdim (point x) < V.data.a (whole B.X) - sdim (whole B.X)
    rw [V.domain_point,B.point_dim]
    have hh : V.pointOrbitRank x + 2 ≤ V.data.a (whole B.X) := hx.2
    omega
  obtain ⟨t,hh⟩ := ht Z ha
  exact ⟨t,hh.trans ((hN (mem_image_of_mem _ ho)).trans Nat.lt_two_pow_self.le)⟩

end Variation

end
end ZilberPink.Coordinates

/-! ## The curve example -/

namespace ZilberPink.Legendre.Reciprocal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

/-- Before freezing, the local and arithmetic tests hold. This
direction uses the independent finiteness and arithmeticity of
the simultaneous CM locus for the reciprocal pair. -/
theorem moving_optimum_tests {z : Line} (D : system.MonodromySplit (smooth poles) z) :
    let V := D.moving.variation
    V.OptimumJetPatches (whole Line) ∧ Variation.OptimumBands (B:=base) V univ ∧ base.MotionEscapeTest V univ := by
  intro V
  have hc : V.HasArithmeticCharts (whole Line : Set Line) := by
    intro x _
    obtain ⟨L⟩ := (smooth poles).2.immersedPlot x
    exact ⟨_,L,⟨movingPatch L D⟩⟩
  have h : FiniteWith V.data.e (fun Z => Chow.DefinedOverAlgebraics base.M.chow (Z : Set Line)) univ := by
    have he : inside (univ : Set Line) = univ := eq_univ_of_forall fun _ => subset_univ _
    rw [FiniteWith,he,V.optima_curve_eq_insert_numerical base.smooth (sdim_whole poles).le]
    obtain ⟨hf,hd⟩ := finite_defined V (moving_numerical_iff D)
    refine ⟨hf.insert _,?_⟩
    rintro Y (rfl | hy)
    · exact base.M.definedOverAlgebraics_univ
    · exact hd _ hy
  have hf := (Variation.optima_eq_of_descent base.smooth h.2) ▸ h.1
  exact ⟨hc.optimumJets base.smooth stable h,Variation.optimumBands_of_finite (B:=base) V stable hf,
    Variation.motionEscapeTest_of_finite (B:=base) V hf⟩

/-- Each closed input has finitely many complex optima. The analytic Zilber–Pink conclusion
holds after every regular pullback. The height and escape tests hold,
and arithmetic charts exist. Yet the arithmetic competitors miss a
complex optimum. On constant samples there the interior comparison
fails in every patch. The original moving system has rank six. -/
theorem fixed_factor_obstruction :
    ∃ W : WeightedVariation base.M 0, W.r = 12 ∧ W.V.data.p (whole Line) = 1 ∧
      W.V.data.a (whole Line) = 4 ∧ W.V.FiniteOptima ∧
      Variation.PullbackZilberPink (A:=base) W.V ∧ W.V.HasArithmeticCharts univ ∧
      Variation.OptimumBands (B:=base) W.V univ ∧
      (optima W.V.data.e (base.M.arithmeticInside univ)).Finite ∧
      W.V.ShortPointBits (univ ∩ {x | W.V.pointOrbitRank x + 2 ≤ W.V.data.a (whole Line)}) ∧
      base.MotionEscapeTest W.V univ ∧ ¬ W.V.OptimumJetPatches (whole Line) ∧
      ¬ W.V.RelativeJetPatches (whole Line) ∧
      ¬ W.V.HasDropJetPatches univ ∧
      ∃ x : Line, W.V.pointOrbitRank x = 2 ∧ point x ∈ optima W.V.data.e (inside univ) ∧
        ¬ Chow.DefinedOverAlgebraics base.M.chow {x} ∧
        ∀ d (L : base.M.ImmersedPlot (whole Line) x d) (P : W.V.ArithmeticPatch L)
          (I : Ultrafilter ℕ) (a : ℕ → ℕ) (g : ℝ), 0 ≤ g → Tendsto a (I : Filter ℕ) atTop →
          ¬ P.HasRankJetTest I a g (fun _ => x) (fun _ => ZilberPink.point x) := by
  let z := Classical.arbitrary Line
  obtain ⟨D⟩ := system.exists_monodromySplit_smooth (smooth poles) z
  obtain ⟨hs,hp,ha,hF⟩ := moving_ranks D
  let V := D.moving.variation
  have hd : sdim (whole base.X) = 1 := sdim_whole poles
  have ht : sdim (whole base.X) < V.data.a (whole base.X) := by rw [hd,ha]; decide
  obtain ⟨u,hu⟩ := Variation.FullMonodromyLie.exists_generic_freeze (B:=base) hF
  let W : WeightedVariation base.M 0 := ⟨_,V.frozenPair u,D.moving.weighted.weight⟩
  have h₄ : W.V.data.a (whole Line) = 4 := by
    have h := (hu (whole base.X) base.M.definedOverAlgebraics_univ).2
    change W.V.data.a (whole Line) = V.data.a (whole Line) + V.data.a (whole Line) at h
    rw [ha] at h
    exact h
  have h₂ : W.V.pointOrbitRank u = 2 := by
    change (V.frozenPair u).pointOrbitRank u = 2
    rw [V.frozenPair_point]
    have hr := V.frozenPair_orbit u hF
    change W.V.data.a (whole Line) = V.pointOrbitRank u + V.data.a (whole Line) at hr
    rw [h₄,ha] at hr
    omega
  have he : optima W.V.data.e (base.M.arithmeticInside univ) = optima V.data.e (base.M.arithmeticInside univ) := by
    apply optima_shift (V.data.a (whole Line))
    intro Y hY
    change (V.frozenPair u).data.a Y - sdim Y = V.data.a Y - sdim Y + _
    rw [(hu Y hY.2).2]
    ring
  have hf : (optima W.V.data.e (base.M.arithmeticInside univ)).Finite := by
    rw [he]
    apply Set.Finite.subset _ (Variation.arithmetic_optima_subset_on_curve (B:=base) V hd.le)
    rw [V.optima_curve_eq_insert_numerical base.smooth hd.le]
    exact (finite_defined V (moving_numerical_iff D)).1.insert _
  obtain ⟨Z,hZ,hx,hz⟩ := hF.frozen_optimum ht u
  obtain ⟨v,rfl⟩ := eq_point_of_lt_curve base.smooth.1 hd.le hz
  change u = v at hx
  subst v
  have hn : ¬ Chow.DefinedOverAlgebraics base.M.chow {u} := fun h => hz ((hu (point u) h).1 rfl)
  have hjet : ¬ W.V.OptimumJetPatches (whole Line) := by
    intro hj
    have h : point u ∈ optima W.V.data.e (inside univ) := hZ
    have he' : optima W.V.data.e (inside univ) = optima W.V.data.e (base.M.arithmeticInside univ) :=
      hj.optima_eq_arithmetic base.smooth stable base.M.definedOverAlgebraics_univ hf
    rw [he'] at h
    exact hn h.1.2
  have hrel : ¬ W.V.RelativeJetPatches (whole Line) := fun hj => hjet (hj.optima base.M.definedOverAlgebraics_univ)
  have h₁ := congrFun (ShortPower.period_frozenPair (A:=base) D.moving.weighted u) (whole Line)
  have hall : W.V.FiniteOptima := finiteOptima_frozen_moving D u (fun h => hn ((singleton_defined_iff stable u).mpr h))
  have hc : W.V.HasArithmeticCharts univ := (moving_optimum_tests D).1.charts.frozenPair u
  refine ⟨W,?_,h₁.trans hp,h₄,hall,(Variation.pullbackZilberPink_iff (A:=base) W.V).mpr hall,hc,
    Variation.optimumBands_of_finite (B:=base) W.V stable hf,hf,W.V.shortPointBits_on_curve stable hd.le _ hf,
    W.V.motionEscapeTest_of_finite hf,hjet,hrel,fun hj => hrel (hj.relative (Y:=whole Line)),u,h₂,hZ,hn,?_⟩
  · change D.s + D.s = 12
    omega
  intro d L P I a g hg ht
  exact P.not_rankJetTest_of_optimal_point (B:=base) stable base.M.definedOverAlgebraics_univ hf hZ hn ⟨hg,ht⟩

end
end ZilberPink.Legendre.Reciprocal
