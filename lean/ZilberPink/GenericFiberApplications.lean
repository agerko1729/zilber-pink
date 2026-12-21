import ZilberPink.BKUBalancePeriod
import ZilberPink.BKUConstantGainBound
import ZilberPink.BKUFrozenRank
import ZilberPink.EAClasses
import ZilberPink.EllipticFactorFull
import ZilberPink.EllipticFactorLine
import ZilberPink.EllipticPowerTest
import ZilberPink.GenericFiberComparison
import ZilberPink.PullbackZilberPink
import ZilberPink.SpinFullCurve

/-!
# Applications of comparison at one generic fiber
-/

/-!
## Orbit loss and fixed factors under comparison
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace WeightedVariation
variable {A B : ModelObj} {w : ℤ} {V : WeightedVariation A.M w} {W : WeightedVariation B.M w}

/-- The penalty for a fixed part is its contribution to the orbit
dimension. The Legendre slice realizes a penalty of one. -/
theorem PlotMatch.gain_le (h : V.PlotMatch W) (ha : A.M.StableOverAlgebraics)
    (hb : B.M.StableOverAlgebraics) (hw : W.V.ArithmeticSpecials) (Y : Subvariety A.X) :
    V.V.envelopeGain ha Y ≤ V.V.data.a (whole A.X) - V.V.restrictedMonodromyRank (whole A.X) := by
  obtain ⟨x,_,hx⟩ := (V.V.envelopeGain_minimum ha Y).1
  obtain ⟨y,Z,hz,hd,hr⟩ := h.exists_dominant x
  have hu := V.V.gain_le_of_correspondence W.V (W.weight.trans V.weight.symm) ha hb hz hd hr
  have hh : W.V.envelopeGain hb (point y) = 0 := by
    unfold Variation.envelopeGain
    rw [hw.domain_envelope,sub_self]
  rw [hh,zero_add] at hu
  exact hx.symm.trans_le hu

/-- With one fixed orbit dimension, special subvarieties can fail
to descend. Optima on arithmetic input sets still descend. -/
theorem MatchedSource.optima_eq_arithmetic (h : V.MatchedSource) (ha : A.M.StableOverAlgebraics)
    (hr : V.V.data.a (whole A.X) - V.V.restrictedMonodromyRank (whole A.X) ≤ 1)
    {Y : Set A.X} (hY : Chow.DefinedOverAlgebraics A.M.chow Y) :
    optima V.V.data.e (inside Y) = optima V.V.data.e (A.M.arithmeticInside Y) := by
  obtain ⟨B,hb,W,hW,e⟩ := h
  exact ConstantGain.optima_of_gain_le_one ha V.V (fun Z => (e.gain_le ha hb hW.arithmetic Z).trans hr) hY

end WeightedVariation
namespace PairProjector
open Classical WeightedVariation

variable {A : ModelObj} {w : ℤ} (L K : List (WeightedVariation A.M w)) (hK : K ⊆ L)
    (hm : ∀ U ∈ K, MatchedSource (A:=A) U) (Y : Subvariety A.X)

include hK hm in
/-- On a complex base the bound follows from the arithmetic point
estimate if the contribution from the other factors fits in the
generic period fiber of the retained system. -/
theorem bound_of_matched_gap (he : ArithmeticEstimate)
    (hr : (sum L).V.data.a Y - (sum K).V.data.a Y ≤ sdim Y - (sum K).V.data.p Y) :
    Bound (B:=A) L Y (PointExcess.drops False (sum L).V Y 1) := by
  have h : (sum L).V.LocalHodgeRepresentation (sum K).V :=
    representation_sum K fun _ hu => (quotient_of_mem (hK hu)).representation
  exact bound_of_source_gap L h Y ((MatchedSource.list K hm).finiteOptima he _ Y.isClosed) hr

include hK hm in
/-- On a stable base, no arithmetic point estimate is needed to
exclude residual losses in this range. -/
theorem residual_empty_of_matched_gap (ha : A.M.StableOverAlgebraics)
    (hV : ∀ U ∈ K, U.V.OrbitFromMonodromy)
    (hr : (sum L).V.data.a Y - (sum K).V.data.a Y ≤
      max 1 (sdim (ha.envelope Y) - (sum K).V.data.p (ha.envelope Y))) :
    (sum L).V.residualDrops ha Y = ∅ := by
  have h : (sum L).V.LocalHodgeRepresentation (sum K).V :=
    representation_sum K fun _ hu => (quotient_of_mem (hK hu)).representation
  exact h.residual_empty_of_period_gap ha ((MatchedSource.list K hm).arithmetic ha
    (sum_orbitFromMonodromy K hV)) hr

end PairProjector

end
end ZilberPink.Coordinates

/-!
## One elliptic decomposition at a generic fiber
-/

namespace ZilberPink.Legendre.Factors

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts ModelObj
variable {A : ModelObj} {V : WeightedVariation A.M 1} {x : A.X} {d : ℕ} {u : Fin d → ℂ}

/-- Only one fiber is tested. Compression uses one Legendre
coordinate per nonquadratic rational projective class. -/
theorem Decomposition.plots_at_generic (P : Decomposition V.V.label (V.V.H x x) u)
    (hm : V.V.pointOrbitRank x = V.V.data.a (whole A.X)) :
    V.PlotMatch (origin.joint line standard (V.V.data.a (whole A.X)).toNat) := by
  rw [←hm,P.pointOrbitRank V.weight,Int.toNat_natCast]
  obtain ⟨v,⟨Q⟩⟩ := P.exists_compression
  obtain ⟨y,hy⟩ := Q.exists_orbitMatch (V:=V)
  exact hy.plots hm (by rw [standard_power_domain,standard_power_period])

/-- The base can have arbitrary complex parameters. No finite-orbit
or projector estimate is used in orbit dimension at most two. -/
theorem Decomposition.pullbackZilberPink_at_generic (P : Decomposition V.V.label (V.V.H x x) u)
    (hm : V.V.pointOrbitRank x = V.V.data.a (whole A.X)) (hd : V.V.data.a (whole A.X) ≤ 2) :
    V.V.PullbackZilberPink (A:=A) := by
  let n := (V.V.data.a (whole A.X)).toNat
  have hn : (origin.joint line standard n).V.data.a (whole (origin.power line n).X) ≤ 2 := by
    rw [standard_power_domain]
    unfold n
    omega
  have hf := (standardParameters.power origin line n).finiteOptima_of_domain_le_two
    (external_regular origin line n (fun _ => line.M.regular_id)) hn
  exact V.V.pullbackZilberPink_iff.mpr
    (V.finiteOptima_of_matches (origin.joint line standard n) hf (P.plots_at_generic hm).points)

/-- Comparing endomorphism Hodge structures removes the restriction on
the weight of the original system. A single Legendre power of dimension
at most two supplies unconditional finiteness for every regular pullback. -/
theorem pullbackZilberPink_of_generic_end_match {r : ℕ} (U : Variation A.M r) (n : ℕ) (hn : n ≤ 2)
    (x : A.X) (y : (origin.power line n).X) (hm : U.pointOrbitRank x = U.data.a (whole A.X))
    (h : WeightedVariation.OrbitMatch (A:=A) (B:=origin.power line n) (w:=0)
      ⟨_,U.endomorphisms,rfl⟩ ⟨_,(origin.joint line standard n).V.endomorphisms,rfl⟩ x y) :
    U.PullbackZilberPink (A:=A) := by
  let T := (origin.joint line standard n).V
  let B := origin.power line n
  have hg : U.endomorphisms.pointOrbitRank x = U.endomorphisms.data.a (whole A.X) := by
    rw [U.endomorphisms_pointOrbitRank,U.endomorphisms_orbit,hm]
  have hd : T.data.a (whole B.X) ≤ 2 := (standard_power_domain origin n).trans_le (by omega)
  have hp : T.endomorphisms.data.a (whole B.X) ≤ T.endomorphisms.data.p (whole B.X) := by
    rw [T.endomorphisms_orbit,T.endomorphisms_period]
    exact (standard_power_domain origin n).trans_le (standard_power_period origin n).ge
  have hf : T.FiniteOptima := (standardParameters.power origin line n).finiteOptima_of_domain_le_two
    (external_regular origin line n (fun _ => line.M.regular_id)) hd
  exact U.pullbackZilberPink_iff.mpr (U.endomorphisms_finiteOptima.mp
    (h.finiteOptima hg hp (T.endomorphisms_finiteOptima.mpr hf)))

end
end ZilberPink.Legendre.Factors

/-!
## Failure of arithmetic descent on a slice of a Legendre square

Freeze one coordinate at a very general point. The two fibers
coincide there, so the orbit dimension drops by one. The arithmetic
envelope of the point is the whole line.
-/

namespace ZilberPink.Legendre.Factors

open Coordinates Set
noncomputable section

/-- Both bases are stable over the algebraic numbers. Restricting a
filling variation to a complex slice loses arithmetic descent.
The point gain equals the missing monodromy rank. -/
theorem fixed_slice_obstruction :
    let W : Variation (line.product line).M 4 := standard.V.productSum standard.V rfl
    W.data.a (whole (line.product line).X) = 2 ∧ W.data.p (whole (line.product line).X) = 2 ∧
      W.ArithmeticSpecials ∧ ∃ u : line.X,
        let V : Variation line.M 4 := W.pullback (line.M.regular_id.segreMk (line.M.regular_const line.M u))
        V.data.a (whole line.X) = 2 ∧ V.data.p (whole line.X) = 1 ∧ V.monodromyOrbitRank u = 1 ∧
          V.pointOrbitRank u = 1 ∧ point u ∈ V.data.special ∧ stable_line.envelope (point u) = whole line.X ∧
            V.envelopeGain stable_line (point u) = 1 ∧ ¬ V.ArithmeticSpecials := by
  intro W
  let S : Variation line.M 2 := standard.V
  let B := line.product line
  have hb : B.M.StableOverAlgebraics := line.M.stableOverAlgebraics_segre line.M stable_line stable_line
  have ha : S.data.a (whole line.X) = 1 := usual_domain
  have hp : S.data.p (whole line.X) = 1 := usual_period
  have hf : S.OrbitFromMonodromy := S.orbitFromMonodromy_of_filling (ha.trans_le hp.ge)
  have hw : W.data.a (whole B.X) = 2 := by
    have h := S.productSum_domain_right S rfl hf (whole line.X)
    rw [line.M.productVariety_whole line.M,ha] at h
    exact h
  have ht : W.data.p (whole B.X) = 2 := by
    have h := S.productSum_period S rfl
    rw [hp] at h
    exact h
  have har := W.arithmetic_specials_of_filling (B:=B) hb (hw.trans_le ht.ge)
  let Q := {Y : Subvariety line.X | Chow.DefinedOverAlgebraics line.M.chow (Y : Set line.X)}
  have hc : Q.Countable := line.countable_arithmetic_inputs
  obtain ⟨u,hu,hmax,_⟩ := S.exists_simultaneous_max (fun _ : Unit => S)
    (A:=Q \ {whole line.X}) (hc.mono diff_subset) (fun h => h.2 rfl)
  have he : stable_line.envelope (point u) = whole line.X := by
    by_contra h
    exact hu (mem_iUnion₂.mpr ⟨_,⟨stable_line.envelope_defined _,h⟩,stable_line.le_envelope (point u) rfl⟩)
  let g := line.M.regular_id.segreMk (line.M.regular_const line.M u)
  let V : Variation line.M 4 := W.pullback g
  have hd : V.data.a (whole line.X) = 2 := by
    have h := S.frozen_sum_rank S rfl hf u
    rw [hmax,ha] at h
    exact h
  have hr : V.pointOrbitRank u = 1 := (S.frozenPair_point u).trans (hmax.trans ha)
  have hk : V.envelopeGain stable_line (point u) = 1 := by
    rw [Variation.envelopeGain,he,hd,Variation.domain_point,hr]
    decide
  have hn : ¬ V.ArithmeticSpecials := by
    intro h
    rw [Variation.envelopeGain,h.domain_envelope stable_line,sub_self] at hk
    exact zero_ne_one hk
  have hm : V.monodromyOrbitRank u ≠ V.data.a (whole line.X) := fun h =>
    hn (V.arithmetic_specials_of_complex_pullback (B:=B) W rfl stable_line hb g ⟨u,h⟩ har (.refl _))
  have hrep : V.LocalHodgeRepresentation S :=
    ((S.pullback (line.M.regular_const line.M u)).directSum_quotient_right S rfl).representation
  have h₁ := hrep.period_le line.smooth (whole line.X)
  have h₂ := V.period_le_monodromyOrbitRank u
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth line.smooth u
  have h₃ := (D.orbitRank_at u).trans_le ((V.endSubsystem_representation line.smooth u D.moving).orbit_le (whole line.X))
  have hp' : V.data.p (whole line.X) = 1 := by omega
  have hm' : V.monodromyOrbitRank u = 1 := by omega
  have hs : point u ∈ V.data.special :=
    (V.special_point_iff_orbit_drop_curve line.smooth (AffineLine.sdim_whole _).le (by omega) u).mpr (by omega)
  exact ⟨hw,ht,har,u,hd,hp',hm',hr,hs,he,hk,hn⟩

end
end ZilberPink.Legendre.Factors
