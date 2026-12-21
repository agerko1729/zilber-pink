import ZilberPink.BKUConstantGainSharp
import ZilberPink.BKUHeckeField
import ZilberPink.SpinFullCurve
import ZilberPink.LegendrePair
import ZilberPink.EllipticFactorFiber

/-!
# Freezing a generic elliptic fiber

Each summand has arithmetic specials and generic orbit dimension
one. Their sum has a nonarithmetic special point. At this point
the period defect agrees with the ambient period defect.
-/

namespace ZilberPink.Coordinates.ConstantGain

open Set
noncomputable section

variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (V : WeightedVariation B.M w)

/-- A nonarithmetic special point in the sum with a fixed fiber. -/
structure FrozenExample (x : B.X) : Prop where
  moving_specials : V.V.ArithmeticSpecials
  moving_period : V.V.data.p (whole B.X) = 1
  moving_rank : V.V.data.a (whole B.X) = 1
  fixed_specials : (V.freeze x).V.ArithmeticSpecials
  fixed_period : (V.freeze x).V.data.p (whole B.X) = 0
  fixed_rank : (V.freeze x).V.data.a (whole B.X) = 1
  joint_period : (V.V.frozenPair x).data.p (whole B.X) = 1
  joint_rank : (V.V.frozenPair x).data.a (whole B.X) = 2
  point_rank : (V.V.frozenPair x).pointOrbitRank x = 1
  gain : (V.V.frozenPair x).envelopeGain hb (ZilberPink.point x) = 1
  special : ZilberPink.point x ∈ (V.V.frozenPair x).data.special
  nonarithmetic : ¬ Chow.DefinedOverAlgebraics B.M.chow {x}
  joint_failure : ¬ (V.V.frozenPair x).ArithmeticSpecials
  equal_defect : (V.V.frozenPair x).data.a (ZilberPink.point x) - (V.V.frozenPair x).data.p (ZilberPink.point x) =
    (V.V.frozenPair x).data.a (whole B.X) - (V.V.frozenPair x).data.p (whole B.X)

theorem exists_frozenExample (hd : sdim (whole B.X) ≤ 1) (ha : V.V.data.a (whole B.X) = 1)
    (hp : V.V.data.p (whole B.X) = 1) : ∃ x, FrozenExample hb V x := by
  have hm := V.V.orbitFromMonodromy_of_filling (A:=B) (by omega)
  obtain ⟨x,he,hr,hg,hn⟩ := exists_sharp_freeze hb V hm (by omega)
  let T := V.V.frozenPair x
  have hc : (V.freeze x).V.data.a (whole B.X) = 1 := (freeze_rank V x _).trans (hr.trans ha)
  have h₁ : T.pointOrbitRank x = 1 := (V.V.frozenPair_point x).trans (hr.trans ha)
  have h₂ : T.data.a (whole B.X) = 2 := by
    have ht : T.envelopeGain hb (ZilberPink.point x) = 1 := hg.trans hc
    rw [Variation.envelopeGain,he,T.domain_point,h₁] at ht
    omega
  have h₃ : T.data.p (whole B.X) = 1 := (congrFun (ShortPower.period_frozenPair V x) _).trans hp
  have hs : ZilberPink.point x ∈ T.data.special :=
    (T.special_point_iff_orbit_drop_curve B.smooth hd (by omega) x).mpr (by omega)
  have hna : ¬ Chow.DefinedOverAlgebraics B.M.chow {x} := by
    intro hh
    have ht := (hb.envelope_eq_iff (ZilberPink.point x)).mpr hh
    rw [he] at ht
    rw [ht,T.period_point] at h₃
    omega
  refine ⟨x,V.V.arithmetic_specials_of_domain_le_one hb ha.le,hp,ha,freeze_arithmetic hb V x,
    ShortPower.period_freeze V x _,hc,h₃,h₂,h₁,hg.trans hc,hs,hna,hn,?_⟩
  change T.data.a _ - T.data.p _ = T.data.a _ - T.data.p _
  rw [T.domain_point,T.period_point,h₁,h₂,h₃]
  decide

open Legendre AffineLine

/-- The usual Legendre system on the twice-punctured plane supplies
an explicit moving variation. The frozen fiber is chosen existentially. -/
theorem legendre_frozenExample :
    ∃ (h : Factors.line.M.StableOverAlgebraics) (x : Space twice),
      FrozenExample (B:=Factors.line) h usual.variation.asWeighted x := by
  have h : Factors.line.M.StableOverAlgebraics := by
    apply stable_of_algebraic
    intro z hz
    simp only [twice,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact isAlgebraic_zero
    · exact isAlgebraic_one
  exact ⟨h,exists_frozenExample (B:=Factors.line) h usual.variation.asWeighted (sdim_whole twice).le
    usual_domain usual_period⟩

end
end ZilberPink.Coordinates.ConstantGain
