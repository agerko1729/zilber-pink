import ZilberPink.ModularValuationExamples
import ZilberPink.ModularValuationSystem
import ZilberPink.ArithmeticProjectionStratum
import ZilberPink.PeriodSlicePieces

/-! Stable smooth curves of arbitrary generic orbit dimension giving a full pullback conclusion. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Factors DisjointCusp TriangleCusp ModelObj

theorem exists_smooth_system (k : ℕ) (hk : 3 ≤ k) :
    ∃ (S : ModelObj) (hS : S.M.StableOverAlgebraics) (f : S.X → (power k).X)
      (hf : S.M.RegularInCharts (power k).M f),
      Injective f ∧ (∀ σ x, f (hS.act σ x) = (stable k).act σ (f x)) ∧
      sdim (whole S.X) = 1 ∧
      let V := (joint k).V.pullback hf
      V.data.p (whole S.X) = 1 ∧ V.data.a (whole S.X) = k ∧ V.OrbitSpreadLE univ 1 ∧
      Variation.PullbackZilberPink (A:=S) V := by
  obtain ⟨E,Y,hy,ha,hd,hp,hr,_⟩ := exists_arithmetic_curve k hk
  let T := envelopeModel (stable k) Y
  let V := (joint k).V.pullback T.regular
  have he : (stable k).envelope Y = Y := ((stable k).envelope_eq_iff Y).mpr ha
  have hi : T.regular.imageClosure (whole T.obj.X) = Y := T.toSmoothPiece.image_of_whole.trans he
  have hs : V.OrbitSpreadLE univ 1 := by
    have hh (x : T.obj.X) : T.val x ∈ graph E.pole E.shift :=
      hy (he.le x.property.2)
    exact fun x _ y _ => E.pattern.spread hk (T.val x) (hh x) (T.val y) (hh y)
  refine ⟨T.obj,T.stable,T.val,T.regular,T.val_injective,T.act_val,?_,?_,?_,hs,
    V.pullbackZilberPink_iff.mpr (V.finiteOptima_of_orbitSpread hs)⟩
  · exact T.dimension.trans ((congrArg sdim he).trans hd)
  · rw [(joint k).V.pullback_period T.regular (power k).smooth,hi,hp]
  rw [((joint k).V.pullback_ranks T.regular (power k).smooth _).2,hi,hr]

end
end ZilberPink.Legendre.ModularValuation
