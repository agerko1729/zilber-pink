import ZilberPink.BKUBorderline
import ZilberPink.BKUShortList
import ZilberPink.PairProjectorFinite
import ZilberPink.MatchingLieDominant

/-!
# Two irreducible moving factors suffice on the reciprocal curve and its dominant pullbacks
-/

namespace ZilberPink.Legendre.Reciprocal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

open WeightedVariation IrreducibleFactors PairProjector

theorem moving_orbit {z : Line} (D : system.MonodromySplit (smooth poles) z) :
    D.moving.variation.data.a = system.data.a := by
  have ha : D.moving.variation.data.a (whole (Space poles)) = 2 := (moving_ranks D).2.2.1
  have hj : system.data.a (whole (Space poles)) = 2 := (ranks z).2.2
  have hr : system.LocalHodgeRepresentation D.moving.variation :=
    system.endSubsystem_representation (smooth poles) z D.moving
  funext Y
  have hi := hr.increment (smooth poles) (le_whole Y)
  have hh := hr.orbit_le Y
  omega

variable {A : ModelObj} {f : A.X → Line}
  (hf : A.M.RegularInCharts base.M f) (hd : DenseRange f)

include hd in
theorem short_pull (y : A.X) :
    ∃ K : List (WeightedVariation A.M 0), K.Nodup ∧ K.length ≤ 2 ∧
      (∀ T ∈ K, Factor (B:=A) y T) ∧ (sum K).V.data.a = (system.pullback hf).data.a := by
  let z := f y
  obtain ⟨D⟩ := system.exists_monodromySplit_smooth (smooth poles) z
  obtain ⟨hs,_,_,ht⟩ := moving_ranks D
  let U := D.moving.variation
  have hr : (U.pullback hf).monodromyDimension y = D.s := by
    rw [Variation.monodromyDimension,U.pullback_monodromy_lie_of_dense (B:=base) (A:=A) hf hd y]
    exact D.moving_rank_at (A:=base) z
  have hg := (U.pullback_fullMonodromyLie_iff_of_dense (B:=base) (A:=A) hf hd y).mpr ht
  obtain ⟨K,hk,hn,hT,he⟩ := decompose_nodup (B:=A) (WeightedVariation.pullback hf D.moving.weighted)
    hg hr (show 0 < D.s by omega)
  change 3 * K.length ≤ D.s at hn
  refine ⟨K,hk,by omega,hT,he.trans ?_⟩
  funext Y
  exact (U.pullback_ranks hf base.smooth Y).2.trans ((congrFun (moving_orbit D) _).trans
    (system.pullback_ranks hf base.smooth Y).2.symm)

end
end ZilberPink.Legendre.Reciprocal
