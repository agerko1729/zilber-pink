import ZilberPink.BelyiExceptions
import ZilberPink.PeriodMovingCover
import ZilberPink.PeriodOrderMoving

/-!
# Three-point finiteness via frozen samples of moving systems
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

open ThreePointOptima
local notation "L" => base {0,1}

/-- For each moving system test the sum with the constant systems
obtained from any finite list of its fibers. -/
def ThreePointSamples : Prop :=
  ∀ (W : WeightedVariation (L).M 0) (z : (L).X),
    W.V.FullMonodromyLie (L).smooth z → (∀ x, W.V.monodromyDimension x = W.r) →
    4 ≤ W.r → W.V.data.p (whole (L).X) = 1 → 2 ≤ W.V.data.a (whole (L).X) →
      ∀ U : List (L).X, (W.withFrozen U).V.exceptionalPoints.Finite

theorem threePointOptima_iff_samples : ThreePointOptima ↔ ThreePointSamples := by
  have hd : sdim (whole (L).X) ≤ 1 := (AffineLine.sdim_whole _).le
  have he : inside (univ : Set (L).X) = univ := eq_univ_of_forall (fun _ => subset_univ _)
  constructor
  · intro h W _ _ _ _ _ _ U
    exact ((W.withFrozen U).V.exceptionalPoints_iff_optima_curve (L).smooth hd).mpr (he ▸ h _)
  intro h
  apply threePointOptima_iff_exceptions.mpr
  intro W _ hp _ _
  obtain ⟨z⟩ := (inferInstance : Nonempty (L).X)
  obtain ⟨D⟩ := W.V.exists_monodromySplit_smooth (L).smooth z
  have hf : W.V.FiniteOptima := by
    by_cases ha : D.moving.variation.data.a (whole (L).X) ≤ 1
    · exact W.V.finiteOptima_of_orbitSpread (D.spread ha)
    have hr : 4 ≤ D.s := by
      by_contra! hn
      exact ha (D.moving.variation.domain_le_one_low_rank (by omega) _)
    apply D.finite_of_samples
    intro U _
    have ht := h D.moving.weighted z D.fullLie (Variation.MonodromySplit.moving_rank_at (A := L) D)
      hr ((congrFun D.moving_period _).trans hp) (show 2 ≤ D.moving.variation.data.a (whole (L).X) by omega) U
    let V := (D.moving.weighted.withFrozen U).V
    apply V.finiteOptima_of_whole_curve (L).smooth hd
    rw [he]
    exact (V.exceptionalPoints_iff_optima_curve (L).smooth hd).mp ht
  exact (W.V.exceptionalPoints_iff_optima_curve (L).smooth hd).mpr (he ▸ hf _ isClosed_univ)

end
end ZilberPink.Coordinates
