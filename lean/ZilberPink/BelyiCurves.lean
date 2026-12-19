import ZilberPink.BelyiCriterion
import ZilberPink.AALArithmeticCurve
import ZilberPink.ACLCurve
import ZilberPink.OrbitSpread

/-!
# Arithmetic curves and period rank at most one
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

namespace ThreePointOptima

variable (h : ThreePointOptima) {B : ModelObj} {r : ℕ}

include h in
theorem projection {P : Finset ℂ} (G : B.M.CurveProjection P)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (V : Variation B.M r) : V.FiniteOptima := by
  have hd : sdim (whole B.X) = 1 := by simp only [sdim,← G.smooth.eq_height,Nat.cast_one]
  apply V.finiteOptima_of_whole_curve B.smooth hd.le
  exact finite_on_cover (A := B) (B := base P) G.regular G.onto G.finite G.cover
    (fun W => h.line hp W.V _ isClosed_univ) V

include h in
theorem arithmetic_period_one (hb : B.M.StableOverAlgebraics) (V : Variation B.M r)
    (hp : V.data.p (whole B.X) ≤ 1) : V.FiniteOptima := by
  by_cases hz : V.data.p (whole B.X) = 0
  · apply V.finiteOptima_of_orbitSpread
    intro x _ y _
    have he := V.pointOrbitRank_eq_of_chosen (z := x) le_rfl
      (V.chosenPeriodMap_constant_on le_rfl B.smooth hz (mem_univ x) (mem_univ y))
    omega
  have ht : 0 ≤ V.data.p (whole B.X) := Int.natCast_nonneg _
  have hr : V.data.p (whole B.X) = 1 := by omega
  obtain ⟨A,hA⟩ := hb.exists_surjective_curve B.smooth
  have hn : (V.pullback A.regular).data.p (whole A.C.X) ≠ 0 := by
    rw [V.pullback_period A.regular B.smooth,V.period_surjectiveCurve_full B.smooth A hp]
    exact hz
  exact (V.finiteOptima_iff_nonconstant_one B.smooth hr A.regular hn A.C.smooth).mpr
    (h.projection A.proj hA.proj.punctures _)

include h in
theorem arithmetic_curve (hb : B.M.StableOverAlgebraics) (hd : sdim (whole B.X) ≤ 1)
    (V : Variation B.M r) : V.FiniteOptima :=
  h.arithmetic_period_one hb V ((V.period_le_sdim _).trans hd)

end ThreePointOptima

theorem threePointOptima_iff_arithmetic_curves : ThreePointOptima ↔
    ∀ B : ModelObj, B.M.StableOverAlgebraics → sdim (whole B.X) ≤ 1 →
      ∀ (r : ℕ) (V : Variation B.M r), V.FiniteOptima := by
  refine ⟨fun h _ hb hd _ V => h.arithmetic_curve hb hd V,fun h W => ?_⟩
  have ha : (AffineLine.model {0,1}).StableOverAlgebraics := by
    apply AffineLine.stable_of_algebraic
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact isAlgebraic_zero
    · exact isAlgebraic_one
  exact h (ThreePointOptima.base {0,1}) ha (AffineLine.sdim_whole _).le _ W.V _ isClosed_univ

theorem threePointOptima_iff_arithmetic_period_one : ThreePointOptima ↔
    ∀ B : ModelObj, B.M.StableOverAlgebraics →
      ∀ (r : ℕ) (V : Variation B.M r), V.data.p (whole B.X) ≤ 1 → V.FiniteOptima := by
  refine ⟨fun h _ hb _ V hp => h.arithmetic_period_one hb V hp,fun h => ?_⟩
  exact threePointOptima_iff_arithmetic_curves.mpr fun B hb hd r V =>
    h B hb r V ((V.period_le_sdim _).trans hd)

end
end ZilberPink.Coordinates
