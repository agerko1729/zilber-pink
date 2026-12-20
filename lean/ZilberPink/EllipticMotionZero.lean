import ZilberPink.MotionSitesTests
import ZilberPink.AdjointMotionEquivalence
import ZilberPink.MotionSpectrumCriterion
import ZilberPink.JointDominanceMinimal

/-!
# The trace test for finite monodromy on any complex punctured line
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal Matrix PathCover DiskFlow LogDegree OrbitDescent.Jet PlaneVariation FilteredLine.LineJet
namespace EllipticMotion
variable {x u : ℂ} {P : Finset ℂ} {σ : ArithmeticAut}

open Equations Equations.Filtered ScottMotion AffineLine
variable {r : ℕ} {V : Variation (model P) r} {w : punctured P}

theorem omits_iff_moving {z : Space P} (D : V.MonodromySplit (smooth P) z) :
    OmitsDisks V w ↔ OmitsDisks D.moving.variation w := by
  let y := defaultMark P
  have hy := defaultMark_algebraic P
  rw [omitsDisks_iff_at w y,omitsDisks_iff_at w y,
    omitsDisks_iff_countable hy,omitsDisks_iff_countable hy,AdjointMotion.countableTraces_iff y D]

theorem of_rank_zero (hr : r = 0) : OmitsDisks V w := by
  subst r
  apply CountableTraces.omitsDisks
  intro B d D hn γ
  refine ⟨{0},countable_singleton _,fun _ _ _ _ _ _ => ?_⟩
  simp [Matrix.trace]

theorem of_period_zero (h : V.data.p (whole (Space P)) = 0) : OmitsDisks V w := by
  let z := ClosedFamily.mark w
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) z
  apply (omits_iff_moving D).mpr
  exact of_rank_zero (D.rank_eq.trans (V.monodromyDimension_zero_of_period_zero (A:=ClosedFamily.plane P) z h))

theorem realization_of_omission (h : OmitsDisks V w) :
    Nonempty (V.MovingLoopRealization (smooth P)) := by
  let y := defaultMark P
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) (ClosedFamily.mark y)
  have hy := defaultMark_algebraic P
  exact TubeModel.realization_of_motion hy D (((omits_iff_moving D).mp (omitsDisks_change h y)).aligns hy)
end EllipticMotion
end
end ZilberPink.Fuchsian
