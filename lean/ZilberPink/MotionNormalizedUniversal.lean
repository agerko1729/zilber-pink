import ZilberPink.MotionNormalizedPullback
import ZilberPink.MotionSitesTests
import ZilberPink.AdjointMotionEquivalence

/-!
# Invariance of the full variation test under complex affine reparametrization
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {Q P : Finset ℂ} {x y : punctured P}
    {V : Variation (model P) r} {A B : ℂ → Mat r}

open Energy.Characters LogDegree

theorem omissionTest_iff_all (P : Finset ℂ) : OmissionTest P ↔
    ∀ (r : ℕ) (V : Variation (model P) r), OmitsDisks V (defaultMark P) := by
  constructor
  · intro h r V
    let x := defaultMark P
    have hx := defaultMark_algebraic P
    obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) (ClosedFamily.mark x)
    exact ((AdjointMotion.countableTraces_iff x D).mpr ((omitsDisks_iff_countable hx).mp
      (h.moving D x))).omitsDisks
  exact fun h => (omissionTest_iff_adjoints P).mpr fun r V _ => h r V

theorem OmissionTest.omits (h : OmissionTest P) (V : Variation (model P) r) (x : punctured P) :
    OmitsDisks V x :=
  omitsDisks_change ((omissionTest_iff_all P).mp h r V) x

namespace AffineSites

variable (e : AffineSites Q P)

include e in
theorem omissionTest (h : OmissionTest Q) : OmissionTest P :=
  (omissionTest_iff_all P).mpr fun _ V =>
    (e.omitsDisks_iff V _ (defaultMark Q)).mp (h.omits _ _)

include e in
theorem omissionTest_iff : OmissionTest Q ↔ OmissionTest P := ⟨e.omissionTest,e.symm.omissionTest⟩

end AffineSites

theorem omissionTest_iff_normalized (P : Finset ℂ) {u v : ℂ} (h : u ≠ v) :
    OmissionTest P ↔ OmissionTest (AffineLine.normalized u v P) :=
  (AffineSites.fromNormalized P h).omissionTest_iff.symm

end
end ZilberPink.ScottMotion
