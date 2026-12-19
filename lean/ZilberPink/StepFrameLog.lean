import ZilberPink.StepFrameWeight
import ZilberPink.MixedCuspSystem
import ZilberPink.FaceGrowthFunctor

/-!
# Each logarithm lowers the weights on its faces and preserves the other filtrations
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open Tower
variable {k : ℕ} {N : Fin k → Mat r} (D : FaceSystem N) (hn : Logs N)

theorem face_one (t : Fin k) : face N {t} = N t := by
  simp [face,generator,index,faceIndex,ite_smul]

include hn in
theorem shift (t : Fin k) (I : Index k) (j : ℤ) :
    MapsTo (N t).mulVec ((D.chains I).level j)
      ((D.chains I).level (j - if t ∈ I then 2 else 0)) := by
  by_cases ht : t ∈ I
  · have h := (D.morphism (Finset.singleton_subset_iff.mpr ht)).weight j
    rw [D.level,face_one] at h
    rw [if_pos ht,sub_eq_add_neg]
    exact h
  rw [if_neg ht,sub_zero]
  have hc : Commute (N t) (face N I) :=
    Commute.sum_right _ _ _ fun i _ => (hn.commute t i).smul_right _
  refine (D.chains I).preserves_level (D.chains I) (N t).mulVecLin (c := 1) one_ne_zero ?_ j
  intro u
  simp only [one_smul,mulVecLin_apply,mulVec_mulVec,hc.eq]
end
end ZilberPink.Coordinates.JointCusp.StepFrame
