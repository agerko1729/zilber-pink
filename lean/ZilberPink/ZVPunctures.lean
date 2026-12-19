import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic

/-!
# Smooth motions of finitely many labeled points

Each point moves by a translation in its own small
disk. The plane outside the disks stays fixed.
-/

namespace ZilberPink.Energy.Cut

open Set Metric Filter Function
open scoped Topology

noncomputable section

variable {I : Type*} [Fintype I] {q : I → ℂ}

structure MotionBumps (q : I → ℂ) where
  radius : ℝ
  positive : 0 < radius
  apart : ∀ i j, i ≠ j → 2*radius < dist (q i) (q j)

theorem exists_motionBumps (hq : Injective q) : Nonempty (MotionBumps q) := by
  have ha : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), ∀ i j, i ≠ j → 2*r < dist (q i) (q j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have hd := dist_pos.mpr (hq.ne h)
    have ht : ContinuousAt (fun r : ℝ => 2*r) 0 := continuousAt_const.mul continuousAt_id
    filter_upwards [ht.eventually_lt continuousAt_const (show 2*0 < dist (q i) (q j) by simpa using hd)] with r hr _
    exact hr
  obtain ⟨r,hr,h⟩ := (eventually_mem_nhdsWithin.and (ha.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  exact ⟨⟨r,hr,h⟩⟩

namespace MotionBumps

variable (B : MotionBumps q)

def bump (i : I) : ContDiffBump (q i) :=
  ⟨B.radius/2,B.radius,half_pos B.positive,half_lt_self B.positive⟩

def disks : Set ℂ := ⋃ i, closedBall (q i) B.radius

theorem compact_disks : IsCompact B.disks := isCompact_iUnion fun _ => isCompact_closedBall _ _

omit [Fintype I] in
theorem disjoint_disks {i j : I} (h : i ≠ j) : Disjoint (closedBall (q i) B.radius) (closedBall (q j) B.radius) := by
  refine Set.disjoint_left.mpr fun w hw hv => ?_
  have ht := dist_triangle_left (q i) (q j) w
  linarith [mem_closedBall.mp hw,mem_closedBall.mp hv,B.apart i j h]

def motion (t : I → ℂ) (z : ℂ) := z + ∑ i, B.bump i z • (t i - q i)

@[simp] theorem at_center : B.motion q = id := by ext; simp [motion]

theorem outside (t : I → ℂ) {z : ℂ} (hz : z ∉ B.disks) : B.motion t z = z := by
  have he (i : I) : B.bump i z = 0 := (B.bump i).zero_of_le_dist (le_of_not_ge fun h => hz (mem_iUnion.mpr ⟨i,h⟩))
  simp [motion,he]

theorem inside (t : I → ℂ) (i : I) {z : ℂ} (hz : z ∈ closedBall (q i) (B.radius/2)) :
    B.motion t z = z + (t i - q i) := by
  classical
  have ho : B.bump i z = 1 := (B.bump i).one_of_mem_closedBall hz
  have hbig := closedBall_subset_closedBall (half_le_self B.positive.le) hz
  unfold motion
  rw [Finset.sum_eq_single i,ho,one_smul]
  · intro j _ hji
    have hj : z ∉ closedBall (q j) B.radius := Set.disjoint_left.mp (B.disjoint_disks hji.symm) hbig
    rw [(B.bump j).zero_of_le_dist (le_of_not_ge hj),zero_smul]
  · simp

@[simp] theorem moves (t : I → ℂ) (i : I) : B.motion t (q i) = t i := by
  rw [B.inside t i (mem_closedBall_self (half_pos B.positive).le)]
  abel

theorem smooth : ContDiff ℝ 2 (uncurry B.motion) := by
  refine contDiff_snd.add (ContDiff.sum fun i _ => ?_)
  exact ((B.bump i).contDiff.comp contDiff_snd).smul
    (((contDiff_apply ℝ ℂ i).comp contDiff_fst).sub contDiff_const)

theorem smooth_plane (t : I → ℂ) : ContDiff ℝ 1 (B.motion t) :=
  (B.smooth.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)

theorem analytic_parameter (z : ℂ) (t : I → ℂ) : AnalyticAt ℂ (fun p => B.motion p z) t := by
  simp only [motion,Complex.real_smul]
  refine analyticAt_const.add (Finset.univ.analyticAt_fun_sum fun i _ => ?_)
  exact analyticAt_const.mul (((ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).analyticAt t).sub analyticAt_const)

end MotionBumps
end
end ZilberPink.Energy.Cut
