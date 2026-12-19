import ZilberPink.YDArclength
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Disks avoiding the deleted set

Along a curve away from a nonempty closed subset of the plane,
choose a fixed fraction of the distance to that set as the radius.
This converts the reciprocal-distance length into a disk count.
-/

namespace ZilberPink.Energy

open MeasureTheory Metric Filter Set

noncomputable section

namespace Disk

def avoiding (F : Set ℂ) (δ : ℝ) (z : ℂ) : Disk where
  center := z
  radius := if 0 < δ * infDist z F then δ * infDist z F else 1
  pos := by split_ifs with h <;> positivity

theorem avoiding_radius {F : Set ℂ} {δ : ℝ} {z : ℂ}
    (hδ : 0 < δ) (hz : 0 < infDist z F) : (avoiding F δ z).radius = δ * infDist z F :=
  if_pos (mul_pos hδ hz)

theorem avoiding_region {F : Set ℂ} {δ : ℝ} {z : ℂ}
    (hδ : δ ∈ Ioo 0 1) (hz : 0 < infDist z F) : (avoiding F δ z).region ⊆ Fᶜ := by
  intro w hw he
  have hd : dist w z ≤ (avoiding F δ z).radius := hw
  rw [avoiding_radius hδ.1 hz,dist_comm] at hd
  exact ((infDist_le_dist_of_mem he).trans hd).not_gt (mul_lt_of_lt_one_left hz hδ.2)

end Disk

namespace PathDisks

variable {s t : ℝ} {γ : ℝ → ℂ} {speed : ℝ → ℝ} {δ : ℝ} {F : Set ℂ}

theorem exists_avoiding (hst : s ≤ t) (hc : ContinuousOn γ (Icc s t))
    (hf : IsClosed F) (hn : F.Nonempty) (he : MapsTo γ (Icc s t) Fᶜ) (hδ : δ ∈ Ioo 0 1)
    (hi : IntervalIntegrable speed volume s t) (hp : ∀ x ∈ Icc s t, 0 ≤ speed x)
    (hb : ∀ u v, s ≤ u → u ≤ v → v ≤ t → dist (γ v) (γ u) ≤ ∫ x in u..v, speed x) :
    ∃ A : PathDisks s t, A.D = (Disk.avoiding F δ ∘ γ) ∧ A.speed = speed ∧
      (∀ x ∈ Icc s t, (A.D x).region ⊆ Fᶜ) ∧
      A.cost t = δ⁻¹ * ∫ x in s..t, speed x / infDist (γ x) F := by
  let D := Disk.avoiding F δ ∘ γ
  have hpos (x : ℝ) (hx : x ∈ Icc s t) : 0 < infDist (γ x) F :=
    (hf.notMem_iff_infDist_pos hn).mp (he hx)
  have hr (x : ℝ) (hx : x ∈ Icc s t) : (D x).radius = δ * infDist (γ x) F :=
    Disk.avoiding_radius hδ.1 (hpos x hx)
  have hcont : ContinuousOn (fun x => (D x).radius) (Icc s t) :=
    (continuousOn_const.mul ((lipschitz_infDist_pt F).continuous.comp_continuousOn hc)).congr hr
  have hdist (u v : ℝ) (hu : s ≤ u) (h : u ≤ v) (hv : v ≤ t) :
      |(D v).radius - (D u).radius| ≤ ∫ x in u..v, speed x := by
    rw [hr _ ⟨hu.trans h,hv⟩,hr _ ⟨hu,h.trans hv⟩,← mul_sub,abs_mul,abs_of_pos hδ.1]
    have he' := (lipschitz_infDist_pt F).dist_le_mul (γ v) (γ u)
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at he'
    exact (mul_le_of_le_one_left (abs_nonneg _) hδ.2.le).trans (he'.trans (hb _ _ hu h hv))
  let A : PathDisks s t := ⟨hst,D,speed,hi,hp,hcont,hb,hdist⟩
  refine ⟨A,rfl,rfl,fun x hx => Disk.avoiding_region hδ (hpos x hx),?_⟩
  rw [cost,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hst]
  intro x hx
  change speed x / (D x).radius = _
  rw [hr x hx]
  ring

theorem exists_avoiding_smooth (hst : s ≤ t) (hc : ∀ x ∈ Icc s t, ContDiffAt ℝ 1 γ x)
    (hf : IsClosed F) (hn : F.Nonempty) (he : MapsTo γ (Icc s t) Fᶜ) (hδ : δ ∈ Ioo 0 1) :
    ∃ A : PathDisks s t, A.D = (Disk.avoiding F δ ∘ γ) ∧ A.speed = (fun x => ‖deriv γ x‖) ∧
      (∀ x ∈ Icc s t, (A.D x).region ⊆ Fᶜ) ∧
      A.cost t = δ⁻¹ * ∫ x in s..t, ‖deriv γ x‖ / infDist (γ x) F := by
  have hg : ContinuousOn γ (Icc s t) := fun x hx => (hc x hx).continuousAt.continuousWithinAt
  have hder : ContinuousOn (fun x => ‖deriv γ x‖) (Icc s t) :=
    fun x hx => (((hc x hx).derivWithin (m := 0) (by norm_num)).continuousAt).norm.continuousWithinAt
  refine exists_avoiding hst hg hf hn he hδ (hder.intervalIntegrable_of_Icc hst)
    (fun _ _ => norm_nonneg _) ?_
  intro u v hu hv ht
  have hs : Icc u v ⊆ Icc s t := Icc_subset_Icc hu ht
  rw [dist_eq_norm]
  exact norm_sub_le_integral_of_norm_deriv_le_of_le hv (hg.mono hs)
    (fun x hx => ((hc x (hs (Ioo_subset_Icc_self hx))).differentiableAt (by norm_num)).differentiableWithinAt)
    (Eventually.of_forall fun _ _ => le_rfl) ((hder.mono hs).intervalIntegrable_of_Icc hv)

end PathDisks
end
end ZilberPink.Energy
