import ZilberPink.DirichletDistanceRegular
import ZilberPink.DirichletDistanceDisk

/-!
# Local exterior disks for a regular boundary
-/

namespace ZilberPink.Energy.Dirichlet.RegularBoundary

open Metric Set Filter TraceDistance
open scoped Topology
noncomputable section

variable {f : ℂ → ℝ} {z : ℂ}

private def normal (A : ℂ →L[ℝ] ℝ) := (⟨A 1,A Complex.I⟩ : ℂ)

private theorem dot_normal (A : ℂ →L[ℝ] ℝ) (v : ℂ) :
    A v = (normal A).re * v.re + (normal A).im * v.im := by
  have he : v = v.re • (1:ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  nth_rw 1 [he]
  simp only [map_add,map_smul,normal,smul_eq_mul]
  ring

private theorem continuous_normal : Continuous normal := by
  have he : normal = fun A => A 1 • (1:ℂ) + A Complex.I • Complex.I := by
    funext A
    apply Complex.ext <;> simp [normal]
  rw [he]
  fun_prop

private theorem radial (A : ℂ →L[ℝ] ℝ) (t : ℝ) (y w : ℂ) :
    radiusSq (y - t • normal A) w - radiusSq (y - t • normal A) y =
      radiusSq y w + 2*t * A (w-y) := by
  rw [dot_normal]
  simp only [radiusSq,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

private theorem taylor (hf : ContDiffAt ℝ 2 f z) : ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    ∀ y ∈ ball z r, ∀ w ∈ ball z r, ‖f w - f y - fderiv ℝ f y (w-y)‖ ≤ C * radiusSq y w := by
  obtain ⟨K,T,hT,hK⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hT (hf.eventually (by simp)))
  refine ⟨r,K,hr,K.coe_nonneg,fun y hy w hw => ?_⟩
  let S := ball z r ∩ closedBall y (dist w y)
  have hy' : y ∈ S := ⟨hy,mem_closedBall_self dist_nonneg⟩
  have hw' : w ∈ S := ⟨hw,mem_closedBall.mpr le_rfl⟩
  have hd (x : ℂ) (hx : x ∈ S) : DifferentiableAt ℝ f x := (show ContDiffAt ℝ 2 f x from (hs hx.1).2).differentiableAt (by norm_num)
  have hh (x : ℂ) (hx : x ∈ S) : ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * dist w y := by
    rw [← dist_eq_norm]
    exact (hK.dist_le_mul _ (hs hx.1).1 _ (hs hy).1).trans (mul_le_mul_of_nonneg_left hx.2 K.coe_nonneg)
  have hc : Convex ℝ S := (convex_ball _ _).inter (convex_closedBall _ _)
  have he := hc.norm_image_sub_le_of_norm_fderiv_le' hd hh hy' hw'
  rwa [← dist_eq_norm w y,mul_assoc,← pow_two,← radiusSq_eq] at he

theorem local_support {S : Set ℂ} (hs : IsClosed S) (h : RegularBoundary S) (hz : z ∈ frontier S) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ y in 𝓝 z, y ∈ frontier S →
      ∃ p, a ≤ radiusSq p y ∧ dist y p ≤ 1 ∧ ∀ w ∈ S, radiusSq p y ≤ radiusSq p w := by
  obtain ⟨f,hf,_,hl,hu⟩ := h z hz
  obtain ⟨r,C,hr,hC,he⟩ := taylor hf
  obtain ⟨b,hb,hB⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds z hr) hu)
  let N := normal ∘ fderiv ℝ f
  have hN : ContinuousAt N z := continuous_normal.continuousAt.comp (hf.continuousAt_fderiv (by norm_num))
  have hn : N z ≠ 0 := by
    intro hh
    apply hl
    ext v
    rw [dot_normal,show normal (fderiv ℝ f z) = 0 from hh]
    simp
  let B := min 1 (b/4)
  have hbp : 0 < B := lt_min zero_lt_one (by positivity)
  let t := min (1/(2*C+1)) (B/(‖N z‖+1))
  have ht : 0 < t := by unfold t; positivity
  have hc : 2*t*C ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*C+1)).mp (show t ≤ 1/(2*C+1) from min_le_left _ _)
    linarith only [hh,ht]
  let P := fun y => y - t • N y
  have hd : ContinuousAt (fun y => dist y (P y)) z := continuousAt_id.dist (continuousAt_id.sub (hN.const_smul t))
  have heq : dist z (P z) = t*‖N z‖ := by rw [dist_eq_norm,show z - P z = t • N z by unfold P; abel,norm_smul,Real.norm_of_nonneg ht.le]
  have hpos : 0 < dist z (P z) := heq.symm ▸ mul_pos ht (norm_pos_iff.mpr hn)
  have hlt : dist z (P z) < B := by
    have hh := (le_div_iff₀ (by positivity : 0 < ‖N z‖+1)).mp (show t ≤ B/(‖N z‖+1) from min_le_right _ _)
    linarith only [heq,hh,ht]
  refine ⟨(dist z (P z)/2)^2,by positivity,?_⟩
  filter_upwards [ball_mem_nhds z (half_pos hb),hd.eventually (eventually_lt_nhds hlt),
    hd.eventually (eventually_gt_nhds (half_lt_self hpos)),hf.eventually (by simp)] with y hy h₁ h₂ hyf hyS
  have hyb := ball_subset_ball (half_le_self hb.le) hy
  have hf₀ : f y = 0 := by
    refine le_antisymm ?_ ((hB hyb).2.mp (hs.frontier_subset hyS))
    by_contra! hg
    apply hyS.2
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [isOpen_ball.mem_nhds hyb,hyf.continuousAt.eventually (eventually_gt_nhds hg)] with x hx hp
    exact (hB hx).2.mpr hp.le
  refine ⟨P y,?_,h₁.le.trans (min_le_left _ _),fun w hw => ?_⟩
  · rw [radiusSq_eq]
    exact pow_le_pow_left₀ (by positivity) h₂.le _
  by_cases hwb : w ∈ ball z b
  · have hyw := he y (hB hyb).1 w (hB hwb).1
    have hg : 0 ≤ f w := (hB hwb).2.mp hw
    have hdw : -(C * radiusSq y w) ≤ fderiv ℝ f y (w-y) := by
      rw [hf₀,sub_zero,Real.norm_eq_abs] at hyw
      linarith only [le_of_abs_le hyw,hg]
    have hp : 0 ≤ radiusSq y w := by rw [radiusSq_eq]; positivity
    rw [← sub_nonneg,show P y = y - t • normal (fderiv ℝ f y) from rfl,radial]
    linarith only [mul_le_mul_of_nonneg_left hdw (by positivity : 0 ≤ 2*t),mul_le_mul_of_nonneg_right hc hp]
  rw [radiusSq_eq,radiusSq_eq]
  apply pow_le_pow_left₀ dist_nonneg
  have h₃ := dist_triangle w (P y) y
  rw [dist_comm (P y) y] at h₃
  have h₄ := dist_triangle w y z
  have h₅ : b ≤ dist w z := not_lt.mp hwb
  linarith only [h₃,h₄,h₅,mem_ball.mp hy,h₁.trans_le (min_le_right _ _)]

end
end ZilberPink.Energy.Dirichlet.RegularBoundary
