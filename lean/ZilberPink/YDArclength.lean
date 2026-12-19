import ZilberPink.YDMesh
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Counting disks by arclength divided by local radius

A nonnegative speed bounds displacements of the centers
and variation of the radii. The same estimate applies to
every closed subarc, with cost at most the total path cost.
-/

namespace ZilberPink.Energy

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

structure PathDisks (s t : ℝ) where
  le : s ≤ t
  D : ℝ → Disk
  speed : ℝ → ℝ
  integrable : IntervalIntegrable speed volume s t
  nn : ∀ u ∈ Icc s t, 0 ≤ speed u
  radius : ContinuousOn (fun u => (D u).radius) (Icc s t)
  center_dist : ∀ u v, s ≤ u → u ≤ v → v ≤ t →
    dist (D v).center (D u).center ≤ ∫ x in u..v, speed x
  radius_dist : ∀ u v, s ≤ u → u ≤ v → v ≤ t →
    |(D v).radius - (D u).radius| ≤ ∫ x in u..v, speed x

namespace PathDisks

variable {s t u v : ℝ} (A : PathDisks s t)

def density (x : ℝ) : ℝ := A.speed x / (A.D x).radius

def cost (v : ℝ) : ℝ := ∫ x in s..v, A.density x

theorem density_nn (x : ℝ) (hx : x ∈ Icc s t) : 0 ≤ A.density x :=
  div_nonneg (A.nn x hx) (A.D x).pos.le

theorem density_integrable : IntervalIntegrable A.density volume s t := by
  unfold density
  simp only [div_eq_mul_inv]
  apply A.integrable.mul_continuousOn
  rw [uIcc_of_le A.le]
  exact A.radius.inv₀ fun x _ => (A.D x).pos.ne'

private theorem subint {f : ℝ → ℝ} (hi : IntervalIntegrable f volume s t)
    (hs : s ≤ u) (hu : u ≤ v) (ht : v ≤ t) : IntervalIntegrable f volume u v := by
  apply hi.mono_set
  rw [uIcc_of_le hu, uIcc_of_le (hs.trans (hu.trans ht))]
  exact Icc_subset_Icc hs ht

theorem cost_sub (hs : s ≤ u) (hu : u ≤ v) (ht : v ≤ t) :
    A.cost v - A.cost u = ∫ x in u..v, A.density x := by
  unfold cost
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (subint A.density_integrable le_rfl hs (hu.trans ht)) (subint A.density_integrable hs hu ht), add_sub_cancel_left]

theorem monotone_cost : MonotoneOn A.cost (Icc s t) := by
  intro u hu v hv h
  rw [← sub_nonneg,A.cost_sub hu.1 h hv.2]
  exact intervalIntegral.integral_nonneg h fun x hx => A.density_nn x (Icc_subset_Icc hu.1 hv.2 hx)

theorem continuous_cost : ContinuousOn A.cost (Icc s t) := by
  rw [← uIcc_of_le A.le]
  exact intervalIntegral.continuousOn_primitive_interval' A.density_integrable left_mem_uIcc

/-- A short piece stays in the disk at its initial point. -/
theorem next_of_cost (hs : s ≤ u) (hu : u ≤ v) (ht : v ≤ t)
    (hc : A.cost v - A.cost u ≤ 1/3) :
    (A.D u).Next (A.D v) ∧ ∀ x ∈ Icc u v, (A.D x).center ∈ (A.D u).region := by
  let L := ∫ x in u..v, A.speed x
  have hnn (x : ℝ) (hx : x ∈ Icc u v) : 0 ≤ A.speed x := A.nn x (Icc_subset_Icc hs ht hx)
  have hn : 0 ≤ L := intervalIntegral.integral_nonneg hu hnn
  have hL (x : ℝ) (hx : x ∈ Icc u v) : (∫ w in u..x, A.speed w) ≤ L :=
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      ((ae_restrict_mem measurableSet_Ioc).mono fun w hw => hnn w (Ioc_subset_Icc_self hw))
      (subint A.integrable hs hu ht)
  let R := (A.D u).radius + L
  have hp : 0 < R := add_pos_of_pos_of_nonneg (A.D u).pos hn
  have hh (x : ℝ) (hx : x ∈ Icc u v) : A.speed x ≤ R * A.density x := by
    have hr : (A.D x).radius ≤ R := by
      have he := (A.radius_dist u x hs hx.1 (hx.2.trans ht)).trans (hL x hx)
      exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) he))
    rw [density, ← mul_div_assoc, le_div_iff₀ (A.D x).pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hr (hnn x hx)
  have hlen : L ≤ R * (1/3) := calc
    _ ≤ ∫ x in u..v, R * A.density x := intervalIntegral.integral_mono_on hu
      (subint A.integrable hs hu ht) ((subint A.density_integrable hs hu ht).const_mul R) hh
    _ = R * (A.cost v - A.cost u) := by rw [intervalIntegral.integral_const_mul,A.cost_sub hs hu ht]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hp.le
  have hl : L ≤ (A.D u).radius / 2 := by unfold R at hlen; linarith
  have hd := (A.center_dist u v hs hu ht).trans hl
  have hr := abs_le.mp ((A.radius_dist u v hs hu ht).trans hl)
  refine ⟨⟨hd,by linarith [hr.1], by linarith [hr.2,(A.D u).pos]⟩,fun x hx => ?_⟩
  exact ((A.center_dist u x hs hx.1 (hx.2.trans ht)).trans (hL x hx)).trans
    (le_trans hl (half_le_self (A.D u).pos.le))

theorem exists_mesh (hs : s ≤ u) (hu : u ≤ v) (ht : v ≤ t) :
    ∃ (n : ℕ) (w : ℕ → ℝ), (n : ℝ) + 1 ≤ 3 * A.cost t + 2 ∧
      w 0 = u ∧ w n = v ∧ (∀ i, w i ∈ Icc u v) ∧ ∀ i < n, w i ≤ w (i+1) ∧
        (A.D (w i)).Next (A.D (w (i+1))) ∧ ∀ x ∈ Icc (w i) (w (i+1)), (A.D x).center ∈ (A.D (w i)).region := by
  let f := fun x => A.cost x - A.cost u
  have hc : ContinuousOn f (Icc u v) := (A.continuous_cost.mono (Icc_subset_Icc hs ht)).sub continuousOn_const
  have hm : MonotoneOn f (Icc u v) := fun x hx y hy h =>
    sub_le_sub_right (A.monotone_cost (Icc_subset_Icc hs ht hx) (Icc_subset_Icc hs ht hy) h) _
  have hh : f v ≤ A.cost t := by
    have h₀ : A.cost s = 0 := intervalIntegral.integral_same
    unfold f
    linarith [A.monotone_cost (left_mem_Icc.mpr A.le) ⟨hs,hu.trans ht⟩ hs,
      A.monotone_cost ⟨hs.trans hu,ht⟩ (right_mem_Icc.mpr A.le) ht]
  obtain ⟨n,w,hn,h₀,hw₁,hw,h⟩ := mesh_of_cost hu hc hm (sub_self _)
  refine ⟨n,w,by linarith,h₀,hw₁,hw,fun i hi => ?_⟩
  obtain ⟨h,hc⟩ := h i hi
  unfold f at hc
  exact ⟨h,A.next_of_cost (hs.trans (hw i).1) h ((hw _).2.trans ht) (by linarith)⟩

end PathDisks
end
end ZilberPink.Energy
