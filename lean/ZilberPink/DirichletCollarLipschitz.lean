import ZilberPink.DirichletCollarCutoff

/-!
# Linear decay of a C¹ difference vanishing on the frontier
-/

namespace ZilberPink.Energy.Dirichlet.Collar

open Filter Set Metric
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set ℂ} {g : ℂ → E} {z : ℂ}

theorem decay (hc : IsCompact D) (hg : ContDiffAt ℝ 1 g z)
    (he : ∀ᶠ y in 𝓝 z, y ∈ frontier D → g y = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝 z, x ∈ D → ‖g x‖ ≤ B * depth D x := by
  have hd := (depth_lipschitz D).continuous
  by_cases hi : z ∈ interior D
  · have hp := depth_pos hc hi
    let B := (‖g z‖ + 1) / depth D z
    have ht : ‖g z‖ < B * depth D z := by unfold B; rw [div_mul_cancel₀ _ hp.ne']; linarith
    exact ⟨B,by unfold B; positivity,
      (hg.continuousAt.norm.eventually_lt (continuousAt_const.mul hd.continuousAt) ht).mono fun _ h _ => h.le⟩
  obtain ⟨K,T,hT,hl⟩ := hg.exists_lipschitzOnWith
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hT he)
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [ball_mem_nhds z (half_pos hr)] with x hx hx'
  obtain ⟨y,hy,heq⟩ := nearest hc hx'
  have h₁ : depth D x ≤ dist x z := infDist_le_dist_of_mem hi
  have hxT : x ∈ T := (hs ((ball_subset_ball (half_le_self hr.le)) hx)).1
  have hyT : y ∈ ball z r := by
    rw [mem_ball]
    have h₂ := dist_triangle y x z
    rw [dist_comm y x,heq] at h₂
    linarith only [h₁,h₂,mem_ball.mp hx]
  have hv := hl.dist_le_mul x hxT y (hs hyT).1
  rw [(hs hyT).2 hy,dist_zero_right,heq] at hv
  exact hv

theorem bounded_of_local {X : Type*} [TopologicalSpace X] {D : Set X} (hc : IsCompact D)
    {ι : Type*} {g : ι → X → ℝ}
    (h : ∀ z ∈ D, ∃ C : ℝ, ∀ᶠ x in 𝓝 z, x ∈ D → ∀ i, g i x ≤ C) : ∃ C : ℝ, ∀ x ∈ D, ∀ i, g i x ≤ C := by
  choose C hC using h
  obtain ⟨t,ht⟩ := hc.elim_nhds_subcover' (fun z hz => {x | x ∈ D → ∀ i, g i x ≤ C z hz}) hC
  let c : D → ℝ := fun z => C z z.property
  obtain ⟨b,hb⟩ := (t.finite_toSet.image c).bddAbove
  refine ⟨b,fun x hx i => ?_⟩
  obtain ⟨z,hz,he⟩ := mem_iUnion₂.mp (ht hx)
  exact (he hx i).trans (hb (mem_image_of_mem c hz))

end
end ZilberPink.Energy.Dirichlet.Collar
