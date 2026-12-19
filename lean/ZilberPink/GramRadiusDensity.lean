import ZilberPink.GramRadiusField

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian MeasureTheory GramVolume Metric
open scoped Matrix.Norms.Elementwise ComplexOrder
variable {Ω G : Type} [TopologicalSpace Ω] [Group G] {C : FlatCover G Ω} {r : ℕ}
    {ρ : G →* Mat r} (H : FlatMetric C ρ) {D : Disk} {k : ℕ}

theorem control_of_constant (F : DiskLift C.proj D)
    (h : ∀ z ∈ (shrink D k).region, H.value (F.lift z) = H.value (F.lift D.center)) :
    Control H D k 0 := by
  intro L B _ z hz
  have h₀ : D.center ∈ D.region := mem_closedBall_self D.pos.le
  obtain ⟨a,ha⟩ := C.transitive (F.lift D.center) (L.lift D.center)
    (Subtype.ext ((F.proj _ h₀).trans (L.proj _ h₀).symm))
  have he := (C.translate F a).agree L C.cover ⟨h₀,h₀⟩ ha
  have h₁ : C.deck a (F.lift z) = L.lift z := he ⟨shrink_subset D k hz,shrink_subset D k hz⟩
  rw [potential,potential,← h₁,← ha,H.equivariant,H.equivariant,h z hz,sub_self,abs_zero]

theorem control_of_density {b : ℝ} (hk : 0 < k) (hb : ∀ z ∈ (shrink D k).region, H.baseDensity z ≤ b) :
    Control H D k (Real.sqrt (r*b)*(D.radius/2^k)) := by
  intro L B hB z hz
  let f := potential H B ∘ L.lift
  let R := D.radius/2^k
  have hR : 0 < R := div_pos D.pos (by positivity)
  have hlt : R < D.radius := by
    apply (div_lt_self D.pos)
    exact one_lt_pow₀ (by norm_num) hk.ne'
  have hd (t : ℂ) (ht : t ∈ closedBall D.center R) :
      DifferentiableAt ℝ f t ∧ ‖fderiv ℝ f t‖ ≤ Real.sqrt (r*b) := by
    have hp : ∀ᶠ w in 𝓝 t, C.z (L.lift w) = w := by
      filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hlt ht)] with w hw
      exact L.proj _ (ball_subset_closedBall hw)
    obtain ⟨ha,he⟩ := H.local_lift L.lift L.cont.continuousAt hp
    obtain ⟨hh,hu⟩ := gradient ha (H.pos _) hB
    rw [he] at hu
    exact ⟨hh.differentiableAt one_ne_zero,hu.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (hb t ((shrink_region D k).symm ▸ ht)) (Nat.cast_nonneg _)))⟩
  rw [shrink_region] at hz
  have hq := (convex_closedBall D.center R).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2) (mem_closedBall_self hR.le) hz
  rw [Real.norm_eq_abs,← dist_eq_norm] at hq
  exact hq.trans (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _))

end
end ZilberPink.GramRadius
