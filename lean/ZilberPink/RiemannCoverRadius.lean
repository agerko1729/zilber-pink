import ZilberPink.RiemannCoverDisk
import ZilberPink.YPBasis

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

open PathCover Metric

def zeros (P : Finset ℂ) (z : ℂ) := ∏ p ∈ P, (z-p)

theorem analytic_zeros (P : Finset ℂ) (z : ℂ) : AnalyticAt ℂ (zeros P) z :=
  Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_id.sub analyticAt_const

theorem zeros_ne {P : Finset ℂ} {z : ℂ} (hz : z ∈ punctured P) : zeros P z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => sub_ne_zero.mpr fun he => hz (he.symm ▸ hp)

def size (P : Finset ℂ) := 1 + ∑ p ∈ P, ‖p‖

theorem one_le_size (P : Finset ℂ) : 1 ≤ size P :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

def radius (P : Finset ℂ) (z : ℂ) := ‖zeros P z‖ / (4 * (size P * (1+‖z‖))^P.card)

theorem radius_pos {P : Finset ℂ} {z : ℂ} (hz : z ∈ punctured P) : 0 < radius P z := by
  unfold radius
  have := norm_pos_iff.mpr (zeros_ne hz)
  have := one_le_size P
  positivity

theorem radius_incl {P : Finset ℂ} {z : ℂ} (hz : z ∈ punctured P) :
    radius P z ≤ 1 ∧ closedBall z (2*radius P z) ⊆ punctured P := by
  classical
  let R := size P * (1+‖z‖)
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_size P) (le_add_of_nonneg_right (norm_nonneg _))
  have hp (p : ℂ) (h : p ∈ P) : ‖z-p‖ ≤ R := by
    have hs : ‖p‖ ≤ ∑ q ∈ P, ‖q‖ := Finset.single_le_sum (fun q _ => norm_nonneg q) h
    have hu := norm_sub_le z p
    dsimp [R,size]
    nlinarith [norm_nonneg z,norm_nonneg p]
  have he (S : Finset ℂ) (h : S ⊆ P) : ∏ p ∈ S, ‖z-p‖ ≤ R^P.card := by
    calc
      _ ≤ ∏ _ ∈ S, R := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p h' => hp p (h h')
      _ = R^S.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ hr (Finset.card_le_card h)
  have hden : 0 < 4*R^P.card := by positivity
  have hh : radius P z = (∏ p ∈ P, ‖z-p‖) / (4*R^P.card) := by rw [radius,zeros,norm_prod]
  rw [hh]
  constructor
  · apply (div_le_one hden).mpr
    linarith [he P Finset.Subset.rfl]
  intro p hc hpm
  change p ∈ P at hpm
  have hn : 0 < ‖z-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hz (h.symm ▸ hpm))
  have hd : ∏ q ∈ P, ‖z-q‖ ≤ ‖z-p‖ * R^P.card := by
    rw [← Finset.mul_prod_erase P _ hpm]
    exact mul_le_mul_of_nonneg_left (he _ (Finset.erase_subset p P)) hn.le
  rw [mem_closedBall,dist_comm,dist_eq_norm,← mul_div_assoc,le_div_iff₀ hden] at hc
  nlinarith [mul_pos hn hden]

theorem exists_spot {P : Finset ℂ} {π : Ω → punctured P} (hc : IsCoveringMap π) (x : Ω) :
    ∃ D : Spot (PlaneAtlas.ofCovering (isOpen_punctured P) hc) x, D.radius = radius P (π x).val := by
  let r := radius P (π x).val
  have hr : 0 < r := radius_pos (π x).property
  let B : Disk := ⟨(π x).val,2*r,by positivity⟩
  have hi : B.region ⊆ punctured P := (radius_incl (π x).property).2
  obtain ⟨L,hL⟩ := exists_diskLift hc hi (p := x) rfl
  exact ⟨⟨L.chart hc,⟨B.center,mem_ball_self B.pos,hL⟩,r,hr,
    closedBall_subset_ball (show r < 2*r by linarith)⟩,rfl⟩

end
end ZilberPink.RiemannCover
