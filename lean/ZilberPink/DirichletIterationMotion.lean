import ZilberPink.DirichletCriterionPlane
import ZilberPink.ZVParameter
import Mathlib.Analysis.Complex.Schwarz

/-!
# Local Lipschitz dependence of the infimum in a holomorphic motion
-/

namespace ZilberPink.Energy.Dirichlet.Deformation

open Function Filter Set Metric Cut Hermitian
open scoped Topology
noncomputable section

variable {U : Set ℂ} (B : Deformation U) {a : ℂ} {r : ℝ}

private theorem displacement (t x y : ℂ) :
    ‖(B.e t x-x) - (B.e t y-y)‖ ≤ (1/16:ℝ) * ‖x-y‖ := by
  let f : ℂ → ℂ := B.e t
  have hd : Differentiable ℝ f := (B.smooth t).differentiable (by simp)
  have h (z : ℂ) : ‖fderiv ℝ (f - id) z‖ ≤ 1/16 := by
    rw [fderiv_sub (hd z) differentiableAt_id,fderiv_id]
    exact B.bound t z
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hd z).sub differentiableAt_id)
    (fun z _ => h z) (mem_univ y) (mem_univ x)

theorem derivative_difference (hr : 0 < r) (hu : ball a (2*r) ⊆ U)
    {s t : ℂ} (hs : s ∈ ball a r) (ht : t ∈ ball a r) (z : ℂ) :
    ‖fderiv ℝ (B.e t) z - fderiv ℝ (B.e s) z‖ ≤ r⁻¹ * dist t s := by
  have hv (v : ℂ) (hv : v ∈ ball a r) : ball v r ⊆ U := by
    intro y hy
    exact hu ((dist_triangle y v a).trans_lt (by linarith only [mem_ball.mp hv,mem_ball.mp hy]))
  let f : ℂ → ℂ := B.e t
  let g : ℂ → ℂ := B.e s
  let L : NNReal := ⟨r⁻¹ * dist t s,by positivity⟩
  have hL : LipschitzWith L (f-g) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    let h := fun u => (B.e u x-x)-(B.e u y-y)
    have hd (u : ℂ) (hu' : u ∈ U) : DifferentiableAt ℂ h u :=
      ((B.holo u hu' x).sub_const x).sub ((B.holo u hu' y).sub_const y)
    have hb (u : ℂ) (hu' : u ∈ ball a r) : ‖deriv h u‖ ≤ ‖x-y‖/r := by
      refine Complex.norm_deriv_le_div_of_mapsTo_ball
        (fun v hh => (hd v (hv u hu' hh)).differentiableWithinAt) ?_ hr
      intro v _
      rw [mem_closedBall,dist_eq_norm]
      have h1 : ‖h v‖ ≤ 1/16 * ‖x-y‖ := B.displacement v x y
      have h2 : ‖h u‖ ≤ 1/16 * ‖x-y‖ := B.displacement u x y
      linarith only [h1,h2,norm_sub_le (h v) (h u),norm_nonneg (x-y)]
    have hh := (convex_ball a r).norm_image_sub_le_of_norm_deriv_le
      (fun u hu' => hd u (hv u hu' (mem_ball_self hr))) hb hs ht
    change dist (f x-g x) (f y-g y) ≤ r⁻¹ * dist t s * dist x y
    simp only [dist_eq_norm]
    rw [show f x-g x-(f y-g y) = h t-h s by unfold f g h; abel]
    exact hh.trans_eq (by ring)
  have hm : ‖fderiv ℝ (f-g) z‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hL
  rw [fderiv_sub ((B.smooth t).differentiable (by simp) z) ((B.smooth s).differentiable (by simp) z)] at hm
  exact hm

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {n : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat n}

theorem wholeEnergy_locallyLipschitz (ho : IsOpen U) (h : (wholeValues X ρ).Nonempty) :
    LocallyLipschitzOn U (fun t => wholeEnergy (B.covers X t) ρ) := by
  intro x hx
  obtain ⟨a,ha,hU⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let r := a/2
  let L : NNReal := ⟨r⁻¹,by unfold r; positivity⟩
  have hr : 0 < r := half_pos ha
  have hu : ball x (2*r) ⊆ U := by rwa [show 2*r = a by unfold r; ring]
  have hl := lipschitz_wholeEnergy (Y := B.covers X) (f := fun t => B.e t) (L := L) (S := ball x r)
    (fun t _ => ⟨B.marking X t,fun _ _ => rfl⟩) h (fun t _ z _ => B.bound t z)
    (fun t ht s hs z _ => B.derivative_difference hr hu hs ht z)
  exact ⟨_,_,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),hl.2.1⟩

end
end ZilberPink.Energy.Dirichlet.Deformation
