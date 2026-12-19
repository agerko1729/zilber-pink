import ZilberPink.AnalyticBoundary
import ZilberPink.AnalyticTranslation

/-!
# Recovering a central value from analytic data on a circle

Agreement with a second germ near small punctured centers suffices.
The latter germ may have an arbitrarily small domain.
-/

namespace ZilberPink.ComplexGerms.LocalBranch

open Filter Set Metric Coordinates.Weierstrass
open scoped Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E × ℂ → ℂ} {a : E} {r : ℝ}

theorem average (hr : 0 < r) (hf : ∀ z ∈ sphere 0 r, AnalyticAt ℂ f (a,z)) :
    ∃ G : E → ℂ, AnalyticAt ℂ G a ∧ ∀ᶠ x in 𝓝 a, ∀ u : ℂ → ℂ,
      DifferentiableOn ℂ u (closedBall 0 r) → (∀ z ∈ sphere 0 r, f (x,z) = u z) → G x = u 0 := by
  let p : C(Boundary r,E × ℂ) := ⟨fun z => (a,z.val),by fun_prop⟩
  obtain ⟨H,hH,he⟩ := analytic_translation p (fun z => hf _ z.property)
  let L := cauchyIntegral hr.le
  let U := Ring.inverse (coordinate r - (0:ℂ) • 1)
  let t := fun x : E => (x-a,(0:ℂ))
  let G := fun x => L (H (t x)*U)
  have ht : AnalyticAt ℂ t a := (analyticAt_id.sub analyticAt_const).prod analyticAt_const
  have ht' : t a = 0 := by simp [t]
  have hG : AnalyticAt ℂ G a := (L.analyticAt _).comp ((hH.comp_of_eq ht ht').mul analyticAt_const)
  refine ⟨G,hG,?_⟩
  have hh : Tendsto t (𝓝 a) (𝓝 0) := ht' ▸ ht.continuousAt
  filter_upwards [hh.eventually he] with x hx u hu hu'
  refine (boundary_formula hr.le hu (by simpa using hr) (H (t x)) fun z => ?_).symm
  rw [hx z,← hu' z.val z.property]
  change f (x-a+a,0+z.val) = _
  rw [sub_add_cancel,zero_add]

theorem patch (hr : 0 < r) (hf : ∀ z ∈ closedBall 0 r, z ≠ 0 → AnalyticAt ℂ f (a,z))
    (hg : AnalyticAt ℂ g (a,0)) (he : ∀ᶠ z in 𝓝 0, z ≠ 0 → f =ᶠ[𝓝 (a,z)] g) :
    ∀ᶠ x in 𝓝 a, ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (closedBall 0 r) ∧
      (∀ z ∈ sphere 0 r, f (x,z) = u z) ∧ u 0 = g (x,0) := by
  have ht : ∀ᶠ z in 𝓝 0, AnalyticAt ℂ g (a,z) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hg.eventually_analyticAt
  obtain ⟨ε,hε,he'⟩ := Metric.mem_nhds_iff.mp (he.and ht)
  obtain ⟨s,hs₀,hs⟩ := exists_between (lt_min hr hε)
  let A := fun t : E × ℂ => if ‖t.2‖ < s then g t else f t
  have hA (z) (hz : z ∈ closedBall 0 r) : AnalyticAt ℂ A (a,z) := by
    rcases lt_trichotomy ‖z‖ s with h|h|h
    · refine (he' (mem_ball_zero_iff.mpr (h.trans (hs.trans_le (min_le_right ..))))).2.congr ?_
      filter_upwards [continuousAt_snd.norm.eventually_lt_const h] with t ht
      exact (if_pos ht).symm
    · have hz' : z ≠ 0 := norm_pos_iff.mp (h.symm ▸ hs₀)
      refine (hf z hz hz').congr ?_
      filter_upwards [(he' (mem_ball_zero_iff.mpr (h.trans_lt (hs.trans_le (min_le_right ..))))).1 hz'] with t ht
      simp [A,ht]
    refine (hf z hz (norm_pos_iff.mp (hs₀.trans h))).congr ?_
    filter_upwards [continuousAt_snd.norm.eventually_const_lt h] with t ht
    exact (if_neg ht.not_gt).symm
  have hh : ∀ᶠ x in 𝓝 a, ∀ z ∈ closedBall 0 r, AnalyticAt ℂ A (x,z) :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually (fun z hz => (hA z hz).eventually_analyticAt)
  filter_upwards [hh] with x hx
  refine ⟨fun z => A (x,z),fun z hz => ?_,fun z hz => ?_,by simp [A,hs₀]⟩
  · exact ((hx _ hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
  have h : ‖z‖ = r := by simpa using hz
  exact (if_neg (not_lt.mpr (by rw [h]; exact hs.le.trans (min_le_left ..)))).symm

end
end ZilberPink.ComplexGerms.LocalBranch
