import ZilberPink.RiemannCoverRadial
import ZilberPink.RiemannCoverSelector
import ZilberPink.YGDisk

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

open Metric

structure Spot (A : PlaneAtlas Ω) (x : Ω) where
  chart : PlaneChart A.proj
  mem : x ∈ chart.region
  radius : ℝ
  pos : 0 < radius
  incl : closedBall (A.proj x) radius ⊆ chart.domain

namespace Spot

variable {x : Ω} (D : Spot A x)

def set : Set Ω := D.chart.lift '' closedBall (A.proj x) D.radius

theorem compact : IsCompact D.set := (isCompact_closedBall _ _).image D.chart.cont
theorem region : D.set ⊆ D.chart.region := image_mono D.incl

theorem dist_le {y : Ω} (hy : y ∈ D.set) : ‖A.proj y - A.proj x‖ ≤ D.radius := by
  obtain ⟨z,hz,rfl⟩ := hy
  rw [D.chart.proj z (D.incl hz),← dist_eq_norm]
  exact hz

theorem exists_small {U : Set Ω} (hu : U ∈ 𝓝 x) : ∃ D : Spot A x, D.set ⊆ U := by
  let T := A.chart x
  have he : U ∈ 𝓝 (T.lift (A.proj x)) := by rwa [T.recover (A.mem x)]
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (T.open_domain.mem_nhds (T.project (A.mem x))) (T.cont.continuousAt he))
  exact ⟨⟨T,A.mem x,r,hr,h.trans inter_subset_left⟩,image_subset_iff.mpr (h.trans inter_subset_right)⟩

def bump := D.chart.region.indicator (radial (A.proj x) D.radius ∘ A.proj)

theorem bump_germ {y : Ω} (hy : y ∈ D.chart.region) :
    D.bump ∘ (A.chart y).lift =ᶠ[𝓝 (A.proj y)] radial (A.proj x) D.radius := by
  have ht : (A.chart y).lift (A.proj y) ∈ D.chart.region := by rwa [(A.chart y).recover (A.mem y)]
  filter_upwards [proj_germ A y,(A.chart y).cont.continuousAt (D.chart.open_image.mem_nhds ht)] with z hz hm
  change A.proj ((A.chart y).lift z) = z at hz
  change (A.chart y).lift z ∈ D.chart.region at hm
  rw [comp_apply,bump,indicator_of_mem hm,comp_apply,hz]

variable [T2Space Ω]

theorem supported : tsupport D.bump ⊆ D.set := by
  refine closure_minimal ?_ D.compact.isClosed
  intro y hy
  have hm : y ∈ D.chart.region := by
    by_contra hn
    exact hy (indicator_of_notMem hn _)
  refine ⟨A.proj y,?_,D.chart.recover hm⟩
  rw [mem_closedBall,dist_eq_norm]
  by_contra! hn
  have he : 1 ≤ argument (A.proj x) D.radius (A.proj y) := by
    rw [argument,← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos D.pos),one_mul]
    exact pow_le_pow_left₀ D.pos.le hn.le 2
  exact hy (by simp [bump,hm,radial,cut_zero he])

theorem selector : Selector A D.bump x := by
  have ht := D.supported.trans D.region
  have hc := D.compact.of_isClosed_subset (isClosed_tsupport _) D.supported
  refine selector_of_region D.chart D.mem ⟨fun y => ?_,hc⟩ ht ?_
  · by_cases hy : y ∈ D.chart.region
    · exact (smooth_radial _ _).contDiffAt.congr_of_eventuallyEq (D.bump_germ hy)
    have he : (A.chart y).lift (A.proj y) ∉ tsupport D.bump := by
      rw [(A.chart y).recover (A.mem y)]
      exact fun h => hy (ht h)
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.mp he).comp_tendsto (A.chart y).cont.continuousAt)
  filter_upwards [D.chart.open_image.mem_nhds D.mem,A.cont.continuousAt.eventually (radial_one _ D.radius)] with z hz he
  exact (indicator_of_mem hz _).trans he

def test := kernel A D.bump x

theorem test_mem : D.test ∈ tests A := D.selector.kernel
theorem supported_test : tsupport D.test ⊆ D.set := support_kernel.trans D.supported

omit [T2Space Ω] in
theorem test_eq {y : Ω} (hy : y ∈ D.chart.region) (hne : A.proj y ≠ A.proj x) :
    D.test y = (↑(2 * (D.radius^2)⁻¹ * deriv cut (argument (A.proj x) D.radius (A.proj y))) : ℂ) := by
  change Dirichlet.W plus (D.bump ∘ (A.chart y).lift) (A.proj y) / (A.proj y - A.proj x) = _
  rw [Dirichlet.W_congr plus (D.bump_germ hy),W_radial,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]

theorem test_zero {y : Ω} (h : y ∉ D.set ∨ A.proj y = A.proj x) : D.test y = 0 := by
  rcases h with h | h
  · exact image_eq_zero_of_notMem_tsupport (fun he => h (D.supported_test he))
  simp [test,kernel,divide,coord,h]

end Spot

end
end ZilberPink.RiemannCover
