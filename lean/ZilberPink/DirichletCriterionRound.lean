import ZilberPink.DirichletBoundaryEnergy

/-!
# Exhaustion by round truncations and their smooth images
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set Metric Cut MeasureTheory
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {R ε : ℝ} {z : ℂ}

theorem interior_core (hz : ‖z‖ < 4 * R) (hp : ∀ p ∈ P, ε / 2 < dist z p) : z ∈ interior (core P R ε) := by
  have hu (p : (P : Set ℂ)) : ∀ᶠ w in 𝓝 z, ε / 2 < dist w p.val :=
    ((continuous_id.dist continuous_const).tendsto z).eventually (eventually_gt_nhds (hp p p.2))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [continuous_norm.tendsto z (eventually_lt_nhds hz),eventually_all.mpr hu] with w hw h
  exact ⟨hw.le,fun p hp => (h ⟨p,hp⟩).le⟩

theorem core_null (P : Finset ℂ) (R ε : ℝ) : volume (frontier (core P R ε)) = 0 := by
  have h (p : ℂ) (r : ℝ) : ∀ᵐ z : ℂ ∂volume, z ∉ sphere p r := by
    simpa only [ae_iff,not_not,setOf_mem_eq] using Measure.addHaar_sphere volume p r
  have ht : ∀ᵐ z : ℂ ∂volume, z ∉ frontier (core P R ε) := by
    filter_upwards [h 0 (4*R),eventually_all.mpr (fun p : (P:Set ℂ) => h p.val (ε/2))] with x hx hp hz
    have he := core_compact.isClosed.frontier_subset hz
    refine hz.2 (interior_core (he.1.lt_of_ne fun heq => hx (mem_sphere_zero_iff_norm.mpr heq)) ?_)
    intro p hP
    exact (he.2 p hP).lt_of_ne fun heq => hp ⟨p,hP⟩ (mem_sphere.mpr heq.symm)
  simpa only [ae_iff,not_not,setOf_mem_eq] using ht

def round (P : Finset ℂ) (R ε : ℝ) (n : ℕ) := core P ((n:ℝ) + R) (ε / ((n:ℝ)+1))

theorem round_exhausts (P : Finset ℂ) (R : ℝ) (hε : 0 < ε) : Exhausts (round P R ε) (P : Set ℂ)ᶜ := by
  refine ⟨fun _ => core_compact,fun n => core_avoids (by positivity),?_⟩
  intro W hc hs
  rcases W.eq_empty_or_nonempty with rfl | hw
  · exact .of_forall fun _ => empty_subset _
  obtain ⟨C,hC⟩ := hc.bddAbove_image continuous_norm.continuousOn
  have ha := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (C/4-R))
  have ht : Tendsto (fun n : ℕ => ε / ((n:ℝ)+1) / 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,one_mul,mul_zero,zero_mul] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε).div_const 2
  have hb (p : (P : Set ℂ)) : ∀ᶠ n : ℕ in atTop, ∀ z ∈ W, ε / ((n:ℝ)+1) / 2 < dist z p.val := by
    have hpos : 0 < infDist p.val W := (infDist_pos_iff_notMem_closure hw).mp (by
      rw [hc.isClosed.closure_eq]
      exact fun h => hs h p.2)
    filter_upwards [ht.eventually (eventually_lt_nhds hpos)] with n hn z hz
    rw [dist_comm]
    exact hn.trans_le (infDist_le_dist_of_mem hz)
  filter_upwards [ha,eventually_all.mpr hb] with n hn he z hz
  refine interior_core ?_ (fun p hp => he ⟨p,hp⟩ z hz)
  have hl : ‖z‖ ≤ C := hC (mem_image_of_mem _ hz)
  linarith only [hl,hn]

theorem Exhausts.image {D : ℕ → Set ℂ} {U : Set ℂ} (h : Exhausts D U) (g : ℂ ≃ₜ ℂ) :
    Exhausts (fun n => g '' D n) (g '' U) := by
  refine ⟨fun n => (h.compact n).image g.continuous,fun n => image_mono (h.inside n),?_⟩
  intro W hc hs
  have ht : g.symm '' W ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hs hx
    rwa [g.symm_apply_apply]
  filter_upwards [h.eventually_interior _ (hc.image g.symm.continuous) ht] with n hn z hz
  rw [← g.image_interior]
  exact ⟨g.symm z,hn (mem_image_of_mem _ hz),g.apply_symm_apply z⟩

theorem image_null (g : ℂ ≃ₜ ℂ) (hg : Differentiable ℝ (g : ℂ → ℂ)) {D : Set ℂ}
    (hn : volume (frontier D) = 0) : volume (frontier (g '' D)) = 0 := by
  rw [← g.image_frontier]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg.differentiableOn hn

end
end ZilberPink.Energy.Dirichlet
