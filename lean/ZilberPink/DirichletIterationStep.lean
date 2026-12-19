import ZilberPink.DirichletIterationUniform
import ZilberPink.DirichletIterationSeed

/-!
# A single mesh size for the deformed and reference prices
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set Matrix Cut Hermitian MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section

variable {W : Set ℂ} {r : ℝ} {c : ℂ}

theorem small_interval (c : ℂ) : ∃ a : ℝ, 0 < a ∧ ∀ s ∈ Icc 0 a, |s| < 1 ∧ Small c s := by
  have ht : ∀ᶠ s in 𝓝 (0:ℝ), |s| < 1 := continuous_abs.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨a,ha,h⟩ := nhds_basis_closedBall.mem_iff.mp (ht.and (small_near c))
  exact ⟨a,ha,fun s hs => h (by simpa [mem_closedBall,dist_zero_right,abs_of_nonneg hs.1] using hs.2)⟩

theorem band_thickening {t : ℂ} (ht : t ∈ W) {s : ℝ} (hs : |s| < 1 ∧ Small c s) (hr : |s| ≤ r) :
    InBand (cthickening r W) c t s := by
  refine ⟨hs.1,hs.2,self_subset_cthickening _ ht,fun j => mem_cthickening_of_dist_le _ _ _ _ ht ?_⟩
  simpa only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,norm_direction,mul_one] using hr

private theorem threshold (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0:ℝ), C*s^3 ≤ s^2/4*ε := by
  have ht : ∀ᶠ s in 𝓝 (0:ℝ), C*s < ε/4 :=
    (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds (by simpa using (by positivity : 0 < ε/4)))
  filter_upwards [ht] with s hs
  linarith only [mul_le_mul_of_nonneg_left hs.le (sq_nonneg s)]

namespace Seed

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] [Nonempty Ω] {b : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat b} {U : Set ℂ} {B : Deformation U}
    {ε M : ℝ} {e : ℂ → ℝ} (D : Seed B X ρ W e ε M)

theorem mesh (ho : IsOpen U) (hW : IsCompact W) (hr : 0 < r) (hV : cthickening r W ⊆ U)
    (hε : 0 < ε) (c : ℂ) :
    ∃ s ∈ Ioc 0 ε, ∃ h : Small c s, (∀ t ∈ W, InBand (cthickening r W) c t s) ∧
      (∀ j t, t ∈ W → (D.packet.iterate h (j+1)).price B t ≤
        step c ((D.packet.iterate h j).price B) (s,t) + s^2/4*ε) ∧
      (∀ j t, (D.packet.iterate h (j+1)).price Deformation.still t ≤
        step c ((D.packet.iterate h j).price Deformation.still) (s,t) + s^2/4) := by
  obtain ⟨C,_,hc⟩ := D.packet.uniform_error B D.repeats (controlled_of_compact B hW.cthickening hV)
    ho hV D.compact D.inside D.null c
  obtain ⟨A,_,ha⟩ := D.packet.uniform_error Deformation.still D.repeats
    (controlled_zero _ Deformation.ratio_still) isOpen_univ Subset.rfl D.compact D.inside D.null c
  obtain ⟨u,hu,hsmall⟩ := small_interval c
  have hx : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s < ε ∧ s < r ∧ s < u ∧
      C*s^3 ≤ s^2/4*ε ∧ A*s^3 ≤ s^2/4 := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε),
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hr),
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hu),
      eventually_nhdsWithin_of_eventually_nhds (threshold C ε hε),
      eventually_nhdsWithin_of_eventually_nhds (threshold A 1 zero_lt_one)] with s hs h1 h2 h3 h4 h5
    exact ⟨hs,h1,h2,h3,h4,by simpa only [mul_one] using h5⟩
  obtain ⟨s,hs,hε',hr',hu',hC,hA⟩ := hx.exists
  have hh (x : ℝ) (hx : x ∈ Icc 0 s) := hsmall x ⟨hx.1,hx.2.trans hu'.le⟩
  have h := (hh s (right_mem_Icc.mpr hs.le)).2
  have hb (t : ℂ) (ht : t ∈ W) (x : ℝ) (hx : x ∈ Icc 0 s) : InBand (cthickening r W) c t x :=
    band_thickening ht (hh x hx) (by rw [abs_of_nonneg hx.1]; exact hx.2.trans hr'.le)
  refine ⟨s,⟨hs,hε'.le⟩,h,fun t ht => hb t ht s (right_mem_Icc.mpr hs.le),?_,?_⟩
  · exact fun j t ht => (hc s hs.le h j t (hb t ht)).trans (add_le_add le_rfl hC)
  intro j t
  exact (ha s hs.le h j t (fun x hx => ⟨(hh x hx).1,(hh x hx).2,mem_univ _,fun _ => mem_univ _⟩)).trans
    (add_le_add le_rfl hA)

end Seed
end
end ZilberPink.Energy.Dirichlet.Weighted
