import ZilberPink.DirichletDistanceDisk
import ZilberPink.DirichletDistanceRegular
import ZilberPink.DirichletCriterionPlane

/-!
# Exhaustions with regular boundary and their smooth images
-/

namespace ZilberPink.Energy.Dirichlet

open Metric Filter Set TraceDistance Cut
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {R ε : ℝ}

private theorem radius_diff_ne {p z : ℂ} (hz : 0 < dist z p) : fderiv ℝ (radiusSq p) z ≠ 0 := by
  have h : D (z-p) (radiusSq p) z = 2 * radiusSq p z := by
    rw [d_radiusSq]
    simp only [radiusSq,Complex.sub_re,Complex.sub_im,pow_two]
  intro he
  rw [D,he,ContinuousLinearMap.zero_apply,radiusSq_eq] at h
  exact (by positivity : 0 < 2 * dist z p ^ 2).ne h

theorem regular_core (hr : 0 < R) (he : 0 < ε)
    (hbd : ∀ p ∈ P, ‖p‖ + ε/2 < 4*R) (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ε < dist p q) :
    RegularBoundary (core P R ε) := by
  classical
  intro z hz
  have h := core_compact.isClosed.frontier_subset hz
  have ht {p : ℂ} (hp : ε/2 < dist z p) : ∀ᶠ w in 𝓝 z, ε/2 ≤ dist w p :=
    ((continuous_id.dist continuous_const).tendsto z).eventually (eventually_ge_nhds hp)
  have ha (p : ℂ) : ContDiffAt ℝ 2 (radiusSq p) z := (smooth_radiusSq p).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  by_cases hu : ∃ p ∈ P, dist z p = ε/2
  · obtain ⟨p,hp,hz'⟩ := hu
    have ho : ‖z‖ < 4*R := by
      have hh := dist_triangle z p 0
      rw [dist_zero_right,dist_zero_right,hz'] at hh
      linarith only [hh,hbd p hp]
    have hi (q : (P : Set ℂ)) : ∀ᶠ w in 𝓝 z, p ≠ q.val → ε/2 ≤ dist w q.val := by
      by_cases hq : p = q.val
      · exact .of_forall fun _ hn => (hn hq).elim
      have hh := dist_triangle p z q.val
      rw [dist_comm p z,hz'] at hh
      have hd : ε/2 < dist z q.val := by linarith only [hh,hsep p hp q.val q.property hq]
      exact (ht hd).mono fun _ hg _ => hg
    refine ⟨fun x => radiusSq p x - (ε/2)^2,(ha p).sub contDiffAt_const,?_,?_,?_⟩
    · simp only [radiusSq_eq,hz',sub_self]
    · rw [((ha p).differentiableAt (by norm_num)).hasFDerivAt.sub_const ((ε/2)^2) |>.fderiv]
      exact radius_diff_ne (by rw [hz']; positivity)
    filter_upwards [continuous_norm.continuousAt.eventually (eventually_le_nhds ho),eventually_all.mpr hi]
      with w hw hh
    rw [sub_nonneg,radiusSq_eq,sq_le_sq₀ (by positivity) dist_nonneg]
    exact ⟨fun hw => hw.2 p hp,fun hw' => ⟨hw,fun q hq => by
      by_cases hg : p = q
      · rwa [← hg]
      exact hh ⟨q,hq⟩ hg⟩⟩
  have hg (p : ℂ) (hp : p ∈ P) : ε/2 < dist z p :=
    (h.2 p hp).lt_of_ne' fun hq => hu ⟨p,hp,hq⟩
  have ho : ‖z‖ = 4*R := le_antisymm h.1 (le_of_not_gt fun hl => hz.2 (interior_core hl hg))
  have hi (q : (P : Set ℂ)) := ht (hg q.val q.property)
  refine ⟨fun x => (4*R)^2 - radiusSq 0 x,contDiffAt_const.sub (ha 0),?_,?_,?_⟩
  · simp only [radiusSq_eq,dist_zero_right,ho,sub_self]
  · rw [((ha 0).differentiableAt (by norm_num)).hasFDerivAt.const_sub ((4*R)^2) |>.fderiv,neg_ne_zero]
    exact radius_diff_ne (by rw [dist_zero_right,ho]; positivity)
  filter_upwards [eventually_all.mpr hi] with w hw
  rw [sub_nonneg,radiusSq_eq,dist_zero_right,sq_le_sq₀ (norm_nonneg _) (by positivity)]
  exact ⟨fun h' => h'.1,fun h' => ⟨h',fun p hp => hw ⟨p,hp⟩⟩⟩

theorem exists_regular_round (P : Finset ℂ) :
    ∃ R ε : ℝ, 0 < ε ∧ ∀ n, RegularBoundary (round P R ε n) := by
  obtain ⟨C,hC⟩ := (P.finite_toSet.image norm).bddAbove
  let R := max 1 C
  have hR : 1 ≤ R := le_max_left _ _
  have hb (p : ℂ) (hp : p ∈ P) : ‖p‖ ≤ R := (hC (mem_image_of_mem _ hp)).trans (le_max_right _ _)
  have h (p q : (P : Set ℂ)) : ∀ᶠ ε : ℝ in 𝓝 (0:ℝ), p.val ≠ q.val → ε < dist p.val q.val := by
    by_cases he : p.val = q.val
    · exact .of_forall fun _ hn => (hn he).elim
    exact (eventually_lt_nhds (dist_pos.mpr he)).mono fun _ hh _ => hh
  have hu := (eventually_all.mpr fun p => eventually_all.mpr (h p)).and (eventually_lt_nhds zero_lt_one)
  obtain ⟨ε,hε,hsep,he⟩ := (frequently_gt_nhds (0:ℝ) |>.and_eventually hu).exists
  refine ⟨R,ε,hε,fun n => ?_⟩
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hl : ε / ((n:ℝ)+1) ≤ ε := div_le_self hε.le (by linarith)
  apply regular_core (by linarith : 0 < (n:ℝ)+R) (by positivity : 0 < ε/((n:ℝ)+1))
  · intro p hp
    linarith only [hb p hp,he,hl,hR,hn]
  exact fun p hp q hq hv => hl.trans_lt (hsep ⟨p,hp⟩ ⟨q,hq⟩ hv)

theorem Deformation.exists_regular_round {U : Set ℂ} (B : Deformation U) (P : Finset ℂ) :
    ∃ R ε : ℝ, 0 < ε ∧ ∀ n s, RegularBoundary (B.domains (round P R ε n) s) := by
  obtain ⟨R,ε,he,hh⟩ := Dirichlet.exists_regular_round P
  exact ⟨R,ε,he,fun n s => (hh n).image (B.e s) ((B.smooth s).differentiable (by simp))
    ((B.inv s).of_le (WithTop.coe_le_coe.mpr le_top))⟩

end
end ZilberPink.Energy.Dirichlet
