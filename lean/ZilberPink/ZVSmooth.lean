import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Complex.Basic

/-!
# Differential bounds for a compactly supported motion

Only the parameter near the reference value is used.
We require joint smoothness there, including at points
about to be removed from the planar domain.
-/

namespace ZilberPink.Energy.Cut

open Set Filter Function
open scoped Topology

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {a : T} {f : T → ℂ → ℂ} {K : Set ℂ}

private theorem smooth_spatial_derivative {z : ℂ} (h : ContDiffAt ℝ 2 (uncurry f) (a,z)) :
    ContDiffAt ℝ 1 (fun p : T × ℂ => fderiv ℝ (f p.1) p.2) (a,z) := by
  have hh : ContDiffAt ℝ 2 (fun p : (T × ℂ) × ℂ => (p.1.1,p.2)) ((a,z),z) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have hp : ContDiffAt ℝ 2 (uncurry (fun (p : T × ℂ) (w : ℂ) => f p.1 w)) ((a,z),z) :=
    ContDiffAt.comp (g := uncurry f) ((a,z),z) h hh
  exact hp.fderiv contDiffAt_snd (by norm_num)

theorem uniform_motion_differential (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 2 (uncurry f) (a,z))
    (hfix : ∀ᶠ t in 𝓝 a, ∀ z ∉ K, f t z = z) (hid : f a = id) :
    ∃ S ∈ 𝓝 a, ∃ L : NNReal,
      (∀ t ∈ S, ∀ z, ‖fderiv ℝ (f t) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16) ∧
      ∀ t ∈ S, ∀ s ∈ S, ∀ z, ‖fderiv ℝ (f t) z - fderiv ℝ (f s) z‖ ≤ L*dist t s := by
  classical
  have h (z : K) : ∃ (M : NNReal) (V : Set T) (W : Set ℂ), V ∈ 𝓝 a ∧ W ∈ 𝓝 z.val ∧
      ∀ t ∈ V, ∀ s ∈ V, ∀ w ∈ W, ‖fderiv ℝ (f t) w - fderiv ℝ (f s) w‖ ≤ M*dist t s := by
    obtain ⟨M,U,hU,hM⟩ := (smooth_spatial_derivative (hf z.val z.property)).exists_lipschitzOnWith
    obtain ⟨V,hV,W,hW,hw⟩ := mem_nhds_prod_iff.mp hU
    refine ⟨M,V,W,hV,hW,fun t ht s hs w hx => ?_⟩
    have he := hM.dist_le_mul (t,w) (hw ⟨ht,hx⟩) (s,w) (hw ⟨hs,hx⟩)
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm] at he
    exact he
  choose M V W hV hW hb using h
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover (fun z => interior (W z)) (fun _ => isOpen_interior)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_interior_iff_mem_nhds.mpr (hW ⟨z,hz⟩)⟩)
  let L := I.sup M
  let S := {t | (∀ z ∈ I, t ∈ V z) ∧ (∀ z ∉ K, f t z = z) ∧ (L:ℝ)*dist t a < 1/16}
  have hS : S ∈ 𝓝 a := by
    have hc : ContinuousAt (fun t => (L:ℝ)*dist t a) a := continuousAt_const.mul (continuousAt_id.dist continuousAt_const)
    exact ((Finset.eventually_all I).mpr fun z _ => hV z).and
      (hfix.and (hc.eventually_lt continuousAt_const (by simp)))
  have hh (t : T) (ht : t ∈ S) (s : T) (hs : s ∈ S) (z : ℂ) :
      ‖fderiv ℝ (f t) z - fderiv ℝ (f s) z‖ ≤ L*dist t s := by
    by_cases hz : z ∈ K
    · obtain ⟨w,hw,hz'⟩ := mem_iUnion₂.mp (hI hz)
      exact (hb w t (ht.1 w hw) s (hs.1 w hw) z (interior_subset hz')).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Finset.le_sup hw)) dist_nonneg)
    · have he : f t =ᶠ[𝓝 z] f s := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
        exact (ht.2.1 w hw).trans (hs.2.1 w hw).symm
      rw [he.fderiv_eq,sub_self,norm_zero]
      exact mul_nonneg L.coe_nonneg dist_nonneg
  refine ⟨S,hS,L,fun t ht z => ?_,hh⟩
  have he := (hh t ht a (mem_of_mem_nhds hS) z).trans ht.2.2.le
  simpa only [hid,fderiv_id] using he

end ZilberPink.Energy.Cut
