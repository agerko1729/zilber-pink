import ZilberPink.LocalBranchThick
import ZilberPink.LocalBranchUnique

/-! # Finite Jacobian order at every center of dense full rank -/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Filter Function Module Metric
open scoped Topology
variable {d k n : ℕ} {f : Vec d → Vec n} {x : Vec d}

theorem exists_minor (D : Vec d →L[ℂ] Vec n) (h : finrank ℂ D.toLinearMap.range = k) :
    ∃ (P : Vec n →L[ℂ] Vec k) (A : Vec k →L[ℂ] Vec d), det ((P.comp D).comp A) ≠ 0 := by
  subst k
  let R := D.toLinearMap.range
  let e := (finBasis ℂ R).equivFun
  let L := LinearMap.toContinuousLinearMap (e.toLinearMap.comp R.subtype.leftInverse)
  have hL : (L.comp D).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro w
    obtain ⟨v,hv⟩ := (e.symm w).property
    refine ⟨v,?_⟩
    change e (R.subtype.leftInverse (D.toLinearMap v)) = w
    rw [hv]
    exact (congrArg e (LinearMap.leftInverse_apply_of_inj R.ker_subtype (e.symm w))).trans (e.apply_symm_apply w)
  obtain ⟨g,hg⟩ := (L.comp D).toLinearMap.exists_rightInverse_of_surjective hL
  exact ⟨L,g.toContinuousLinearMap,det_ne.mpr (show Injective ((L.comp D).toLinearMap.comp g) by rw [hg]; exact injective_id)⟩

theorem Full.finite_order (hd : Full k f x) (hf : AnalyticAt ℂ f x) : ∃ m, ¬ Thick k m f x := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  obtain ⟨t,ht,hu⟩ := (hd.and_eventually (ball_mem_nhds x hr)).exists
  obtain ⟨P,A,hn⟩ := exists_minor (fderiv ℂ f t) ht
  let v := t-x
  let h := along f x P A v
  have hh : AnalyticOnNhd ℂ h (closedBall 0 1) := by
    intro z hz
    apply analytic_along
    apply he
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)).trans_lt (by simpa [v,dist_eq_norm] using hu)
  have ho : analyticOrderAt h 0 ≠ ⊤ := by
    intro he
    have ho : h 1 = 0 := hh.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_closedBall _ _).isPreconnected (by simp) (analyticOrderAt_eq_top.mp he) (by simp)
    exact hn (by simpa [h,v,along] using ho)
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp ho
  refine ⟨m+1,fun h' => ?_⟩
  have he := (thick_iff hf).mp h' P A v
  change _ ≤ analyticOrderAt h 0 at he
  rw [← hm,ENat.coe_le_coe] at he
  omega

end ZilberPink.ComplexGerms.LocalBranch
