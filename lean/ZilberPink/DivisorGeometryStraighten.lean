import ZilberPink.DivisorGeometryParameters
import ZilberPink.MTBlock
import ZilberPink.RegularGerm

/-!
# Transverse defining functions as parameters

A tuple with surjective differential can be made the
first block of parameters. The second block is allowed
to have redundant parameters.
-/

namespace ZilberPink.Coordinates.PuncturedCube

open Filter Set HodgeSum
open scoped Topology

variable {d k : ℕ} {f : Vec d → Vec k}

theorem straighten (ha : AnalyticAt ℂ f 0) (h₀ : f 0 = 0) (hd : Function.Surjective (fderiv ℂ f 0)) :
    ∃ (p : Vec (k+d) → Vec d) (q : Vec d → Vec (k+d)),
      AnalyticAt ℂ p 0 ∧ AnalyticAt ℂ q 0 ∧ p 0 = 0 ∧ q 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, f (p t) = left t) ∧ (∀ᶠ t in 𝓝 0, p (q t) = t) := by
  let D := fderiv ℂ f 0
  obtain ⟨s,hs⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  let S := LinearMap.toContinuousLinearMap s
  have hS (v) : D (S v) = v := DFunLike.congr_fun hs v
  let J := fun x => x + S (f x - D x)
  have hJ : AnalyticAt ℂ J 0 := analyticAt_id.add ((S.analyticAt _).comp (ha.sub (D.analyticAt _)))
  have hJ₀ : J 0 = 0 := by simp [J,h₀]
  have hD (x) : D (J x) = f x := by simp only [J,map_add,hS,add_sub_cancel]
  let e := ContinuousLinearEquiv.refl ℂ (Vec d)
  have hJ' : HasStrictFDerivAt J e.toContinuousLinearMap 0 := by
    have h := (hasStrictFDerivAt_id (𝕜 := ℂ) (0 : Vec d)).add
      (S.hasStrictFDerivAt.comp _ (ha.hasStrictFDerivAt.sub D.hasStrictFDerivAt))
    change HasStrictFDerivAt J (e.toContinuousLinearMap + S.comp (D-D)) 0 at h
    simpa using h
  let K := hJ'.localInverse J e 0
  have hK : AnalyticAt ℂ K 0 := by
    rw [← hJ₀]
    exact (hJ'.toOpenPartialHomeomorph J).analyticAt_symm' hJ'.mem_toOpenPartialHomeomorph_source
      hJ hJ'.hasFDerivAt.fderiv
  have hK₀ : K 0 = 0 := by simpa only [hJ₀] using hJ'.localInverse_apply_image
  let F := fun t : Vec (k+d) => right t + S (left t - D (right t))
  have hF : AnalyticAt ℂ F 0 := by
    have hl : AnalyticAt ℂ (left : Vec (k+d) → Vec k) 0 :=
      analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (Fin.castAdd d i)
    have hr : AnalyticAt ℂ (right : Vec (k+d) → Vec d) 0 :=
      analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (Fin.natAdd k i)
    exact hr.add ((S.analyticAt _).comp (hl.sub ((D.analyticAt _).comp hr)))
  have hF₀ : F 0 = 0 := by change 0 + S (0 - D 0) = 0; simp
  let q := fun t => Fin.append (f t) (J t)
  have hq : AnalyticAt ℂ q 0 := by
    refine analyticAt_pi_iff.mpr fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [q,Fin.append_left] using analyticAt_pi_iff.mp ha j
    · simpa only [q,Fin.append_right] using analyticAt_pi_iff.mp hJ j
  have hq₀ : q 0 = 0 := by
    apply ext_vec
    · exact (left_append ..).trans h₀
    · exact (right_append ..).trans hJ₀
  refine ⟨K ∘ F,q,hK.comp_of_eq hF hF₀,hq,by simp [hF₀,hK₀],hq₀,?_,?_⟩
  · have ht : Tendsto F (𝓝 0) (𝓝 (J 0)) := by simpa only [hF₀,hJ₀] using hF.continuousAt.tendsto
    filter_upwards [ht.eventually hJ'.eventually_right_inverse] with t ht
    change J (K (F t)) = F t at ht
    rw [Function.comp_apply,← hD,ht]
    simp only [F,map_add,hS,add_sub_cancel]
  filter_upwards [hJ'.eventually_left_inverse] with t ht
  have heq : F (q t) = J t := by simp only [F,q,right_append,left_append,hD,sub_self,map_zero,add_zero]
  change K (F (q t)) = t
  rwa [heq]

end ZilberPink.Coordinates.PuncturedCube
