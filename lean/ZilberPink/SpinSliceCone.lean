import ZilberPink.ImmersedDerivative
import ZilberPink.AffinePowerCoordinates

/-! Radial projection of an immersed divisor away from a point off its tangent plane. -/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Function Filter Module
open scoped Topology
noncomputable section

variable {d n : ℕ} {p : PrimeChart.Pol d}

theorem immersed_vec {Y : Subvariety (part p)} {x : part p} (B : (model p).ImmersedPlot Y x n) :
    AnalyticAt ℂ (vec p ∘ B.g) 0 ∧ Injective (fderiv ℂ (vec p ∘ B.g) 0) := by
  let T : Vec (d+1) →L[ℂ] Vec d := ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.succ)
  let g := (model p).chart 0 ∘ B.g
  have hg : AnalyticAt ℂ g 0 := B.plot.analytic_chart (nonzero p (B.g 0))
  change AnalyticAt ℂ (T ∘ g) 0 ∧ Injective (fderiv ℂ (T ∘ g) 0)
  refine ⟨(T.analyticAt _).comp hg,?_⟩
  let P : Vec (d+1) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have he : P ∘ g = fun _ => (1 : ℂ) := funext fun u => div_self (nonzero p (B.g u))
  have h₀ : P.comp (fderiv ℂ g 0) = 0 := by
    rw [← (P.hasFDerivAt.comp 0 hg.differentiableAt.hasFDerivAt).fderiv,he,fderiv_const_apply]
  rw [(T.hasFDerivAt.comp 0 hg.differentiableAt.hasFDerivAt).fderiv]
  intro u v hu
  apply B.injective_chart (nonzero p x)
  funext i
  cases i using Fin.cases
  · change (P.comp (fderiv ℂ g 0)) u = (P.comp (fderiv ℂ g 0)) v
    rw [h₀];rfl
  exact congrFun hu _

theorem radial_open {g : Vec n → Vec d} {q : Vec d} (hd : n+1 = d)
    (ha : AnalyticAt ℂ g 0) (hi : Injective (fderiv ℂ g 0))
    (hn : g 0 - q ∉ (fderiv ℂ g 0).toLinearMap.range) :
    Filter.map (fun z : Vec n × ℂ => q + z.2 • (g z.1 - q)) (𝓝 (0,1)) = 𝓝 (g 0) := by
  let A := fderiv ℂ g 0
  let F := ContinuousLinearMap.fst ℂ (Vec n) ℂ
  let S := ContinuousLinearMap.snd ℂ (Vec n) ℂ
  let D := A.comp F + S.smulRight (g 0 - q)
  have h : HasStrictFDerivAt (fun z : Vec n × ℂ => q + z.2 • (g z.1 - q)) D (0,1) := by
    have hk := (ha.hasStrictFDerivAt.comp (0,1) F.hasStrictFDerivAt).sub_const q
    have hh := (S.hasStrictFDerivAt.fun_smul hk).const_add q
    change HasStrictFDerivAt _ ((1:ℂ) • (A.comp F) + S.smulRight (g 0 - q)) (0,1) at hh
    rw [one_smul] at hh
    exact hh
  have hD : Injective D.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨t,u⟩ ht
    change A t + u • (g 0 - q) = 0 at ht
    have hu : u = 0 := by
      by_contra hne
      apply hn
      apply (Submodule.smul_mem_iff _ hne).mp
      rw [eq_neg_of_add_eq_zero_right ht]
      exact A.toLinearMap.range.neg_mem ⟨t,rfl⟩
    rw [hu,zero_smul,add_zero] at ht
    have ht' : t = 0 := hi (ht.trans (map_zero A).symm)
    rw [hu,ht'];rfl
  have he : finrank ℂ (Vec n × ℂ) = finrank ℂ (Vec d) := by
    simp only [finrank_prod,finrank_pi,finrank_self,Fintype.card_fin,hd]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hD
  simpa only [one_smul,add_sub_cancel] using h.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)

end
end ZilberPink.Coordinates.AffinePrincipal
