import ZilberPink.ResolutionMonomial
import ZilberPink.WeierstrassDivision

/-!
# Dividing an analytic germ by a coordinate
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

variable {d : ℕ} {f g : Vec d → ℂ}

theorem generic_ne (hf : AnalyticAt ℂ f 0) (hn : ∃ᶠ x in 𝓝 0, f x ≠ 0) :
    ∀ᶠ x in generic 0, f x ≠ 0 := ⟨f,hf,hn,Eventually.of_forall fun _ h => h⟩

theorem generic_eq (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : f =ᶠ[generic 0] g) : f =ᶠ[𝓝 0] g := by
  by_contra hn
  have hh := generic_ne (hf.fun_sub hg) ((not_eventually.mp hn).mono fun _ h => sub_ne_zero.mpr h)
  obtain ⟨x,h,h'⟩ := (hh.and he).exists
  exact h (sub_eq_zero.mpr h')

theorem generic_all : ∀ᶠ x : Vec d in generic 0, ∀ i, x i ≠ 0 := by
  refine eventually_all.mpr fun i => generic_ne (analyticAt_pi_iff.mp analyticAt_id i) ?_
  by_contra! h
  have hc : Tendsto (fun z : ℂ => (fun _ : Fin d => z)) (𝓝 0) (𝓝 0) :=
    (continuous_pi fun _ => continuous_id).tendsto _
  obtain ⟨z,hz,h⟩ := ((show ∃ᶠ z : ℂ in 𝓝 0, z ≠ 0 from
    (eventually_mem_nhdsWithin (a := (0:ℂ)) (s := {0}ᶜ)).frequently.filter_mono nhdsWithin_le_nhds).and_eventually
    (hc.eventually h)).exists
  exact hz h

theorem generic_mon_ne (a : Ex d) : ∀ᶠ x in generic 0, mon a x ≠ 0 :=
  generic_all.mono fun x h => (mon_ne_iff a x).mpr fun i _ => h i

theorem Normal.nonzero (h : Normal f) : ∃ᶠ x in 𝓝 0, f x ≠ 0 := by
  obtain ⟨a,u,hu,hu',he⟩ := h
  have hh : ∀ᶠ x in generic 0, f x ≠ 0 := by
    filter_upwards [generic_le_nhds he,generic_le_nhds (hu.continuousAt.eventually_ne hu'),generic_mon_ne a]
      with x he hu ha
    rw [he]
    exact mul_ne_zero ha hu
  exact hh.frequently.filter_mono generic_le_nhds

theorem analytic_update (i : Fin d) : AnalyticAt ℂ (fun p : Vec d × ℂ => update p.1 i p.2) 0 := by
  refine analyticAt_pi_iff.mpr fun j => ?_
  by_cases h : j = i
  · subst j; simp only [update_self]; exact analyticAt_snd
  simp only [update_of_ne h]
  exact analyticAt_pi_iff.mp analyticAt_fst j

theorem update_zero (i : Fin d) : update (0 : Vec d) i 0 = 0 := update_eq_self _ _

theorem analytic_erase (i : Fin d) : AnalyticAt ℂ (fun x : Vec d => update x i 0) 0 :=
  (analytic_update i).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

theorem divide (hf : AnalyticAt ℂ f 0) (i : Fin d)
    (he : ∀ᶠ x in 𝓝 0, f (update x i 0) = 0) :
    ∃ g : Vec d → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝 0, f x = x i * g x := by
  obtain ⟨R,U,_,hU,h⟩ := Weierstrass.division (m := 1) (hf.comp_of_eq (analytic_update i) (update_zero i))
  let z := fun x : Vec d => ((x,(0 : Vec 1)),(0 : ℂ))
  let t := fun x : Vec d => ((x,(0 : Vec 1)),x i)
  have hz : AnalyticAt ℂ z 0 := (analyticAt_id.prod analyticAt_const).prod analyticAt_const
  have ht : AnalyticAt ℂ t 0 := (analyticAt_id.prod analyticAt_const).prod (analyticAt_pi_iff.mp analyticAt_id i)
  refine ⟨U ∘ t,hU.comp_of_eq ht rfl,?_⟩
  filter_upwards [he,hz.continuousAt.eventually h,ht.continuousAt.eventually h] with x he h₀ h₁
  simp [t,z,Weierstrass.lower,he] at h₀ h₁
  simpa [comp_apply,t,← h₀] using h₁

theorem divide_product (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (i : Fin d)
    (he : ∀ᶠ x in 𝓝 0, x i = 0 → f x * g x = 0) :
    (∀ᶠ x in 𝓝 0, f (update x i 0) = 0) ∨ (∀ᶠ x in 𝓝 0, g (update x i 0) = 0) := by
  have ha := analytic_erase i
  have ht := ha.continuousAt.tendsto
  rw [update_zero] at ht
  by_contra! hh
  obtain ⟨x,hf,hg,hx⟩ := ((generic_ne (hf.comp_of_eq ha (update_zero i)) hh.1).and
    ((generic_ne (hg.comp_of_eq ha (update_zero i)) hh.2).and (generic_le_nhds (ht.eventually he)))).exists
  exact mul_ne_zero hf hg (hx (update_self ..))

end
end ZilberPink.ComplexGerms.Resolution
