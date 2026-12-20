import ZilberPink.SpinPermutePolynomial
import ZilberPink.SpinPermuteRoots

/-! An analytic scalar zero under an arithmetic hypersurface persists over nearby specializations. -/

namespace ZilberPink.Coordinates.ScalarIncidence

open Set Function Filter
open scoped Topology
noncomputable section

variable {d : ℕ}

open Specialization

theorem persists_of_polynomial {x : Vec d} {f : Vec d → ℂ}
    (hf : AnalyticAt ℂ f x) (hx : f x = 0) {p : MvPolynomial (Fin d) (algebraicClosure ℚ ℂ)}
    (hp : ∃ v, value v p ≠ 0) (h : ∀ᶠ y in 𝓝 x, f y = 0 → value y p = 0) :
    ∀ᶠ y in 𝓝 x, Specialization.Specializes x y → f y = 0 := by
  obtain ⟨v,hv⟩ := hp
  have hc : Continuous (fun a => value (x+a) p) := (continuous_value p).comp (continuous_const.add continuous_id)
  obtain ⟨a,ha',ha,_⟩ := mem_closure_iff_nhds.mp (algebraic_dense (v-x)) _
    (hc.continuousAt.eventually_ne (show value (x+(v-x)) p ≠ 0 by simpa using hv))
  obtain ⟨q,hq⟩ := exists_vertical_polynomial p ha
  have hq' : q.eval₂ (value x) 1 ≠ 0 := by rwa [hq,one_smul]
  let g := fun u : Vec d × ℂ => u.1 + u.2 • a
  have h₀ : g (x,0) = x := by simp [g]
  have hg : AnalyticAt ℂ g (x,0) := analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
  have ht : Tendsto g (𝓝 (x,0)) (𝓝 x) := by simpa only [h₀] using hg.continuousAt.tendsto
  have hz : ∀ᶠ u : Vec d × ℂ in 𝓝 (x,0), Specialization.Specializes x u.1 → f (g u) = 0 → u.2 = 0 := by
    filter_upwards [ht.eventually h,isolated_on_specializations x q hq'] with u hu he hs hy
    exact he hs ((hq _ _).trans (hu hy))
  have hn : ∃ᶠ z in 𝓝 (0:ℂ), f (g (x,z)) ≠ 0 := by
    have h' := ((show Continuous (fun z : ℂ => (x,z)) by fun_prop).tendsto 0).eventually hz
    have hne : ∃ᶠ z in 𝓝 (0:ℂ), z ≠ 0 := frequently_mem_iff_neBot.mpr (inferInstance : (𝓝[≠] (0:ℂ)).NeBot)
    exact (hne.and_eventually h').mono fun _ h he => h.1 (h.2 (fun _ h => h) he)
  filter_upwards [roots_near (hf.comp_of_eq hg h₀) (by simpa [h₀]) hn hz] with y hy hs
  obtain ⟨z,hz,h⟩ := hy
  have he : z = 0 := h hs hz
  simpa [he,g] using hz

end
end ZilberPink.Coordinates.ScalarIncidence
