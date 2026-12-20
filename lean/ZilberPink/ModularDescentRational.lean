import ZilberPink.ModularDescentPeriod
import ZilberPink.GaugeLineMeromorphic
import ZilberPink.ACXLogFrame

/-!
# Rationality of a nonconstant modular function on a punctured sphere

Algebraic fibers give finite fibers off the punctures. Disk
omission then supplies a power bound at each end.
-/

namespace ZilberPink.Legendre.ModularDescent

open Coordinates PlaneVariation AffineLine Fuchsian Filter Set Function
open scoped Topology
noncomputable section

variable {P : Finset ℂ}

theorem rational_of_finite_fibers {f : ℂ → ℂ} (ha : ∀ z ∉ P, AnalyticAt ℂ f z)
    (h : ∀ a, {z | z ∉ P ∧ f z = a}.Finite) :
    ∃ (n : ℕ) (p : Polynomial ℂ), ∀ z ∉ P, f z = p.eval z / Fuchsian.poles P z ^ n := by
  classical
  have hh (g : ℂ → ℂ) (hg : ∀ᶠ t in 𝓝[≠] (0:ℂ), AnalyticAt ℂ g t)
      (hn : ∀ S : Finset ℂ, ∀ᶠ t in 𝓝[≠] (0:ℂ), g t ∉ S) : PowerBoundAt (f ∘ g) 0 := by
    apply powerBoundAt_of_meromorphic
    apply WeightedDisk.meromorphic_of_dichotomy
    · filter_upwards [hn P,hg] with t ht ht'
      exact (ha _ ht).comp ht'
    intro c
    right
    filter_upwards [hn P,hn (h c).toFinset] with t ht ht'
    exact fun he => ht' ((h c).mem_toFinset.mpr ⟨ht,he⟩)
  have hl (z) (_ : z ∈ P) : PowerBoundAt f z := by
    have ht : Tendsto (fun t : ℂ => t + z) (𝓝[≠] 0) (𝓝[≠] z) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using ((continuous_id.add continuous_const : Continuous (fun t : ℂ => t+z)).tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
    have ht' : Tendsto (fun t : ℂ => t - z) (𝓝[≠] z) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using ((continuous_id.sub continuous_const : Continuous (fun t : ℂ => t-z)).tendsto z).mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_ne_zero.mpr ht
    obtain ⟨n,C,hC⟩ := hh (fun t => t+z) (.of_forall fun _ => analyticAt_id.add analyticAt_const)
      (fun S => ht.eventually (eventually_off S z))
    exact ⟨n,C,by simpa only [comp_apply,sub_add_cancel,sub_zero] using ht'.eventually hC⟩
  have hi : PowerBoundInfinity f := by
    apply powerBoundInfinity_of_inv
    refine hh (fun t => t⁻¹) ?_ eventually_off_inv
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact analyticAt_id.inv ht
  obtain ⟨n,hn⟩ := rational_of_power_bounds ha hl hi
  obtain ⟨q,hq⟩ := hn (ContinuousLinearMap.id ℂ ℂ)
  exact ⟨n,q,hq⟩

variable (U : UpperCharts (model P))

theorem rational (hn : ¬ ∃ c, ∀ x, U.jValue x = c) :
    ∃ (n : ℕ) (p : Polynomial ℂ), ∀ z ∉ P, modularFunction U z = p.eval z / Fuchsian.poles P z ^ n := by
  apply rational_of_finite_fibers
  · intro z hz
    obtain ⟨j,hj,k,hk,he⟩ := U.analytic_jValue (smooth P) (line P z)
    apply (hk.comp_of_eq ((line_curve P z hz).analytic_chart hj) rfl).congr
    have h := ((model P).eventually_point_iff (line P z)
      (fun x => U.jValue ((model P).value x) = k ((model P).chart j ((model P).value x)))).mpr he
    exact ((line_curve P z hz).continuousAt.eventually h).mono fun _ h' => h'.symm
  intro c
  rcases CofiniteTopology.isClosed_iff.mp (U.isClosed_jValue_fiber (smooth P) c) with h|h
  · exact (hn ⟨c,fun x => h.ge (mem_univ x)⟩).elim
  exact (h.image coord).subset fun z hz => ⟨line P z,hz.2,coord_line hz.1⟩

end
end ZilberPink.Legendre.ModularDescent
