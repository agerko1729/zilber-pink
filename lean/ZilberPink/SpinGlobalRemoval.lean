import ZilberPink.SpinGlobalTrace
import ZilberPink.InfinitesimalInfinity

/-!
# Removing isolated ordinary points in a comparison

An analytic coefficient is a normalized regular singular
coefficient with residue zero. The pole estimate thus gives
a removable singularity for any single-valued solution, with
no size assumption on that solution.
-/

namespace ZilberPink.Fuchsian.Infinitesimal

open Filter Coordinates LogDegree
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F G : ℂ → Mat r} {t : ℂ}

private theorem eq_center (hf : ContinuousAt F t) (hg : ContinuousAt G t) (he : F =ᶠ[𝓝[≠] t] G) : F t = G t :=
  tendsto_nhds_unique ((hf.mono_left nhdsWithin_le_nhds).congr' he) (hg.mono_left nhdsWithin_le_nhds)

private theorem eq_near (he : F =ᶠ[𝓝[≠] t] G) : ∀ᶠ z in 𝓝[≠] t, F =ᶠ[𝓝 z] G := by
  filter_upwards [(eventually_nhdsWithin_iff.mp he).eventually_nhds.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z h hz
  exact (eventually_ne_nhds hz).mp h

theorem extend_ordinary (ha : AnalyticAt ℂ A t) (hb : AnalyticAt ℂ B t)
    (hf : ∀ᶠ u in 𝓝[≠] t, SolvesAt A B F u) :
    ∃ G, AnalyticAt ℂ G t ∧ G =ᶠ[𝓝[≠] t] F ∧ SolvesAt A B G t := by
  have hn : NormalAt A t := by
    refine ⟨fun u => (u-t) • A u,(analyticAt_id.sub analyticAt_const).fun_smul ha,?_,.of_forall fun _ => rfl⟩
    intro v c hv he
    simp only [sub_self,zero_smul,Matrix.zero_mulVec] at he
    exact ⟨0,le_rfl,zero_lt_one,by simpa using (smul_eq_zero.mp he.symm).resolve_right hv⟩
  have hp : PoleLE t 1 B := by
    refine ⟨fun u => (u-t) • B u,(analyticAt_id.sub analyticAt_const).fun_smul hb,?_⟩
    exact .of_forall fun _ => by simp only [weight,pow_one]
  obtain ⟨G,hg,he⟩ := pole_bound (e:=0) hn hp hf
  have he' : G =ᶠ[𝓝[≠] t] F := he.mono fun z hz => by simpa only [weight,pow_zero,one_smul] using hz
  refine ⟨G,hg,he',hg.differentiableAt.hasDerivAt.congr_deriv ?_⟩
  apply eq_center hg.deriv.continuousAt (((ha.mul hg).sub (hg.mul ha)).add hb).continuousAt
  filter_upwards [hf,eq_near he'] with u hu hi
  change deriv G u = A u * G u - G u * A u + B u
  rw [hi.self_of_nhds]
  exact (hu.congr_of_eventuallyEq hi).deriv

theorem solution_of_punctured (ha : ∀ t ∉ P, AnalyticAt ℂ A t) (hb : ∀ t ∉ P, AnalyticAt ℂ B t)
    (hf : ∀ t ∉ P, ∀ᶠ u in 𝓝[≠] t, SolvesAt A B F u) : ∃ G, Solution P A B G := by
  classical
  choose H hh he hs using fun t ht => extend_ordinary (ha t ht) (hb t ht) (hf t ht)
  let G (u : ℂ) := if hu : u ∉ P then H u hu u else 0
  refine ⟨G,fun t ht => ?_⟩
  have hc : G =ᶠ[𝓝 t] H t ht := by
    filter_upwards [(hh t ht).eventually_analyticAt,eventually_nhdsWithin_iff.mp (eq_near (he t ht)),
      P.finite_toSet.isClosed.isOpen_compl.mem_nhds ht] with u hu hF hu'
    change u ∉ P at hu'
    simp only [G,dif_pos hu']
    by_cases h : u = t
    · subst u
      rfl
    exact eq_center (hh u hu').continuousAt hu.continuousAt ((he u hu').trans ((hF h).symm.filter_mono nhdsWithin_le_nhds))
  unfold SolvesAt
  rw [hc.self_of_nhds]
  exact (hs t ht).congr_of_eventuallyEq hc

theorem LocalCorrections.solution (h : LocalCorrections P A B) (ha : ∀ t ∉ P, AnalyticAt ℂ A t)
    (hb : ∀ t ∉ P, AnalyticAt ℂ B t) {b : ℂ → ℂ} (hc : ∀ t ∉ P, HasDerivAt b (B t).trace t) :
    ∃ F, Solution P A B F := by
  obtain ⟨G,hg⟩ := h.punctured hc
  exact solution_of_punctured ha hb hg

end
end ZilberPink.Fuchsian.Infinitesimal
