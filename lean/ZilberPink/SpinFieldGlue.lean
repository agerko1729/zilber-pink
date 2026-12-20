import ZilberPink.SpinJetThree

/-!
# Retaining the chosen local solutions through removal of the critical points
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {A : ℂ → Mat r}

open Infinitesimal
variable {B F G : ℂ → Mat r} {t : ℂ}

private theorem eq_center (hf : ContinuousAt F t) (hg : ContinuousAt G t) (he : F =ᶠ[𝓝[≠] t] G) : F t = G t :=
  tendsto_nhds_unique ((hf.mono_left nhdsWithin_le_nhds).congr' he) (hg.mono_left nhdsWithin_le_nhds)

private theorem eq_near (he : F =ᶠ[𝓝[≠] t] G) : ∀ᶠ z in 𝓝[≠] t, F =ᶠ[𝓝 z] G := by
  filter_upwards [(eventually_nhdsWithin_iff.mp he).eventually_nhds.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z h hz
  exact (eventually_ne_nhds hz).mp h

theorem extend_solution (ha : ∀ t ∉ P, AnalyticAt ℂ A t) (hb : ∀ t ∉ P, AnalyticAt ℂ B t)
    (hf : ∀ t ∉ P, ∀ᶠ u in 𝓝[≠] t, SolvesAt A B F u) :
    ∃ G, Solution P A B G ∧ ∀ t ∉ P, ContinuousAt F t → G t = F t := by
  classical
  choose H hh he hs using fun t ht => extend_ordinary (ha t ht) (hb t ht) (hf t ht)
  let G (u : ℂ) := if hu : u ∉ P then H u hu u else 0
  have hr (t : ℂ) (ht : t ∉ P) (hc : ContinuousAt F t) : G t = F t := by
    rw [show G t = H t ht t by simp only [G,dif_pos ht]]
    exact eq_center (hh t ht).continuousAt hc (he t ht)
  refine ⟨G,fun t ht => ?_,hr⟩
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

end
end ZilberPink.Fuchsian.SpinSquare.PointField
