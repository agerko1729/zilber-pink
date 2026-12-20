import ZilberPink.SpinFieldGlue

/-!
# A global infinitesimal solution agreeing projectively with every canonical local solution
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
variable {B : ℂ → Mat r} {b : ℂ → ℂ}

theorem glue (K : (ℂ → Mat r) → ℂ → Prop)
    (ho : ∀ F t, t ∉ P → K F t → ∀ᶠ z in 𝓝 t, K F z)
    (he : ∀ t ∉ P, ∀ᶠ z in 𝓝[≠] t, ∃ F, K F z ∧ ∀ᶠ u in 𝓝 z, SolvesAt A B F u)
    (hu : ∀ t ∉ P, ∀ F G, K F t → K G t → (∀ᶠ u in 𝓝 t, SolvesAt A B F u) →
      (∀ᶠ u in 𝓝 t, SolvesAt A B G u) → ∃ c : ℂ, F t - G t = c • (1 : Mat r))
    (ha : ∀ t ∉ P, AnalyticAt ℂ A t) (hc : ∀ t ∉ P, AnalyticAt ℂ B t)
    (hb : ∀ t ∉ P, HasDerivAt b (B t).trace t) :
    ∃ T, Solution P A B T ∧ ∀ t ∉ P, ∀ G, K G t → (∀ᶠ u in 𝓝 t, SolvesAt A B G u) →
      T t = setTrace (b t) (G t) := by
  classical
  let S (t : ℂ) := ∃ G, K G t ∧ ∀ᶠ u in 𝓝 t, SolvesAt A B G u
  let F (t : ℂ) := if ht : S t then setTrace (b t) (ht.choose t) else 0
  have hr (t : ℂ) (ht : t ∉ P) (G : ℂ → Mat r) (hK : K G t) (hs : ∀ᶠ u in 𝓝 t, SolvesAt A B G u) :
      F t = setTrace (b t) (G t) := by
    have hl : S t := ⟨G,hK,hs⟩
    obtain ⟨c,hc⟩ := hu t ht hl.choose G hl.choose_spec.1 hK hl.choose_spec.2 hs
    simp only [F,dif_pos hl]
    exact setTrace_eq _ hc
  have hf (u) (hu' : u ∉ P) (he' : S u) : SolvesAt A B F u := by
    obtain ⟨G,hk,hg⟩ := he'
    have hh : F =ᶠ[𝓝 u] fun v => setTrace (b v) (G v) := by
      filter_upwards [ho G u hu' hk,hg.eventually_nhds,P.finite_toSet.isClosed.isOpen_compl.mem_nhds hu']
        with v hk' hg' hv
      exact hr v hv G hk' hg'
    have hG := (SolvesAt.setTrace hg.self_of_nhds (hb u hu'))
    unfold SolvesAt at hG ⊢
    rw [hh.self_of_nhds]
    exact hG.congr_of_eventuallyEq hh
  obtain ⟨T,hT,hv⟩ := extend_solution ha hc (fun t ht => ((he t ht).and (eventually_off P t)).mono
    fun u h => hf u h.2 h.1)
  refine ⟨T,hT,fun t ht G hk hg => ?_⟩
  exact (hv t ht (hf t ht ⟨G,hk,hg⟩).continuousAt).trans (hr t ht G hk hg)

end
end ZilberPink.Fuchsian.SpinSquare.PointField
