import ZilberPink.HolomorphicSections

/-!
# Smooth coordinates for a sheaf of analytic functions
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace AnalyticFunctions

variable {B : TopCat.{0}} (H : AnalyticFunctions B) {U V : Opens B} {x : B}

/-- Local smoothness of dimension k. The maps are defined arbitrarily
outside the neighborhoods in question. The criterion uses sections on
open sets, simultaneously for all scalar functions near the point. -/
def Regular (x : B) (k : ℕ) : Prop :=
  ∃ (f : B → Vec k) (g : Vec k → B), f x = 0 ∧ g 0 = x ∧
    (∀ᶠ t in 𝓝 0, f (g t) = t) ∧
    ∀ᶠ y in 𝓝 x, g (f y) = y ∧ ContinuousAt f y ∧ ContinuousAt g (f y) ∧
      ∀ v : B → ℂ, (∃ U : Opens B, y ∈ U ∧ v ∘ Subtype.val ∈ H.sections U) ↔ AnalyticAt ℂ (v ∘ g) (f y)

theorem regular_of_coordinates {k d : ℕ} {a : B → Vec d} {q : Vec d → Vec k} {g : Vec k → B}
    (ha : ∀ᶠ y in 𝓝 x, ContinuousAt a y ∧ ∀ v, H.test y v ↔ FactorsAt a y v)
    (hq : AnalyticAt ℂ q (a x)) (h₀ : g 0 = x)
    (hg : ∀ᶠ t in 𝓝 0, ContinuousAt g t ∧ AnalyticAt ℂ (a ∘ g) t ∧ q (a (g t)) = t)
    (hf : ∀ᶠ y in 𝓝 x, g (q (a y)) = y) : H.Regular x k := by
  have he : q (a x) = 0 := h₀ ▸ hg.self_of_nhds.2.2
  have ha₀ := ha.self_of_nhds.1
  have ht : Tendsto (q ∘ a) (𝓝 x) (𝓝 0) := he ▸ hq.continuousAt.comp ha₀
  refine ⟨q ∘ a,g,he,h₀,hg.mono (fun _ h => h.2.2),?_⟩
  filter_upwards [ha,ha₀.eventually hq.eventually_analyticAt,ht.eventually hg,
    eventually_eventually_nhds.mpr hf] with y hy hq' hg' hf'
  have e := hf'.self_of_nhds
  refine ⟨e,hq'.continuousAt.comp hy.1,hg'.1,fun v => ?_⟩
  rw [← H.test_iff_sections,hy.2]
  constructor
  · rintro ⟨u,hu,hh⟩
    have h : AnalyticAt ℂ (u ∘ (a ∘ g)) (q (a y)) := hu.comp_of_eq hg'.2.1 (congrArg a e)
    have hk : Tendsto g (𝓝 (q (a y))) (𝓝 (g (q (a y)))) := hg'.1
    rw [e] at hk
    exact h.congr (hh.comp_tendsto hk)
  intro h
  change AnalyticAt ℂ (v ∘ g) (q (a y)) at h
  exact ⟨(v ∘ g) ∘ q,h.comp hq',hf'.mono fun z hz => congrArg v hz⟩

end AnalyticFunctions
end
end ZilberPink.Coordinates
