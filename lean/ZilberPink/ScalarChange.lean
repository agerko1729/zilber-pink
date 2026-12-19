import ZilberPink.AnalyticFunctions

/-!
# Changing local coordinates for scalar analytic functions
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace FactorsAt

variable {B C : TopCat.{0}} {d k : ℕ} {p : B → Vec d} {q : B → Vec k} {a : B} {v : B → ℂ}

theorem change (hv : FactorsAt q a v) {g : Vec d → Vec k} (hg : AnalyticAt ℂ g (p a))
    (he : g ∘ p =ᶠ[𝓝 a] q) : FactorsAt p a v := by
  obtain ⟨f,hf,hh⟩ := hv
  have ha : g (p a) = q a := he.self_of_nhds
  exact ⟨f ∘ g,(ha.symm ▸ hf).comp hg,(he.fun_comp f).trans hh⟩

theorem pull (e : B ≃ₜ C) (r : C → Vec d) (w : C → ℂ) :
    FactorsAt r (e a) w ↔ FactorsAt (r ∘ e) a (w ∘ e) := by
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨f,hf,he.comp_tendsto (e.continuous.tendsto a)⟩
  rintro ⟨f,hf,he⟩
  refine ⟨f,hf,?_⟩
  have ht : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := by
    simpa only [e.symm_apply_apply] using e.symm.continuous.tendsto (e a)
  filter_upwards [ht.eventually he] with y hy
  simpa only [Function.comp_apply,e.apply_symm_apply] using hy

end FactorsAt
end
end ZilberPink.Coordinates
