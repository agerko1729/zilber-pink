import ZilberPink.BKUDualDirection
import ZilberPink.ArcParameter

/-! Using the second function as an analytic coordinate on the disk. -/

namespace ZilberPink.Coordinates.DualLie

open Function Set Filter
open scoped Topology
noncomputable section

theorem exists_graph_disk {A : ModelObj} {f g : A.X → ℂ} {x : A.X}
    (hf : ∀ {d : ℕ} {u : Vec d → A.X}, A.M.Plot u → AnalyticAt ℂ (f ∘ u) 0)
    (hg : ∀ {d : ℕ} {u : Vec d → A.X}, A.M.Plot u → AnalyticAt ℂ (g ∘ u) 0)
    (hn : ¬ A.M.Near x (fun y => f y = f x ∨ g y = g x))
    {H : A.X → Prop} (hH : A.M.Near x H) :
    ∃ (u : A.X) (c : ℂ → A.X), H u ∧ c (g u) = u ∧ ContinuousAt (A.M.point ∘ c) (g u) ∧
      AnalyticAt ℂ (f ∘ c) (g u) ∧ deriv (f ∘ c) (g u) ≠ 0 ∧ ∀ᶠ t in 𝓝 (g u), g (c t) = t := by
  obtain ⟨b,p,hb,hu,h₁,hd,h₂,he⟩ := exists_disk hf hg hn hH
  let z := g (b p)
  obtain ⟨K,hK,hp,hR⟩ : ∃ K : ℂ → ℂ, AnalyticAt ℂ K z ∧ K z = p ∧
      (g ∘ b) ∘ K =ᶠ[𝓝 z] id :=
    ⟨_,h₂.analyticAt_localInverse he,(h₂.hasStrictDerivAt.eventually_left_inverse he).self_of_nhds,
      h₂.hasStrictDerivAt.eventually_right_inverse he⟩
  have hk : deriv K z ≠ 0 := by
    have hh := (h₂.differentiableAt.hasDerivAt.comp_of_eq z hK.differentiableAt.hasDerivAt hp.symm).deriv
    rw [hR.deriv_eq,deriv_id] at hh
    intro hn'
    rw [hn',mul_zero] at hh
    exact one_ne_zero hh
  refine ⟨b p,b ∘ K,hu,congrArg b hp,hb.comp_of_eq hK.continuousAt hp,h₁.comp_of_eq hK hp,?_,hR⟩
  change deriv ((f ∘ b) ∘ K) z ≠ 0
  rw [(h₁.differentiableAt.hasDerivAt.comp_of_eq z hK.differentiableAt.hasDerivAt hp.symm).deriv]
  exact mul_ne_zero hd hk

end
end ZilberPink.Coordinates.DualLie
