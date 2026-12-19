import ZilberPink.FiltrationTransversality

/-!
# Griffiths transversality of a filtration in local flat coordinates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {d r : ℕ}

/-- Local holomorphic generation and the connection inclusion
for all holomorphic section germs, expressed without splitting matrices. -/
structure HorizontalSteps (F : Vec d → ℤ → Set (Vec r)) : Prop where
  generated : ∀ p v, v ∈ F 0 p →
    ∃ g : Vec d → Vec r, AnalyticAt ℂ g 0 ∧ g 0 = v ∧ ∀ᶠ t in 𝓝 0, g t ∈ F t p
  transverse : ∀ (p : ℤ) (g : Vec d → Vec r), AnalyticAt ℂ g 0 → (∀ᶠ t in 𝓝 0, g t ∈ F t p) →
    ∀ v, fderiv ℂ g 0 v ∈ F 0 (p-1)

theorem HorizontalSteps.congr {F G : Vec d → ℤ → Set (Vec r)}
    (h : HorizontalSteps F) (he : F =ᶠ[𝓝 0] G) : HorizontalSteps G where
  generated p v hv := by
    rw [← he.self_of_nhds] at hv
    obtain ⟨g,hg,hu,ht⟩ := h.generated p v hv
    exact ⟨g,hg,hu,(ht.and he).mono fun _ hh => hh.2 ▸ hh.1⟩
  transverse p g ha hg v := by
    rw [← he.self_of_nhds]
    exact h.transverse p g ha ((hg.and he).mono fun _ hh => hh.2.symm ▸ hh.1) v

theorem horizontalSteps_iff {a : Fin r → ℤ} {H : Vec d → Mat r} :
    HorizontalSteps (fun t => step a (H t)) ↔ GeneratedSections a H ∧ TransverseSections a H :=
  ⟨fun h => ⟨h.generated,h.transverse⟩,fun h => ⟨h.1,h.2⟩⟩
end
end ZilberPink.Coordinates
