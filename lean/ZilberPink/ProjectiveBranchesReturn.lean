import ZilberPink.ProjectiveBranchesCoordinate
import ZilberPink.ProjectiveBranchesFundamental

/-! A fixed projective row germ controls the returns of every rank-two equation realizing it in a local coordinate. -/

namespace ZilberPink.ProjectiveBranches

open Set Function Matrix Coordinates Filter unitInterval
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Fuchsian Infinitesimal

/-- A single countable set works simultaneously for all coordinate maps,
equations, fundamental solutions and based loops. -/
theorem countable_returns {u : ℂ} {f : Row} (hf : AnalyticAt ℂ f u) (hn : f u ≠ 0) :
    ∃ B : Set Row, B.Countable ∧ (∀ b ∈ B, AnalyticAt ℂ b u ∧ b u ≠ 0) ∧
      ∀ {D : Set ℂ} {x : D} (γ : Path x x) {J : ℂ → ℂ},
      AnalyticOnNhd ℂ J D → (∀ z ∈ D, deriv J z ≠ 0) → J x.val = u →
      ∀ {A U : ℂ → Mat 2}, AnalyticOnNhd ℂ A D → (∀ᶠ t in 𝓝 x.val, LinearAt A U t) →
        (U x.val).det ≠ 0 → Agrees x.val (row U) (f ∘ J) →
        ∃ b ∈ B, Agrees u (fun v j => ∑ i, f v i * (returnMatrix A γ (U x.val)) i j) b := by
  obtain ⟨B,hB,hn,h⟩ := countable_in_coordinates hf hn
  refine ⟨B,hB,hn,?_⟩
  intro D x γ J hj hd he A U ha hu hdet hstart
  obtain ⟨F,hF,hcont,h₀,h₁⟩ := fundamental_branches γ ha hu hdet
  obtain ⟨b,hb,hend⟩ := h γ hj hd he F hF hcont (hstart.congr h₀.symm .rfl)
  let M := returnMatrix A γ (U x.val)
  let g : Row := fun v j => ∑ i, f v i * M i j
  have hg : Agrees x.val (g ∘ J) (row (fun t => U t * M)) := hstart.symm.mul_right M
  have hl := hF 1
  rw [γ.target] at hl
  have hh := (hg.congr .rfl h₁.symm).trans hend hl.1.continuousAt hl.2
  exact ⟨b,hb,he ▸ hh.of_comp (hj _ x.property) (hd _ x.property)⟩

end
end ZilberPink.ProjectiveBranches
