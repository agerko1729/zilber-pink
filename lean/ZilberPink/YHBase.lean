import ZilberPink.YHCover
import ZilberPink.YHCovariant

/-!
# Density is well defined downstairs
-/

namespace ZilberPink.Energy.Hermitian.FlatMetric

open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise ComplexOrder

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} (M : FlatMetric X ρ)

theorem density_fiber {p q : Ω} (he : X.z p = X.z q) :
    density (M.localForm p) (X.z p) = density (M.localForm q) (X.z q) := by
  obtain ⟨a, rfl⟩ := X.transitive p q (Subtype.ext he)
  have hk : M.localForm (X.deck a p) =ᶠ[𝓝 (X.z p)] pull (ρ a) ∘ M.localForm p :=
    M.local_equivariant a p
  rw [← he, density_congr hk, density_pull (unit_rep ρ a) (M.local_pos _)
    ((M.smooth p).differentiableAt one_ne_zero)]

noncomputable def baseDensity (z : ℂ) : ℝ := by
  classical
  exact if h : ∃ p, X.z p = z then density (M.localForm h.choose) z else 0

theorem baseDensity_eq (p : Ω) : M.baseDensity (X.z p) = density (M.localForm p) (X.z p) := by
  classical
  have he : ∃ q, X.z q = X.z p := ⟨p, rfl⟩
  rw [baseDensity, dif_pos he]
  simpa only [he.choose_spec] using M.density_fiber he.choose_spec

theorem baseDensity_nonneg (z : ℂ) : 0 ≤ M.baseDensity z := by
  classical
  by_cases h : ∃ p, X.z p = z
  · obtain ⟨p, rfl⟩ := h
    rw [M.baseDensity_eq]
    exact density_nonneg (M.local_pos p)
  rw [baseDensity, dif_neg h]

theorem local_lift (L : ℂ → Ω) {z : ℂ} (hl : ContinuousAt L z)
    (hp : ∀ᶠ w in 𝓝 z, X.z (L w) = w) :
    ContDiffAt ℝ 1 (M.value ∘ L) z ∧ density (M.value ∘ L) z = M.baseDensity z := by
  have he : (M.value ∘ L) =ᶠ[𝓝 z] M.localForm (L z) := by
    filter_upwards [hl.eventually (M.agrees (L z)), hp] with w hw hzw
    exact hw.trans (congrArg (M.localForm (L z)) hzw)
  have ha := M.smooth (L z)
  have hf := M.baseDensity_eq (L z)
  rw [hp.self_of_nhds] at ha hf
  exact ⟨ha.congr_of_eventuallyEq he, (density_congr he).trans hf.symm⟩

end ZilberPink.Energy.Hermitian.FlatMetric
