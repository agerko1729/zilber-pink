import ZilberPink.ZCEnds
import ZilberPink.ZCAssemble
import ZilberPink.ZEEnds
import ZilberPink.YFWhole

/-!
# Quasi-unipotent ends give a continuously differentiable finite-energy metric

One lift of one circular turn per puncture suffices.
The circle around all finite punctures is taken in the
affine chart with the same orientation.
-/

namespace ZilberPink.Energy.Cut

open Set Hermitian MeasureTheory

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    (X : FlatCover F Ω) (ρ : F →* Mat r) (P : Finset ℂ) (t : ℝ)

structure QuasiUnipotentEnds : Prop where
  finite : ∀ a ∈ P, ∃ (d : ℝ) (b : F), 0 < d ∧ d < gapScale P.card t ∧
    PeripheralLoop X a d b ∧ Nonempty (Peripheral (ρ b))
  infinity : ∃ (d : ℝ) (b : F), 2 * sizeScale P.card t < d ∧
    PeripheralLoop X 0 d b ∧ Nonempty (Peripheral (ρ b))

variable {X ρ P t} {p : Ω} (h : PuncturedLine X P p t) (hp : QuasiUnipotentEnds X ρ P t)

include h hp

theorem PuncturedLine.patchable_end (i : Option ↥P) : Patchable X ρ (outer P t i) (outside P t i) := by
  have hw := open_outside (t := t) i
  have hu := h.inside_outer i
  have he := h.cover_outer i
  cases i with
  | none =>
    have hb : 0 < 2 * sizeScale P.card t := mul_pos (by norm_num) (sizeScale_pos _ _)
    obtain ⟨d, b, hd, ha, hk⟩ := hp.infinity
    obtain ⟨D, hD⟩ := infinityEndSheets_of_peripheral h.deck hb hu hd ha
    have hh : 0 ∉ infinityEnd (2 * sizeScale P.card t) := by
      change ¬ 2 * sizeScale P.card t < ‖(0 : ℂ)‖
      rw [norm_zero]
      exact not_lt_of_ge hb.le
    rw [← hD] at hk
    exact D.patchable h.deck hh hk.some hw he
  | some a =>
    obtain ⟨d, b, hd, hr, ha, hk⟩ := hp.finite _ a.property
    obtain ⟨D, hD⟩ := finiteEndSheets_of_peripheral h.deck hu hd hr ha
    have hh : a.val ∉ finiteEnd a.val (gapScale P.card t) := by simp [finiteEnd]
    rw [← hD] at hk
    exact D.patchable h.deck hh hk.some hw he

theorem PuncturedLine.finite_energy :
    ∃ M : FlatMetric X ρ, IntegrableOn M.baseDensity X.base := by
  have hk : core P (sizeScale P.card t) (gapScale P.card t) ⊆ X.base := by
    rw [h.base]
    exact core_avoids (gapScale_pos _ _)
  exact patch_integrable (h.metrics ρ).some (Finset.univ : Finset (Option ↥P))
    (fun i _ => h.patchable_end hp i) (fun i _ j _ he => h.outer_disjoint i j he)
    core_compact hk (fun _ _ hh => compact_of_outside (fun i => hh i (Finset.mem_univ _)))

theorem PuncturedLine.whole_nonempty : (wholeValues X ρ).Nonempty := by
  obtain ⟨M, hm⟩ := h.finite_energy hp
  exact ⟨_, M, hm, rfl⟩

end ZilberPink.Energy.Cut
