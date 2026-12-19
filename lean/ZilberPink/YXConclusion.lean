import ZilberPink.YXTrace
import ZilberPink.YXExist
import ZilberPink.YXCost

/-!
# The short trace bound on a punctured line

The energy in this result uses only a compact core.
The alphabet is chosen before the rank and the
representation. The constant is deliberately coarse.
-/

namespace ZilberPink.Energy.Cut

open Hermitian Set

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
    {P : Finset ℂ} {p : Ω} {t : ℝ}

noncomputable def compactEnergy {r : ℕ} (X : FlatCover F Ω) (ρ : F →* Mat r)
    (P : Finset ℂ) (t : ℝ) : ℝ :=
  infEnergy (univ : Set (FlatMetric X ρ)) (core P (sizeScale P.card t) (gapScale P.card t))

noncomputable def coefficient (q : ℕ) (t : ℝ) :=
  1536 * (600000 * q * (1 + t + Real.log (q + 1)))

theorem coefficient_nonneg (q : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ coefficient q t := by
  have hh : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  unfold coefficient
  positivity

structure PuncturedLine (X : FlatCover F Ω) (P : Finset ℂ) (p : Ω) (t : ℝ) : Prop where
  base : X.base = (P : Set ℂ)ᶜ
  deck : RightDeck X
  scale : 0 ≤ t
  nonempty : P.Nonempty
  size : ∀ z ∈ insert (X.z p) P, ‖z‖ ≤ Real.exp t
  gap : ∀ z ∈ insert (X.z p) P, ∀ w ∈ insert (X.z p) P, z ≠ w → Real.exp (-t) ≤ dist z w

namespace PuncturedLine

variable (H : PuncturedLine X P p t)

include H

theorem axis : ∃ A, Bounds P (X.z p) (sizeScale P.card t) (gapScale P.card t) A := by
  have hx : X.z p ∈ X.base := (X.proj p).property
  rw [H.base] at hx
  exact exists_bounds P _ H.nonempty hx (Real.exp_pos _) H.size H.gap

theorem metrics {r : ℕ} (ρ : F →* Mat r) : Nonempty (FlatMetric X ρ) := by
  obtain ⟨A, ha⟩ := H.axis
  exact exists_metric H.deck ρ ha H.base

theorem energy_nonneg {r : ℕ} (ρ : F →* Mat r) : 0 ≤ compactEnergy X ρ P t :=
  infEnergy_nonneg _ _ ⟨(H.metrics ρ).some, mem_univ _⟩

theorem short_traces [PreconnectedSpace Ω] :
    ∃ S : Set F, Generators X P p (sizeScale P.card t) (gapScale P.card t) S ∧
      ∀ (r : ℕ) (ρ : F →* Mat r) (w : List F), (∀ a ∈ w, a ∈ alphabet S) →
        Real.log (1 + ‖(ρ w.prod).trace‖) ≤ Real.log (1 + r) +
          w.length * coefficient P.card t * Real.sqrt (compactEnergy X ρ P t) := by
  obtain ⟨A, ha⟩ := H.axis
  obtain ⟨S, hS⟩ := ha.generators H.base H.deck
  refine ⟨S, hS, fun r ρ w hw => ?_⟩
  have hr (q : ℂ) (hq : q ∈ P) : ‖q‖ ≤ sizeScale P.card t :=
    (le_add_of_nonneg_right ha.pos.le).trans (ha.size q hq)
  have h := hS.trace_inf H.base H.nonempty hr ha.pos (univ : Set (FlatMetric X ρ))
    ⟨(H.metrics ρ).some, mem_univ _⟩ w hw
  have hc := count_le P.card (Finset.card_pos.mpr H.nonempty) H.scale
  refine h.trans ?_
  rw [mul_assoc (w.length : ℝ)]
  unfold compactEnergy coefficient
  gcongr

end PuncturedLine
end ZilberPink.Energy.Cut
