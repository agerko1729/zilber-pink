import ZilberPink.YWGrowth
import ZilberPink.YWSmooth
import ZilberPink.YXCompact
import ZilberPink.YHInfimum
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Uniform trace bound on a punctured line

For fixed punctures and base point, the alphabet is
independent of the representation. Only the energy
on a compact part of the line enters the bound.
-/

namespace ZilberPink.Energy.Cut

open Set MeasureTheory Hermitian
open scoped Pointwise

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {P : Finset ℂ} {ρ : F →* Mat r}
    {p : Ω} {R ε : ℝ} {S : Set F} (h : Generators X P p R ε S)

include h

theorem Generators.alphabet_generates : Submonoid.closure (alphabet S) = ⊤ := by
  rw [alphabet, image_inv_eq_inv, ← Subgroup.closure_toSubmonoid, h.generates]
  rfl

theorem Generators.alphabet_finite : (alphabet S).Finite :=
  h.finite.union (h.finite.image _)

variable (he : X.base = (P : Set ℂ)ᶜ) (hn : P.Nonempty) (hr : ∀ p ∈ P, ‖p‖ ≤ R) (hp : 0 < ε)

include he hn hr hp

theorem Generators.trace (M : FlatMetric X ρ) (w : List F) (hw : ∀ a ∈ w, a ∈ alphabet S) :
    Real.log (1 + ‖(ρ w.prod).trace‖) ≤ Real.log (1 + r) +
      w.length * (1536 * segmentCount P.card R ε * Real.sqrt (M.total (core P R ε))) := by
  obtain ⟨A⟩ := M.exists_grid hn he
  have hu : core P R ε ⊆ X.base := he.symm ▸ core_avoids hp
  have hi := M.integrableOn core_compact hu
  have hg := Growth.word ρ w fun a ha => h.log_growth A M.logField he hn hr hp (M.bounded_logField hi) (hw a ha)
  obtain ⟨q, hq⟩ := hn
  have ht := segmentCount_nonneg P.card ((norm_nonneg q).trans (hr q hq)) hp
  exact hg.log_trace (M.logField.homogeneous_mean (A.lift p)) (by positivity)

theorem Generators.trace_inf (C : Set (FlatMetric X ρ)) (hc : C.Nonempty) (w : List F)
    (hw : ∀ a ∈ w, a ∈ alphabet S) :
    Real.log (1 + ‖(ρ w.prod).trace‖) ≤ Real.log (1 + r) +
      w.length * (1536 * segmentCount P.card R ε * Real.sqrt (infEnergy C (core P R ε))) := by
  let E := infEnergy C (core P R ε)
  let f := fun e => Real.log (1 + r) + w.length * (1536 * segmentCount P.card R ε * Real.sqrt e)
  have hf : Continuous f := by unfold f; fun_prop
  have hs : Ioi E ⊆ {e | Real.log (1 + ‖(ρ w.prod).trace‖) ≤ f e} := by
    intro t ht
    have hE : infEnergy C (core P R ε) < t := ht
    obtain ⟨_, ⟨M, _, rfl⟩, hM⟩ := exists_lt_of_csInf_lt (hc.image _) hE
    refine (h.trace he hn hr hp M w hw).trans ?_
    obtain ⟨q, hq⟩ := hn
    have hN := segmentCount_nonneg P.card ((norm_nonneg q).trans (hr q hq)) hp
    unfold f
    gcongr
  exact closure_minimal hs (isClosed_le continuous_const hf) (show E ∈ closure (Ioi E) by simp)

end ZilberPink.Energy.Cut
