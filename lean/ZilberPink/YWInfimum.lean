import ZilberPink.YWSmooth
import ZilberPink.YWGrowth
import ZilberPink.YXConclusion

/-!
# A lower energy obtained by relaxing each scalar norm separately

A real number is admissible if there is a homogeneous,
equivariant field with all its local scalar energies
bounded by this number. This is a relaxation. It need
not compute the Dirichlet energy of a Hermitian metric.
-/

namespace ZilberPink.Energy.Cut

open Set MeasureTheory Hermitian

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    (X : FlatCover F Ω) (ρ : F →* Mat r) (P : Finset ℂ) (t : ℝ)

def scalarValues : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ f : LogField X ρ, f.Bounded (core P (sizeScale P.card t) (gapScale P.card t)) e}

noncomputable def scalarEnergy := sInf (scalarValues X ρ P t)

variable {X P t} {p : Ω} (H : PuncturedLine X P p t)

include H

theorem PuncturedLine.total_mem (M : FlatMetric X ρ) :
    M.total (core P (sizeScale P.card t) (gapScale P.card t)) ∈ scalarValues X ρ P t := by
  refine ⟨integral_nonneg M.baseDensity_nonneg, M.logField, M.bounded_logField ?_⟩
  apply M.integrableOn core_compact
  rw [H.base]
  exact core_avoids (gapScale_pos _ _)

theorem PuncturedLine.scalar_nonempty : (scalarValues X ρ P t).Nonempty :=
  ⟨_, H.total_mem ρ (H.metrics ρ).some⟩

theorem PuncturedLine.scalar_nonneg : 0 ≤ scalarEnergy X ρ P t :=
  le_csInf (H.scalar_nonempty ρ) fun _ h => h.1

theorem PuncturedLine.scalar_le : scalarEnergy X ρ P t ≤ compactEnergy X ρ P t := by
  unfold compactEnergy infEnergy
  apply le_csInf (Set.Nonempty.image _ ⟨(H.metrics ρ).some, mem_univ _⟩)
  rintro _ ⟨M, _, rfl⟩
  exact csInf_le ⟨0, fun _ h => h.1⟩ (H.total_mem ρ M)

theorem PuncturedLine.scalar_traces {S : Set F}
    (h : Generators X P p (sizeScale P.card t) (gapScale P.card t) S)
    (w : List F) (hw : ∀ a ∈ w, a ∈ alphabet S) :
    Real.log (1 + ‖(ρ w.prod).trace‖) ≤ Real.log (1 + r) +
      w.length * coefficient P.card t * Real.sqrt (scalarEnergy X ρ P t) := by
  obtain ⟨A⟩ := (H.metrics ρ).some.exists_grid H.nonempty H.base
  have hp := gapScale_pos P.card t
  have hr (q : ℂ) (hq : q ∈ P) : ‖q‖ ≤ sizeScale P.card t :=
    (H.size q (Finset.mem_insert_of_mem hq)).trans (le_add_of_nonneg_right hp.le)
  have hh := segmentCount_nonneg P.card (sizeScale_pos P.card t).le hp
  have hc := count_le P.card (Finset.card_pos.mpr H.nonempty) H.scale
  let g := fun e => Real.log (1 + r) + w.length * coefficient P.card t * Real.sqrt e
  have hg : Continuous g := by unfold g; fun_prop
  have hs : scalarValues X ρ P t ⊆ {e | Real.log (1 + ‖(ρ w.prod).trace‖) ≤ g e} := by
    rintro e ⟨he, f, hf⟩
    have hak := Growth.word ρ w fun a ha => h.log_growth A f H.base H.nonempty hr hp hf (hw a ha)
    refine (hak.log_trace (f.homogeneous_mean (A.lift p)) (by positivity)).trans ?_
    unfold g coefficient
    rw [mul_assoc (w.length : ℝ)]
    gcongr
  exact closure_minimal hs (isClosed_le continuous_const hg)
    (csInf_mem_closure (H.scalar_nonempty ρ) ⟨0, fun _ h => h.1⟩)

end ZilberPink.Energy.Cut
