import ZilberPink.YHShort
import ZilberPink.YHPath

/-!
# Traces and the infimum of Dirichlet energies

This theorem needs a nonempty class of smooth equivariant
metrics of finite energy. The class can use extra boundary
conditions. The infimum need not be attained.
-/

namespace ZilberPink.Energy.Hermitian

open MeasureTheory Set

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    (X : FlatCover F Ω) (ρ : F →* Mat r) (U : Set ℂ) (S : Set F) (N : ℝ)

def BasedPaths : Prop :=
  ∃ (D : Disk) (p : Ω), D.region ⊆ X.base ∧ X.z p = D.center ∧
    ∀ a ∈ S, Nonempty (Generator X D p U a N)

variable {X ρ U S N}

theorem BasedPaths.controls (hp : BasedPaths X U S N) (hU : U ⊆ X.base)
    (M : FlatMetric X ρ) {E : ℝ} (hi : IntegrableOn M.baseDensity U) (he : M.total U ≤ E) :
    Controlled ρ S N E := by
  obtain ⟨D, p, hD, hpt, hg⟩ := hp
  obtain ⟨L, hl⟩ := exists_diskLift X.cover hD hpt
  obtain ⟨P, hP⟩ := M.exists_chart L
  refine ⟨P, fun a ha => ?_⟩
  obtain ⟨B⟩ := hg a ha
  exact B.chain hU hi he hl hP

noncomputable def infEnergy (C : Set (FlatMetric X ρ)) (U : Set ℂ) : ℝ :=
  sInf ((fun M => M.total U) '' C)

theorem infEnergy_nonneg (C : Set (FlatMetric X ρ)) (U : Set ℂ) (hn : C.Nonempty) :
    0 ≤ infEnergy C U := by
  apply le_csInf (hn.image _)
  rintro _ ⟨M, _, rfl⟩
  exact integral_nonneg M.baseDensity_nonneg

theorem BasedPaths.near_inf (hp : BasedPaths X U S N) (hU : U ⊆ X.base)
    (C : Set (FlatMetric X ρ)) (hn : C.Nonempty)
    (hi : ∀ M ∈ C, IntegrableOn M.baseDensity U) {E : ℝ} (hE : infEnergy C U < E) :
    Controlled ρ S N E := by
  obtain ⟨_, ⟨M, hM, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hn.image _) hE
  exact hp.controls hU M (hi M hM) h.le

theorem BasedPaths.traces (hp : BasedPaths X U S N) (hU : U ⊆ X.base) (hn : 0 ≤ N)
    (C : Set (FlatMetric X ρ)) (hc : C.Nonempty) (hi : ∀ M ∈ C, IntegrableOn M.baseDensity U)
    (w : List F) (hw : ∀ a ∈ w, a ∈ alphabet S) :
    Real.log (1 + ‖(ρ w.prod).trace‖) ≤
      Real.log (1 + r) + w.length * (256 * N * Real.sqrt (infEnergy C U)) :=
  short_traces (fun _ h => hp.near_inf hU C hc hi h) hn w hw

end ZilberPink.Energy.Hermitian
