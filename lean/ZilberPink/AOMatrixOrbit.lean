import ZilberPink.AOOrbits
import ZilberPink.AJSeparated

/-!
# Finite-index invariance for a geometric subrepresentation

It suffices for the ambient representation to have a
nondegenerate trace pairing and finite trace orbit.
-/

namespace ZilberPink.Arithmetic

open Set

variable {K Γ G B : Type*} [Field K] [Group G] [Group Γ] {r s : ℕ} {N : Subgroup Γ} [N.Normal]

theorem repTrace_matrix (ρ : G →* Square K r) : repTrace (matrixRep ρ) = matrixTrace ρ :=
  funext fun g => Matrix.trace_toLin'_eq (ρ g)

variable [CharZero K]

theorem finite_traceOrbit_submatrix (α : B → MulAut G) (ρ : G →* Square K r) (σ : G →* Square K s)
    (hr : TraceSeparates ρ) (f : (Fin s → K) →ₗ[K] (Fin r → K))
    (hi : Function.Injective f) (he : ∀ g w, f ((σ g).mulVec w) = (ρ g).mulVec (f w))
    (h : (traceOrbit α (matrixTrace ρ)).Finite) : (traceOrbit α (matrixTrace σ)).Finite := by
  haveI := hr.semisimple
  rw [← repTrace_matrix] at h ⊢
  exact finite_traceOrbit_subrep α (matrixRep ρ) (matrixRep σ) f hi he h

variable (ρ : N →* Square K r) (σ : N →* Square K s)
    (hr : TraceSeparates ρ) (f : (Fin s → K) →ₗ[K] (Fin r → K))
    (hi : Function.Injective f) (he : ∀ g w, f ((σ g).mulVec w) = (ρ g).mulVec (f w))
    (h : (traceOrbit (conj N) (matrixTrace ρ)).Finite)

include hr hi he h

theorem exists_subtrace_overgroup :
    ∃ H : Subgroup Γ, N ≤ H ∧ H.FiniteIndex ∧ ∀ g ∈ H, ∀ n, (σ (conj N g n)).trace = (σ n).trace :=
  exists_trace_overgroup σ (finite_traceOrbit_submatrix (conj N) ρ σ hr f hi he h)

theorem exists_open_subtrace_overgroup [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [TopologicalSpace K] [T2Space K] [ContinuousAdd K] (hc : Continuous σ) :
    ∃ H : Subgroup Γ, N ≤ H ∧ H.FiniteIndex ∧ IsOpen (H : Set Γ) ∧
      ∀ g ∈ H, ∀ n, (σ (conj N g n)).trace = (σ n).trace :=
  exists_open_trace_overgroup σ hc (finite_traceOrbit_submatrix (conj N) ρ σ hr f hi he h)

end ZilberPink.Arithmetic
